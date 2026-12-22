module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.NumberTheory.ArithmeticGeometry.AxKatz.Basic

import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.Complex
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The Ax–Katz Congruence Theorem and Affine-Scheme Specialization

Using the combinatorial weight bound and Stickelberger–Teichmüller Fourier expansion from
`PaperLib.NumberTheory.ArithmeticGeometry.AxKatz.Basic`, we prove Katz's `q ^ μ` congruence
theorem for multivariate polynomial systems over a finite field `F` of cardinality `q = p ^ f`,
together with Ax's single-polynomial theorem, Warning's divisibility and lower-bound theorems, and
the affine-scheme specialization for `Spec (F[X_i] / (f_j))`.

## Main declarations

- `MvPolynomial.card_pow_axKatzExponent_dvd_natCard_solutions_univ`,
  `MvPolynomial.card_pow_axKatzExponent_dvd_natCard_solutions`,
  `MvPolynomial.card_pow_axKatzExponent_dvd_card_solutions`,
  `MvPolynomial.card_pow_axKatzExponent_dvd_card_solutions_univ`
- `MvPolynomial.card_pow_axKatzExponent_dvd_solutions`,
  `MvPolynomial.card_pow_div_dvd_solutions`
- `MvPolynomial.card_dvd_natCard_solutions_of_sum_lt`,
  `MvPolynomial.card_le_natCard_solutions_of_sum_lt`,
  `MvPolynomial.card_le_natCard_solutions_of_constantCoeff_eq_zero`
- `MvPolynomial.natCard_pow_axKatzExponent_dvd_numberOfRationalPoints_spec_quotient`

## References

* Julian Lawrence Demeio, *Ramified descent*, arXiv:2112.00843 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace MvPolynomial
section AxKatz
open NumberField

private lemma sum_pow_mulChar_eq_ite {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {P : Ideal R} [P.IsMaximal] {φ : F →+* R ⧸ P} {ω : MulChar F R}
    (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x) (u : ℕ) :
    ∑ z : F, ω z ^ u = if u = 0 then (Fintype.card F : R)
      else if Fintype.card F - 1 ∣ u then ((Fintype.card F - 1 : ℕ) : R) else 0 := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  rw [ite_eq_right hu0]; split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, zero_pow hu0,
      zero_add, Finset.sum_congr rfl fun z hz ↦ show ω z ^ ((Fintype.card F - 1) * k) = 1 by
        rw [pow_mul, ← Units.val_mk0 (Finset.ne_of_mem_erase hz), ← MulChar.pow_apply_coe,
          ← Fintype.card_units, MulChar.pow_card_eq_one, MulChar.one_apply_coe, one_pow],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, mul_one]
  · rw [← Finset.sum_congr rfl fun z _ ↦ MulChar.pow_apply' ω hu0 z]
    refine MulChar.sum_eq_zero_of_ne_one fun h1 ↦ ?_
    have hsum_eq := congrArg (fun χ : MulChar F R ↦ ∑ z : F, Ideal.Quotient.mk P (χ z)) h1
    simp only [show ∀ z : F, Ideal.Quotient.mk P ((ω ^ u) z) = φ (z ^ u) from fun z ↦ by
        rw [MulChar.pow_apply' _ hu0, map_pow, hω, map_pow],
      show ∀ z : F, Ideal.Quotient.mk P ((1 : MulChar F R) z) = φ (z ^ (Fintype.card F - 1)) from
        fun z ↦ by
          rcases eq_or_ne z 0 with rfl | hz; · rw [MulChar.map_zero, zero_pow (by omega)]; simp
          · rw [MulChar.one_apply hz.isUnit, FiniteField.pow_card_sub_one_eq_one z hz]; simp,
      ← map_sum] at hsum_eq
    have hF_eq := φ.injective hsum_eq
    rw [FiniteField.sum_pow_of_ne_zero F _ hu0, ite_eq_right hdvd,
      FiniteField.sum_pow_of_ne_zero F _ (by omega), ite_eq_left dvd_rfl] at hF_eq
    exact one_ne_zero (neg_eq_zero.mp hF_eq.symm)

private lemma ideal_prod_mem_pow_sum {ι R : Type*} [CommRing R] (P : Ideal R) (s : Finset ι)
    (a : ι → R) (e : ι → ℕ) (h : ∀ i ∈ s, a i ∈ P ^ e i) :
    (∏ i ∈ s, a i) ∈ P ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Ideal.mul_mem_mul (h x (Finset.mem_insert_self x t))
      (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))

private lemma prod_sum_pow_mulChar_mem_pow {α F R : Type*} [Fintype α] [Field F] [Fintype F]
    [CommRing R] [IsDomain R] {P : Ideal R} [P.IsMaximal] {φ : F →+* R ⧸ P} {ω : MulChar F R}
    (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x) {w : ℕ} (hp_pow : (Fintype.card F : R) ∈ P ^ w)
    (g : α → ℕ) :
    (∏ a : α, ∑ z : F, ω z ^ g a) ∈ P ^ ((Finset.univ.filter fun a : α ↦ g a = 0).card * w) := by
  classical
  rw [show (Finset.univ.filter fun a ↦ g a = 0).card * w = ∑ a, (if g a = 0 then w else 0) by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul]]
  refine ideal_prod_mem_pow_sum P Finset.univ _ _ fun a _ ↦ ?_
  split_ifs with ha0; · rw [ha0, sum_pow_mulChar_eq_ite hω, ite_eq_left rfl]; exact hp_pow
  · simp

private lemma fourier_teichmuller_term_factor {F σ ι R : Type*} [Field F] [Fintype F]
    [Fintype σ] [Fintype ι] [CommRing R] (ω : MulChar F R) (ψ : AddChar F R)
    {M : ι → Type*} [∀ j, Fintype (M j)] (b : (j : ι) → M j → F) (m : (j : ι) → M j → σ → ℕ)
    (c : (Σ j : ι, M j) → Fin (Fintype.card F)) (x : σ → F) (t : ι → F) :
    (∏ u : Σ j : ι, M j, ω.teichmullerFourierCoeff ψ (c u).val *
        ω (t u.1 * (b u.1 u.2 * ∏ i : σ, x i ^ m u.1 u.2 i)) ^ (c u).val) =
      (∏ j : ι, ∏ ν : M j, ω.teichmullerFourierCoeff ψ (c ⟨j, ν⟩).val * ω (b j ν) ^
          (c ⟨j, ν⟩).val) *
      ((∏ j : ι, ω (t j) ^ (∑ ν : M j, (c ⟨j, ν⟩).val)) *
        (∏ i : σ, ω (x i) ^ (∑ j : ι, ∑ ν : M j, (c ⟨j, ν⟩).val * m j ν i))) := by
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  simp_rw [show ∀ (j : ι) (ν : M j), ω.teichmullerFourierCoeff ψ (c ⟨j, ν⟩).val *
          ω (t j * (b j ν * ∏ i : σ, x i ^ m j ν i)) ^ (c ⟨j, ν⟩).val =
        (ω.teichmullerFourierCoeff ψ (c ⟨j, ν⟩).val * ω (b j ν) ^ (c ⟨j, ν⟩).val) *
        (ω (t j) ^ (c ⟨j, ν⟩).val * ∏ i : σ, ω (x i) ^ ((c ⟨j, ν⟩).val * m j ν i)) from fun j ν ↦ by
      rw [map_mul, map_mul, mul_pow, mul_pow, map_prod, ← Finset.prod_pow]
      simp_rw [map_pow, ← pow_mul, mul_comm (m j ν _)]; ring, Finset.prod_mul_distrib]
  congr 1; congr 1; · exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  trans (∏ i : σ, ∏ j : ι, ∏ ν : M j, ω (x i) ^ ((c ⟨j, ν⟩).val * m j ν i))
  · rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
  · exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _,
        Finset.prod_pow_eq_pow_sum]

private lemma fourier_teichmuller_abstract_eq {p : ℕ} [Fact p.Prime]
    {F σ ι : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [Fintype σ] [Fintype ι]
    [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} [P.IsMaximal]
    {φ : F →+* R ⧸ P} {ω : MulChar F R} {ζ : R} {ψ : AddChar F R}
    (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x) (hζ1 : ζ ≠ 1)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) (hψ_prim : ψ.IsPrimitive)
    {M : ι → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (b : (j : ι) → M j → F) (m : (j : ι) → M j → σ → ℕ) (ev : (σ → F) → ι → F)
    (hev : ∀ (x : σ → F) (j : ι), ev x j = ∑ ν : M j, b j ν * ∏ i : σ, x i ^ m j ν i) :
    ((Fintype.card F - 1 : ℕ) : R) ^ (∑ j : ι, Fintype.card (M j)) *
        (Fintype.card F : R) ^ Fintype.card ι * (Nat.card {x : σ → F // ∀ j, ev x j = 0} : R) =
      ∑ c : (Σ j : ι, M j) → Fin (Fintype.card F),
        (∏ j : ι, ∏ ν : M j, ω.teichmullerFourierCoeff ψ (c ⟨j, ν⟩).val * ω (b j ν) ^
            (c ⟨j, ν⟩).val) *
        (∏ j : ι, ∑ t_j : F, ω t_j ^ (∑ ν : M j, (c ⟨j, ν⟩).val)) *
        (∏ i : σ, ∑ x_i : F, ω x_i ^ (∑ j : ι, ∑ ν : M j, (c ⟨j, ν⟩).val * m j ν i)) := by
  classical
  have h_orth_x : ∀ x : σ → F, ∑ t : ι → F, ∏ j : ι, ψ (t j * ev x j) =
      if ∀ j : ι, ev x j = 0 then (Fintype.card F : R) ^ Fintype.card ι else 0 := fun x ↦ by
    rw [← Fintype.prod_sum (fun j (t_j : F) ↦ ψ (t_j * ev x j))]
    simp_rw [show ∀ j : ι, ∑ t_j : F, ψ (t_j * ev x j) =
        if ev x j = 0 then (Fintype.card F : R) else 0 from fun j ↦ by
      simpa using AddChar.sum_mulShift (ev x j) hψ_prim]
    by_cases hx : ∀ j : ι, ev x j = 0
    · rw [ite_eq_left hx, Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hx j), Finset.prod_const,
        Finset.card_univ]
    · rw [ite_eq_right hx]; push Not at hx; obtain ⟨j₀, hj₀⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
  have h_prod_M : ∀ (x : σ → F) (t : ι → F) (j : ι),
      ∏ ν : M j, ((Fintype.card F - 1 : ℕ) : R) * ψ (t j * (b j ν * ∏ i : σ, x i ^ m j ν i)) =
        ((Fintype.card F - 1 : ℕ) : R) ^ Fintype.card (M j) * ψ (t j * ev x j) := fun x t j ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← AddChar.map_sum_eq_prod,
      ← Finset.mul_sum, hev]
  rw [show ((Fintype.card F - 1 : ℕ) : R) ^ (∑ j : ι, Fintype.card (M j)) *
        (Fintype.card F : R) ^ Fintype.card ι * (Nat.card {x : σ → F // ∀ j, ev x j = 0} : R) =
      ∑ x : σ → F, ∑ t : ι → F, ∏ j : ι, ∏ ν : M j, ((Fintype.card F - 1 : ℕ) : R) *
        ψ (t j * (b j ν * ∏ i : σ, x i ^ m j ν i)) by
    simp_rw [h_prod_M, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      h_orth_x]
    rw [mul_assoc, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm ((Fintype.card F : R) ^ Fintype.card ι), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype _
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]]
  simp_rw [show ∀ (x : σ → F) (t : ι → F),
      (∏ j : ι, ∏ ν : M j, ((Fintype.card F - 1 : ℕ) : R) *
          ψ (t j * (b j ν * ∏ i : σ, x i ^ m j ν i))) =
        ∑ c : (Σ j : ι, M j) → Fin (Fintype.card F), ∏ u : Σ j : ι, M j,
          ω.teichmullerFourierCoeff ψ (c u).val *
            ω (t u.1 * (b u.1 u.2 * ∏ i : σ, x i ^ m u.1 u.2 i)) ^ (c u).val from fun x t ↦ by
    rw [show (∏ j : ι, ∏ ν : M j, ((Fintype.card F - 1 : ℕ) : R) *
            ψ (t j * (b j ν * ∏ i : σ, x i ^ m j ν i))) =
          ∏ u : Σ j : ι, M j, ((Fintype.card F - 1 : ℕ) : R) *
            ψ (t u.1 * (b u.1 u.2 * ∏ i : σ, x i ^ m u.1 u.2 i)) by
        symm; rw [← Finset.univ_sigma_univ, Finset.prod_sigma]]
    simp_rw [MulChar.card_sub_one_mul_addChar_eq_sum_teichmullerFourierCoeff hω hζ1 hψ,
      ← Fin.sum_univ_eq_sum_range]; exact Fintype.prod_sum _]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [fourier_teichmuller_term_factor ω ψ b m c, ← Finset.mul_sum]
  rw [← Finset.sum_mul,
    ← Fintype.prod_sum (fun (j : ι) (t_j : F) ↦ ω t_j ^ (∑ ν : M j, (c ⟨j, ν⟩).val)),
    ← Fintype.prod_sum (fun (i : σ) (x_i : F) ↦
      ω x_i ^ (∑ j : ι, ∑ ν : M j, (c ⟨j, ν⟩).val * m j ν i)), mul_assoc]

private lemma stickelberger_abstract_mem_pow {p f_deg : ℕ} [hp : Fact p.Prime]
    {F σ ι : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [Fintype σ] [Fintype ι]
    (hq_eq : Fintype.card F = p ^ f_deg)
    {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} [P.IsMaximal]
    {φ : F →+* R ⧸ P} {ω : MulChar F R} {ζ : R} {ψ : AddChar F R}
    (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x) (hζ1 : ζ ≠ 1)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) (hψ_prim : ψ.IsPrimitive)
    (hp_mem : (p : R) ∈ P ^ (p - 1)) {M : ι → Type*} [∀ j, Fintype (M j)]
    (b : (j : ι) → M j → F) (m : (j : ι) → M j → σ → ℕ) (d : ι → ℕ)
    (hd : ∀ j ν, ∑ i : σ, m j ν i ≤ d j) (ev : (σ → F) → ι → F)
    (hev : ∀ (x : σ → F) (j : ι), ev x j = ∑ ν : M j, b j ν * ∏ i : σ, x i ^ m j ν i) :
    (((Fintype.card F - 1 : ℕ) : R) ^ (∑ j : ι, Fintype.card (M j)) *
        (Fintype.card F : R) ^ Fintype.card ι * (Nat.card {x : σ → F // ∀ j, ev x j = 0} : R)) ∈
      P ^ ((Fintype.card ι + Nat.axKatzExponent (Fintype.card σ) (∑ j, d j) (Finset.univ.sup d)) *
        (f_deg * (p - 1))) := by
  classical
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hf_pos : 1 ≤ f_deg := by
    rcases Nat.eq_zero_or_pos f_deg with hf0 | hfp
    · have h1 := hq_eq; rw [hf0, pow_zero] at h1; omega
    · exact hfp
  have hp_k : ∀ k : ℕ, (p : R) ^ k ∈ P ^ (k * (p - 1)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.succ_mul, pow_add]; exact Ideal.mul_mem_mul ih hp_mem
  have hp_pow : (Fintype.card F : R) ∈ P ^ (f_deg * (p - 1)) := by
    rw [hq_eq, Nat.cast_pow]; exact hp_k f_deg
  rw [fourier_teichmuller_abstract_eq hω hζ1 hψ hψ_prim b m ev hev]
  refine Ideal.sum_mem _ fun c _ ↦ ?_; let c_fn : (j : ι) → M j → ℕ := fun j ν ↦ (c ⟨j, ν⟩).val
  by_cases hC_all : ∀ j : ι, p ^ f_deg - 1 ∣ ∑ ν : M j, c_fn j ν; swap
  · push Not at hC_all; obtain ⟨j₀, hj₀⟩ := hC_all
    have hp0 : (∏ j : ι, ∑ t_j : F, ω t_j ^ (∑ ν : M j, c_fn j ν)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) <| by
        rw [sum_pow_mulChar_eq_ite hω, ite_eq_right (fun h0 ↦ hj₀ (by rw [h0]; exact dvd_zero _)),
          ite_eq_right (by rwa [hq_eq])]
    change (_ * (∏ j : ι, ∑ t_j : F, ω t_j ^ (∑ ν : M j, c_fn j ν)) * _) ∈ _
    rw [hp0, mul_zero, zero_mul]; exact Ideal.zero_mem _
  by_cases hU_all : ∀ i : σ, p ^ f_deg - 1 ∣ ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i; swap
  · push Not at hU_all; obtain ⟨i₀, hi₀⟩ := hU_all
    have hp0 : (∏ i : σ, ∑ x_i : F, ω x_i ^ (∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        rw [sum_pow_mulChar_eq_ite hω, ite_eq_right (fun h0 ↦ hi₀ (by rw [h0]; exact dvd_zero _)),
          ite_eq_right (by rwa [hq_eq])]
    change (_ * _ * (∏ i : σ, ∑ x_i : F, ω x_i ^ (∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i))) ∈ _
    rw [hp0, mul_zero]; exact Ideal.zero_mem _
  have hc_le : ∀ j (ν : M j), c_fn j ν ≤ p ^ f_deg - 1 := fun j ν ↦ by
    have hlt : c_fn j ν < p ^ f_deg := hq_eq ▸ (c ⟨j, ν⟩).isLt; omega
  have hA_mem := ideal_prod_mem_pow_sum P Finset.univ _ _ fun j _ ↦
    ideal_prod_mem_pow_sum P Finset.univ
      (fun ν : M j ↦ ω.teichmullerFourierCoeff ψ (c_fn j ν) * ω (b j ν) ^ (c_fn j ν))
      (fun ν : M j ↦ (Nat.digits p (c_fn j ν)).sum) fun ν _ ↦
        Ideal.mul_mem_right _ _ (MulChar.teichmullerFourierCoeff_mem_pow hω hψ hp_mem
            (c ⟨j, ν⟩).isLt)
  set z₀ := (Finset.univ.filter fun j : ι ↦ ∑ ν : M j, c_fn j ν = 0).card
  set s_act := (Finset.univ.filter fun i : σ ↦ 0 < ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i).card
  have : s_act ≤ Fintype.card σ := Finset.card_le_univ _
  have h_compl : (Finset.univ.filter fun i : σ ↦
      ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i = 0).card = Fintype.card σ - s_act := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : σ ↦ ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i = 0)
    rw [Finset.card_univ, ← show (Finset.univ.filter fun i : σ ↦
        0 < ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i) =
      Finset.univ.filter fun i : σ ↦ ¬ ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i = 0 by
      ext i; simp [Nat.pos_iff_ne_zero]] at hpart; omega
  refine Ideal.pow_le_pow_right
    (Nat.axKatz_combinatorial_weight_bound hp.out.two_le hf_pos m d hd c_fn hc_le hC_all hU_all) ?_
  rw [show (z₀ + Fintype.card σ - s_act) * (f_deg * (p - 1)) +
        ∑ j : ι, ∑ ν : M j, (Nat.digits p (c_fn j ν)).sum =
      (∑ j : ι, ∑ ν : M j, (Nat.digits p (c_fn j ν)).sum) +
        z₀ * (f_deg * (p - 1)) + (Fintype.card σ - s_act) * (f_deg * (p - 1)) by
    rw [add_assoc, ← right_distrib,
      show z₀ + (Fintype.card σ - s_act) = z₀ + Fintype.card σ - s_act by omega, add_comm],
    pow_add, pow_add, ← h_compl]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul hA_mem
      (prod_sum_pow_mulChar_mem_pow hω hp_pow fun j : ι ↦ ∑ ν : M j, c_fn j ν))
    (prod_sum_pow_mulChar_mem_pow hω hp_pow fun i : σ ↦ ∑ j : ι, ∑ ν : M j, c_fn j ν * m j ν i)

/-- **Ax–Katz theorem (`Fintype`-indexed polynomial system).** -/
theorem card_pow_axKatzExponent_dvd_natCard_solutions_univ
    {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ] [Fintype ι] (f : ι → MvPolynomial σ F) :
    Fintype.card F ^ Nat.axKatzExponent (Fintype.card σ) (∑ j : ι, (f j).totalDegree)
        (Finset.univ.sup fun j : ι ↦ (f j).totalDegree) ∣
      Nat.card {x : σ → F // ∀ j : ι, eval x (f j) = 0} := by
  classical
  set q := Fintype.card F with hq_def; set r := Fintype.card ι
  set μ := Nat.axKatzExponent (Fintype.card σ) (∑ j : ι, (f j).totalDegree)
    (Finset.univ.sup fun j : ι ↦ (f j).totalDegree)
  set N := Nat.card {x : σ → F // ∀ j : ι, eval x (f j) = 0}
  rcases eq_or_ne N 0 with hN0 | hN_ne; · rw [hN0]; exact dvd_zero _
  obtain ⟨p, _⟩ := CharP.exists F; have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩; let _ : Algebra (ZMod p) F := ZMod.algebra F p
  set f_deg := Module.finrank (ZMod p) F
  have hq_eq : Fintype.card F = p ^ f_deg := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hp_cop_q1 : p.Coprime (q - 1) := by
    rw [hq_def, hq_eq]
    exact ((Nat.coprime_self_sub_right (Nat.one_le_pow f_deg p hp.pos)).mpr
      (Nat.Coprime.pow_left f_deg (Nat.coprime_one_right p))).coprime_dvd_left
      (dvd_pow_self p (by intro h0; rw [← hq_def, h0, pow_zero] at hq_eq; omega))
  have hpq1 : ¬ p ∣ q - 1 := (Nat.Prime.coprime_iff_not_dvd hp).mp hp_cop_q1
  set m_cyc := p * (q - 1); have _ : NeZero m_cyc := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  have _ : IsCyclotomicExtension {m_cyc} ℚ (CyclotomicField m_cyc ℚ) :=
    CyclotomicField.isCyclotomicExtension m_cyc ℚ
  have _ : NumberField (CyclotomicField m_cyc ℚ) :=
    IsCyclotomicExtension.numberField {m_cyc} ℚ (CyclotomicField m_cyc ℚ)
  obtain ⟨⟨𝔓, h𝔓_prime, h𝔓_over⟩⟩ := (inferInstance :
    Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 (CyclotomicField m_cyc ℚ))))
  have _ : 𝔓.IsPrime := h𝔓_prime; have _ : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := h𝔓_over
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField m_cyc ℚ)) :=
    ⟨𝔓, h𝔓_prime, Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
      (by simpa using hp.ne_zero) 𝔓⟩
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := h𝔓_over
  have _ : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Fintype (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) := Fintype.ofFinite _
  have _ : CharP (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr <| by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      simpa using (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
        (Ideal.mem_span_singleton_self _)
  let _ : Algebra (ZMod p) (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) := ZMod.algebra _ p
  have hζ_all :=
    (IsCyclotomicExtension.zeta_spec m_cyc ℚ (CyclotomicField m_cyc ℚ)).toInteger_isPrimitiveRoot
  have _ : NeZero (q - 1) := ⟨by omega⟩
  have _ : HasEnoughRootsOfUnity (𝓞 (CyclotomicField m_cyc ℚ)) (q - 1) :=
    ⟨⟨_, hζ_all.pow (NeZero.pos m_cyc) rfl⟩, rootsOfUnity.isCyclic _ _⟩
  set ζ := (IsCyclotomicExtension.zeta_spec m_cyc ℚ (CyclotomicField m_cyc ℚ)).toInteger ^ (q - 1)
  have hζ : IsPrimitiveRoot ζ p := hζ_all.pow (NeZero.pos m_cyc) (mul_comm p (q - 1))
  have hζw : w.intValuation (ζ - 1) = WithZero.exp (-1) :=
    IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one hpq1 w hζ
  let φ_alg : F →ₐ[ZMod p] (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) := by
    refine Polynomial.IsSplittingField.lift F
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial (ZMod p)) ?_
    have hcard_res :
        Fintype.card (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
      rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    obtain ⟨k_norm, hk_norm⟩ := NumberField.dvd_absNorm_sub_one (P := w.asIdeal) (n := q - 1) <| by
      rw [← hcard_res, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      exact hp_cop_q1.pow_left _
    refine (FiniteField.isSplittingField_sub
      (𝓞 (CyclotomicField m_cyc ℚ) ⧸ w.asIdeal) (ZMod p)).splits.of_dvd
      (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card)) ?_
    rw [hcard_res, ← hq_def]; refine (Polynomial.map_dvd_map' _).mpr ?_
    have hN1 : 1 ≤ Ideal.absNorm w.asIdeal := by rw [← hcard_res]; exact Fintype.card_pos
    rw [show (Polynomial.X : Polynomial (ZMod p)) ^ q - Polynomial.X =
          Polynomial.X * (Polynomial.X ^ (q - 1) - 1) by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)],
      show (Polynomial.X : Polynomial (ZMod p)) ^ Ideal.absNorm w.asIdeal - Polynomial.X =
          Polynomial.X * ((Polynomial.X ^ (q - 1)) ^ k_norm - 1) by
        rw [mul_sub, mul_one, ← pow_mul, ← hk_norm, ← pow_succ', Nat.sub_add_cancel hN1]]
    exact mul_dvd_mul_left _ (sub_one_dvd_pow_sub_one _ k_norm)
  have _ : HasEnoughRootsOfUnity (𝓞 (CyclotomicField m_cyc ℚ)) (Fintype.card F - 1) := by
    rwa [← hq_def]
  obtain ⟨ω, hω⟩ := Ideal.exists_mulChar_mk_eq w.asIdeal φ_alg.toRingHom
  let ψ : AddChar F (𝓞 (CyclotomicField m_cyc ℚ)) :=
    (AddChar.zmodChar p hζ.pow_eq_one).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ : ∀ x : F, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val := fun x ↦ by
    simp [ψ, AddChar.zmodChar_apply]
  have hψ_prim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one fun h1 ↦ by
    obtain ⟨x₀, hx₀⟩ := Algebra.trace_surjective (ZMod p) F 1
    have := hψ x₀; rw [h1, _root_.one_apply, hx₀, ZMod.val_one, pow_one] at this
    exact (hζ.ne_one hp.one_lt) this.symm
  have hvw_p : w.intValuation (p : 𝓞 (CyclotomicField m_cyc ℚ)) =
      WithZero.exp (-((p - 1 : ℕ) : ℤ)) := by
    rw [hζ.valuation_natCast_eq_valuation_sub_one_pow w.intValuation w.intValuation_le_one,
      hζw, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
  let M : ι → Type _ := fun j ↦ {ν : σ →₀ ℕ // ν ∈ (f j).support}
  have h_lhs_mem := stickelberger_abstract_mem_pow hq_eq hω (hζ.ne_one hp.one_lt) hψ
    hψ_prim ((w.intValuation_le_pow_iff_mem _ (p - 1)).mp hvw_p.le)
    (M := M) (fun j ν ↦ (f j).coeff ν.val) (fun j ν i ↦ ν.val i) (fun j ↦ (f j).totalDegree)
    (fun j ν ↦ (Finsupp.sum_fintype ν.val _ (fun _ ↦ rfl)).symm.trans_le
        (le_totalDegree ν.property))
    (fun x j ↦ eval x (f j)) (fun x j ↦ by
      rw [eval_eq']
      exact (Finset.sum_coe_sort (f j).support (fun d ↦ (f j).coeff d * ∏ i : σ, x i ^ d i)).symm)
  set M_tot := ∑ j : ι, Fintype.card (M j)
  obtain ⟨v_N, N', hp_ndvd_N', hN_fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN_ne p hp.ne_one
  have hval_unit : ∀ {m : ℕ}, ¬ p ∣ m →
      w.intValuation (m : 𝓞 (CyclotomicField m_cyc ℚ)) = 1 := fun hm ↦ by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p] at hmem
    exact hm hmem
  have hval_le := (w.intValuation_le_pow_iff_mem _ _).mpr h_lhs_mem
  rw [← hq_def, show w.intValuation (((q - 1 : ℕ) : 𝓞 (CyclotomicField m_cyc ℚ)) ^ M_tot *
        (q : 𝓞 (CyclotomicField m_cyc ℚ)) ^ r * (N : 𝓞 (CyclotomicField m_cyc ℚ))) =
      WithZero.exp (-(((f_deg * r + v_N) * (p - 1) : ℕ) : ℤ)) by
    rw [map_mul, map_mul, map_pow, hval_unit hpq1, one_pow, one_mul, hq_def, hq_eq, hN_fac,
      Nat.cast_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, map_mul, hval_unit hp_ndvd_N',
      mul_one, ← map_mul, ← pow_add, map_pow, hvw_p, ← WithZero.exp_nsmul, smul_neg,
      nsmul_eq_mul, ← Nat.cast_mul],
    WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at hval_le
  have hv_ge : f_deg * μ ≤ v_N := by
    have := Nat.le_of_mul_le_mul_right
      (by calc (r + μ) * f_deg * (p - 1) = (r + μ) * (f_deg * (p - 1)) := by ring
            _ ≤ (f_deg * r + v_N) * (p - 1) := hval_le) (Nat.sub_pos_of_lt hp.one_lt)
    nlinarith
  rw [hq_def, hq_eq, ← pow_mul, hN_fac]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hv_ge) N'

/-- **Katz's congruence theorem (`Finset`-indexed multivariate polynomial system).** -/
theorem card_pow_axKatzExponent_dvd_natCard_solutions
    {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ] (s : Finset ι) (f : ι → MvPolynomial σ F) :
    Fintype.card F ^ Nat.axKatzExponent (Fintype.card σ) (∑ j ∈ s, (f j).totalDegree)
        (s.sup fun j ↦ (f j).totalDegree) ∣
      Nat.card {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} := by
  have hsup : (Finset.univ.sup fun j : s ↦ (f j.val).totalDegree) =
      s.sup fun j ↦ (f j).totalDegree :=
    le_antisymm (Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun k ↦ (f k).totalDegree) j.property)
      (Finset.sup_le fun j hj ↦
        Finset.le_sup (f := fun k : s ↦ (f k.val).totalDegree) (Finset.mem_univ (⟨j, hj⟩ : s)))
  rw [← Finset.sum_coe_sort s (fun j ↦ (f j).totalDegree), ← hsup,
    ← Nat.card_congr (Equiv.subtypeEquivRight fun (x : σ → F) ↦
      ⟨fun (h : ∀ j : s, eval x (f j.val) = 0) j hj ↦ h ⟨j, hj⟩, fun h ⟨j, hj⟩ ↦ h j hj⟩)]
  exact card_pow_axKatzExponent_dvd_natCard_solutions_univ (fun j : s ↦ f j.val)

/-- `Fintype.card` version of `card_pow_axKatzExponent_dvd_natCard_solutions`. -/
theorem card_pow_axKatzExponent_dvd_card_solutions
    {F σ ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype σ] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ F) :
    Fintype.card F ^ Nat.axKatzExponent (Fintype.card σ) (∑ j ∈ s, (f j).totalDegree)
        (s.sup fun j ↦ (f j).totalDegree) ∣
      Fintype.card {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} := by
  rw [← Nat.card_eq_fintype_card (α := {x : σ → F // ∀ j ∈ s, eval x (f j) = 0})]
  exact card_pow_axKatzExponent_dvd_natCard_solutions s f

/-- `Fintype.card` version of `card_pow_axKatzExponent_dvd_natCard_solutions_univ`. -/
theorem card_pow_axKatzExponent_dvd_card_solutions_univ
    {F σ ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ F) :
    Fintype.card F ^ Nat.axKatzExponent (Fintype.card σ) (∑ j : ι, (f j).totalDegree)
        (Finset.univ.sup fun j : ι ↦ (f j).totalDegree) ∣
      Fintype.card {x : σ → F // ∀ j : ι, eval x (f j) = 0} := by
  rw [← Nat.card_eq_fintype_card (α := {x : σ → F // ∀ j : ι, eval x (f j) = 0})]
  exact card_pow_axKatzExponent_dvd_natCard_solutions_univ f

/-- **Ax's theorem (single-polynomial `q`-divisibility).** -/
theorem card_pow_axKatzExponent_dvd_solutions
    {F σ : Type*} [Field F] [Fintype F] [Fintype σ] (f : MvPolynomial σ F) :
    Fintype.card F ^ Nat.axKatzExponent (Fintype.card σ) f.totalDegree f.totalDegree ∣
      Nat.card {x : σ → F // eval x f = 0} := by
  simpa [Nat.card_congr (Equiv.subtypeEquivRight fun (x : σ → F) ↦
    ⟨fun (h : ∀ _ : Unit, eval x f = 0) ↦ h (), fun h _ ↦ h⟩)] using
    card_pow_axKatzExponent_dvd_natCard_solutions_univ (fun _ : Unit ↦ f)

/-- **Ax's theorem for a polynomial of positive degree `0 < f.totalDegree`.** -/
theorem card_pow_div_dvd_solutions {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : 0 < f.totalDegree) :
    Fintype.card F ^ ((Fintype.card σ - f.totalDegree + f.totalDegree - 1) / f.totalDegree) ∣
      Nat.card {x : σ → F // eval x f = 0} := by
  rw [← Nat.axKatzExponent_of_pos hf]; exact card_pow_axKatzExponent_dvd_solutions f

/-- **Warning's `q`-divisibility theorem (`Finset`-indexed).** -/
theorem card_dvd_natCard_solutions_of_sum_lt {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ]
    {s : Finset ι} {f : ι → MvPolynomial σ F}
    (h : (∑ j ∈ s, (f j).totalDegree) < Fintype.card σ) :
    Fintype.card F ∣ Nat.card {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} := by
  have h1 : 1 ≤ Nat.axKatzExponent (Fintype.card σ) (∑ j ∈ s, (f j).totalDegree)
      (s.sup fun j ↦ (f j).totalDegree) := by
    rw [Nat.axKatzExponent_def]; split_ifs with hD; · omega
    · exact Nat.div_pos (by omega) (Nat.pos_of_ne_zero hD)
  exact (pow_one (Fintype.card F) ▸ Nat.pow_dvd_pow (Fintype.card F) h1).trans
    (card_pow_axKatzExponent_dvd_natCard_solutions s f)

/-- **Warning's lower bound (`q` common zeros when one exists).** -/
theorem card_le_natCard_solutions_of_sum_lt {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ]
    {s : Finset ι} {f : ι → MvPolynomial σ F} (h : (∑ j ∈ s, (f j).totalDegree) < Fintype.card σ)
    (hne : Nonempty {x : σ → F // ∀ j ∈ s, eval x (f j) = 0}) :
    Fintype.card F ≤ Nat.card {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} :=
  Nat.le_of_dvd Nat.card_pos (card_dvd_natCard_solutions_of_sum_lt h)

/-- **Warning's lower bound for systems with vanishing constant terms.** -/
theorem card_le_natCard_solutions_of_constantCoeff_eq_zero {F σ ι : Type*} [Field F] [Fintype F]
    [Fintype σ] {s : Finset ι} {f : ι → MvPolynomial σ F}
    (h : (∑ j ∈ s, (f j).totalDegree) < Fintype.card σ) (h0 : ∀ j ∈ s, constantCoeff (f j) = 0) :
    Fintype.card F ≤ Nat.card {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} :=
  card_le_natCard_solutions_of_sum_lt h ⟨⟨0, fun j hj ↦ by rw [eval_zero, h0 j hj]⟩⟩
end AxKatz

section AffineScheme
open CategoryTheory AlgebraicGeometry
universe u
/-- **Affine scheme form of the Ax–Katz theorem.** -/
theorem natCard_pow_axKatzExponent_dvd_numberOfRationalPoints_spec_quotient
    {F σ : Type u} {ι : Type*} [Field F] [Finite F] [Fintype σ] (s : Finset ι)
    (f : ι → MvPolynomial σ F) :
    Nat.card F ^ Nat.axKatzExponent (Fintype.card σ) (∑ j ∈ s, (f j).totalDegree)
        (s.sup fun j ↦ (f j).totalDegree) ∣
      (Spec.map (CommRingCat.ofHom
        (algebraMap F (MvPolynomial σ F ⧸ Ideal.span (f '' (s : Set ι)))))).numberOfRationalPoints
        F := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Scheme.Hom.numberOfRationalPoints_spec_eq_natCard_algHom, Nat.card_eq_fintype_card]
  set I := Ideal.span (f '' (s : Set ι))
  let e : ((MvPolynomial σ F ⧸ I) →ₐ[F] F) ≃ {x : σ → F // ∀ j ∈ s, eval x (f j) = 0} :=
    { toFun := fun φ ↦ ⟨fun i ↦ φ (Ideal.Quotient.mk I (X i)), fun j hj ↦ by
        have hfj : Ideal.Quotient.mk I (f j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, hj, rfl⟩)
        have hval := DFunLike.congr_fun (show φ.comp (Ideal.Quotient.mkₐ F I) =
          aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) from algHom_ext fun _ ↦ by simp) (f j)
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hfj, map_zero,
          aeval_eq_eval] at hval; exact hval.symm⟩
      invFun := fun x ↦ Ideal.Quotient.liftₐ I (aeval x.val) fun g hg ↦
        Submodule.span_induction
          (fun _ ⟨j, hj, hfj⟩ ↦ by rw [← hfj, aeval_eq_eval]; exact x.property j hj) (map_zero _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun _ _ _ hb ↦ by rw [Algebra.smul_def, map_mul, hb, mul_zero]) hg
      left_inv := fun _ ↦ Ideal.Quotient.algHom_ext F (algHom_ext fun _ ↦ by simp)
      right_inv := fun _ ↦ by ext i; simp }
  rw [Nat.card_congr e]; exact card_pow_axKatzExponent_dvd_natCard_solutions s f
end AffineScheme
end MvPolynomial
