module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Characterization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Tactic.FieldSimp

/-!
# Askey–Wilson Families and Ismail's Second-Order Characterization

Definition of `Polynomial.IsAskeyWilsonFamily`, shift invariance under `Polynomial.awDeriv`,
algebraic-closure classification into four-parameter Askey–Wilson and continuous `q`-Hermite
families, **Ismail's Theorem 20.1.3** (`Polynomial.ismail_secondOrder_characterization`,
`Polynomial.isAskeyWilsonFamily_of_secondOrderEq`), and classical Askey–Wilson subfamilies.

## Main declarations

* `Polynomial.nonresonant_of_eigenval_ne_zero`, `Polynomial.IsAskeyWilsonFamily`,
  `Polynomial.isAskeyWilsonFamily_def`, `Polynomial.awQuintic_ofRoots_of_isAlgClosed`,
  `Polynomial.isAskeyWilsonFamily_algebraicClosure`, `Polynomial.IsAskeyWilsonFamily.shift`.
* `Polynomial.secondOrderEq_parameters_of_solutions`,
  `Polynomial.ismail_secondOrder_characterization`,
  `Polynomial.isAskeyWilsonFamily_of_secondOrderEq`.
* Classical subfamilies: `Polynomial.isAskeyWilsonFamily_chebyshevT`,
  `Polynomial.isAskeyWilsonFamily_chebyshevU`,
  `Polynomial.isAskeyWilsonFamily_continuousQHermite`,
  `Polynomial.isAskeyWilsonFamily_qInvHermite`, `Polynomial.isAskeyWilsonFamily_alSalamChihara`.

## References

* K. Castillo, D. Mbouna, *Proof of two conjectures on Askey-Wilson polynomials*,
  arXiv:2202.02637 (2022) (source licensed under CC0 1.0).
-/

open PaperLib.Polynomial

namespace Polynomial

open scoped Polynomial

section PrivateHelpers

private lemma aw_ofRoots_eq {K : Type*} [Field K] (a0 a b c d : K) :
    AWQuintic.ofRoots a0 a b c d = ⟨a0, a0 * (a + b + c + d),
      a0 * (a * b + a * c + a * d + b * c + b * d + c * d),
      a0 * (a * b * c + a * b * d + a * c * d + b * c * d), a0 * (a * b * c * d)⟩ := rfl

private lemma aw_eigenval_eq {K : Type*} [Field K] (r : K) (A : AWQuintic K) (n : ℕ) :
    A.eigenval r n = 4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - (r ^ 2)⁻¹ ^ n) *
      (A.a0 - A.a4 * (r ^ 2) ^ (n - 1)) := rfl

private lemma aw_shift_eq {K : Type*} [Field K] (r : K) (A : AWQuintic K) (s : ℤ) : A.shift r s =
    ⟨A.a0, r ^ s * A.a1, r ^ (2 * s) * A.a2, r ^ (3 * s) * A.a3, r ^ (4 * s) * A.a4⟩ := rfl

private lemma aw_phiPoly_eq {K : Type*} [Field K] (A : AWQuintic K) (t : K) : A.phiPoly t =
    A.a0 ^ 3 - A.a0 ^ 2 * A.a2 * t + A.a0 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 2 -
      (A.a1 ^ 2 * A.a4 + A.a0 * A.a3 ^ 2 - 2 * A.a0 * A.a2 * A.a4) * t ^ 3 +
      A.a4 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 4 - A.a2 * A.a4 ^ 2 * t ^ 5 +
      A.a4 ^ 3 * t ^ 6 := rfl

private lemma sq_ne_one_of_pow {K : Type*} [Field K] {r : K}
    (h : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) : r ^ 2 ≠ 1 := by simpa only [pow_one] using h 1 le_rfl

private lemma map_nz {K L : Type*} [Field K] [Field L] (φ : K →+* L) {x : K} (hx : x ≠ 0) :
    φ x ≠ 0 := fun h ↦ hx (φ.injective (h.trans (map_zero φ).symm))

private lemma awDeriv_C_mul_iterate {K : Type*} [Field K] [CharZero K] (r c : K) (p : K[X])
    (m : ℕ) : (awDeriv r)^[m] (C c * p) = C c * (awDeriv r)^[m] p := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma awShift_nonresonant {K : Type*} [Field K] {r : K} {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (k m : ℕ) :
    (A.shift r k).a0 ≠ (A.shift r k).a4 * (r ^ 2) ^ m := by
  rw [aw_shift_eq]; dsimp only
  rw [show r ^ (4 * (k : ℤ)) = (r ^ 2) ^ (2 * k) by
      rw [show (4 * (k : ℤ)) = ((2 * (2 * k) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul],
    mul_comm ((r ^ 2) ^ (2 * k)), mul_assoc, ← pow_add]; exact hA _

private lemma awGamma_all_ne_zero {K : Type*} [Field K] {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (m : ℕ) (hm : 1 ≤ m) : awGamma r m ≠ 0 :=
  awGamma_ne_zero hr0 (sq_ne_one_of_pow hr_pow) (pow_mul r 2 m ▸ hr_pow m hm)

private lemma awGammaFact_all_ne_zero {K : Type*} [Field K] {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (n : ℕ) : awGammaFact r n ≠ 0 :=
  awGammaFact_ne_zero hr0 (sq_ne_one_of_pow hr_pow) fun m hm _ ↦ pow_mul r 2 m ▸ hr_pow m hm

private lemma awDeriv_deg_zero_eq_C {K : Type*} [Field K] [CharZero K] {r : K}
    (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0) {p : K[X]} (hp : p.natDegree = 1) (hp0 : p ≠ 0) :
    awDeriv r p = C (awGamma r 1 * p.leadingCoeff) := by
  have hd : (awDeriv r p).natDegree = 0 := by
    rw [natDegree_awDeriv hp0 (by omega) (hp ▸ hγ 1 le_rfl), hp]
  rw [eq_C_of_natDegree_eq_zero hd]; congr 1
  rw [← hd, ← leadingCoeff, leadingCoeff_awDeriv hp0 (by omega) (hp ▸ hγ 1 le_rfl), hp]

end PrivateHelpers

/-! ### `IsAskeyWilsonFamily` and Ismail's Theorem 20.1.3 -/

section IsmailTheorems

variable {K : Type*} [Field K]

/-- Non-resonance criterion from nonvanishing eigenvalues `A.eigenval r n ≠ 0` (`n ≥ 1`). -/
public theorem nonresonant_of_eigenval_ne_zero {r : K} (A : AWQuintic K)
    (hne : ∀ n : ℕ, 1 ≤ n → A.eigenval r n ≠ 0) (m : ℕ) : A.a0 ≠ A.a4 * (r ^ 2) ^ m := fun h ↦
  hne (m + 1) (by omega) (by rw [aw_eigenval_eq, Nat.add_sub_cancel, h, sub_self, mul_zero])

section CharacteristicZero

variable [CharZero K]

/-- A sequence `P : ℕ → K[X]` is an Askey–Wilson family at parameter `r` (`q = r ^ 2`) if there
exists a nondegenerate, non-resonant quintuple `A` with each `P n` a nonzero multiple of
`awEigenPoly r A n`. -/
@[expose] public def IsAskeyWilsonFamily (r : K) (P : ℕ → K[X]) : Prop :=
  ∃ A : AWQuintic K, (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧ (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧
    ∀ n : ℕ, ∃ c : K, c ≠ 0 ∧ P n = C c * awEigenPoly r A n

public theorem isAskeyWilsonFamily_def (r : K) (P : ℕ → K[X]) :
    IsAskeyWilsonFamily r P = ∃ A : AWQuintic K, (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧
      (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧
      ∀ n : ℕ, ∃ c : K, c ≠ 0 ∧ P n = C c * awEigenPoly r A n := rfl

/-- Over an algebraically closed field `L`, any `A : AWQuintic L` with `A.a0 ≠ 0` factors. -/
public theorem awQuintic_ofRoots_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    (A : AWQuintic L) (ha0 : A.a0 ≠ 0) : ∃ a b c d : L, A = AWQuintic.ofRoots A.a0 a b c d := by
  let tail : L[X] := C (-A.a1) * X ^ 3 + C A.a2 * X ^ 2 + C (-A.a3) * X + C A.a4
  let q : L[X] := C A.a0 * X ^ 4 + tail
  have htail : tail.natDegree < 4 := (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_le _ _).trans_lt (by simp)) ((natDegree_C_mul_le _ _).trans_lt (by simp))))
      ((natDegree_C_mul_le _ _).trans_lt (by simp)))) (by simp))
  have hq4 : (C A.a0 * X ^ 4).natDegree = 4 := by rw [natDegree_C_mul ha0, natDegree_X_pow]
  have hq_deg : q.natDegree = 4 :=
    (natDegree_add_eq_left_of_natDegree_lt (hq4.symm ▸ htail)).trans hq4
  have hsp := IsAlgClosed.splits q
  obtain ⟨a, b, c, d, hrts⟩ :=
    Multiset.card_eq_four.mp (by rw [← hsp.natDegree_eq_card_roots, hq_deg])
  have hprod : q = C A.a0 * X ^ 4 - C (A.a0 * (a + b + c + d)) * X ^ 3 + C (A.a0 * (a * b +
      a * c + a * d + b * c + b * d + c * d)) * X ^ 2 - C (A.a0 * (a * b * c + a * b * d +
      a * c * d + b * c * d)) * X + C (A.a0 * (a * b * c * d)) := by
    have hp := hsp.eq_prod_roots
    rw [show q.leadingCoeff = A.a0 by rw [leadingCoeff, hq_deg]; simp [q,
      coeff_eq_zero_of_natDegree_lt htail], hrts] at hp
    rw [show q = C A.a0 * (X - C a) * (X - C b) * (X - C c) * (X - C d) by
      simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc] using hp]
    simp only [map_mul, map_add]; ring
  have hc := fun i ↦ congrArg (·.coeff i) hprod
  have h3 := hc 3; have h2 := hc 2; have h1 := hc 1; have h0 := hc 0
  simp only [q, tail, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_C] at h3 h2 h1 h0; norm_num at h3 h2 h1 h0
  exact ⟨a, b, c, d, by rw [aw_ofRoots_eq]; ext <;> [rfl; exact h3; exact h2; exact h1; exact h0]⟩

/-- Base-change characterization of `IsAskeyWilsonFamily r P` over `AlgebraicClosure K`. -/
public theorem isAskeyWilsonFamily_algebraicClosure {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]} (hP : IsAskeyWilsonFamily r P) :
    let L := AlgebraicClosure K; let φ := algebraMap K L
    let branch := fun (ρ : L) ↦
      (∃ a b c d : L, a ≠ 0 ∧ (∀ m : ℕ, 1 ≠ a * b * c * d * (ρ ^ 2) ^ m) ∧
        ∀ n : ℕ, ∃ c₀ : L, c₀ ≠ 0 ∧ (P n).map φ = C c₀ * awPoly a b c d (ρ ^ 2) n) ∨
      (∀ n : ℕ, ∃ c₀ : L, c₀ ≠ 0 ∧
        (P n).map φ = C c₀ * monicThreeTerm (fun _ ↦ 0) (fun m ↦ (1 - (ρ ^ 2) ^ m) / 4) n)
    branch (φ r) ∨ branch (φ r)⁻¹ := by
  intro L φ branch; obtain ⟨A, hA04, hA, hP_eq⟩ := hP; have hφ := φ.injective
  have hr_pow' : ∀ m : ℕ, 1 ≤ m → (φ r ^ 2) ^ m ≠ 1 :=
    fun m hm h ↦ hr_pow m hm (hφ (by simpa using h))
  have hbranch : ∀ (ρ : L) (B : AWQuintic L), ρ ≠ 0 → (∀ m, 1 ≤ m → (ρ ^ 2) ^ m ≠ 1) → B.a0 ≠ 0 →
      (∀ m, B.a0 ≠ B.a4 * (ρ ^ 2) ^ m) →
      (∀ n, ∃ c : L, c ≠ 0 ∧ (P n).map φ = C c * awEigenPoly ρ B n) → branch ρ := by
    intro ρ B hρ0 hρ_pow hB0 hB hPB
    obtain ⟨a, b, c, d, hB_eq⟩ := awQuintic_ofRoots_of_isAlgClosed B hB0
    have h_perm : ∀ (x y z w : L), x ≠ 0 → AWQuintic.ofRoots B.a0 x y z w = B → branch ρ := by
      intro x y z w hx0 hEq
      refine Or.inl ⟨x, y, z, w, hx0, fun m h ↦ hB m (by
        rw [← hEq, aw_ofRoots_eq]; dsimp only; linear_combination B.a0 * h), fun n ↦ ?_⟩
      obtain ⟨cn, hcn0, hPn⟩ := hPB n
      have h_aw := awEigenPoly_eq_monicAWPoly hρ0 hρ_pow hx0 (fun m ↦ hEq.symm ▸ hB m) n
      have hden : (2 : L) ^ n * TauCeti.qPochhammer (x * y * z * w * (ρ ^ 2) ^ (n - 1))
          (ρ ^ 2) n ≠ 0 := mul_ne_zero (pow_ne_zero n two_ne_zero) (by
        rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]; intro j _; rw [sub_ne_zero]
        intro h; apply hB (n - 1 + j); rw [← hEq, aw_ofRoots_eq, pow_add]; dsimp only
        linear_combination (norm := ring) B.a0 * h)
      rw [hEq] at h_aw; exact ⟨cn * ((2 : L) ^ n * TauCeti.qPochhammer (x * y * z * w *
        (ρ ^ 2) ^ (n - 1)) (ρ ^ 2) n)⁻¹, mul_ne_zero hcn0 (inv_ne_zero hden),
        by rw [hPn, h_aw, monicAWPoly_def, ← mul_assoc, ← map_mul]⟩
    by_cases ha : a ≠ 0; · exact h_perm a b c d ha hB_eq.symm
    by_cases hb : b ≠ 0
    · exact h_perm b a c d hb (by rw [hB_eq]; simp only [aw_ofRoots_eq]; ext <;> ring)
    by_cases hc : c ≠ 0
    · exact h_perm c a b d hc (by rw [hB_eq]; simp only [aw_ofRoots_eq]; ext <;> ring)
    by_cases hd : d ≠ 0
    · exact h_perm d a b c hd (by rw [hB_eq]; simp only [aw_ofRoots_eq]; ext <;> ring)
    push Not at ha hb hc hd
    have hHerm : awEigenPoly ρ B =
        monicThreeTerm (fun _ ↦ 0) (fun m ↦ (1 - (ρ ^ 2) ^ m) / 4) := by
      have hB_h : B = ⟨B.a0, 0, 0, 0, 0⟩ := by
        rw [hB_eq, ha, hb, hc, hd, aw_ofRoots_eq]; ext <;> simp
      funext n; rw [hB_h, awEigenPoly_eq_monicThreeTerm hρ0 hρ_pow (fun _ ↦ by simpa using hB0) n]
      congr 1; · funext k; cases k <;> simp [awRecB_zero, awRecB_succ]
      · funext k; rcases k with _ | _ | k; · simp
        · simp [awRecC_one, aw_phiPoly_eq]; field_simp [hB0]
        · simp [awRecC_succ_succ, aw_phiPoly_eq]; field_simp [hB0]; ring
    exact Or.inr fun n ↦ by obtain ⟨cn, hcn0, hPn⟩ := hPB n; exact ⟨cn, hcn0, by rw [hPn, hHerm]⟩
  have hPmap : ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ (P n).map φ = C c * awEigenPoly (φ r) (A.map φ) n :=
    fun n ↦ by obtain ⟨cn, hcn0, hPn⟩ := hP_eq n; exact ⟨φ cn, map_nz φ hcn0, by
      rw [hPn, Polynomial.map_mul, Polynomial.map_C, map_awEigenPoly φ hr0 hr_pow hA n]⟩
  by_cases ha0 : A.a0 ≠ 0
  · exact Or.inl (hbranch (φ r) (A.map φ) (map_nz φ hr0) hr_pow' (map_nz φ ha0)
      (fun m h ↦ hA m (hφ (by simpa using h))) hPmap)
  · push Not at ha0; have ha4 : A.a4 ≠ 0 := hA04.resolve_left (not_not.mpr ha0)
    have hArev : ∀ m : ℕ, (A.map φ).rev.a0 ≠ (A.map φ).rev.a4 * ((φ r)⁻¹ ^ 2) ^ m := fun m h ↦
      map_nz φ ha4 (by change (A.map φ).a4 = (A.map φ).a0 * _ at h; simpa [ha0] using h)
    exact Or.inr (hbranch (φ r)⁻¹ (A.map φ).rev (inv_ne_zero (map_nz φ hr0))
      (fun m hm h ↦ hr_pow' m hm (inv_eq_one.mp (by simpa [inv_pow] using h))) (map_nz φ ha4)
      hArev fun n ↦ by
        obtain ⟨cn, hcn0, hPn⟩ := hPmap n
        exact ⟨cn, hcn0, by rwa [awEigenPoly_rev_inv (map_nz φ hr0) (sq_ne_one_of_pow hr_pow')]⟩)

/-- Shift invariance of `IsAskeyWilsonFamily r P` under `awDeriv`. -/
public theorem IsAskeyWilsonFamily.shift {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hP : IsAskeyWilsonFamily r P) (k : ℕ) :
    IsAskeyWilsonFamily r (fun n ↦ (awDeriv r)^[k] (P (n + k))) := by
  obtain ⟨A, hA04, hA, hP_eq⟩ := hP
  refine ⟨A.shift r k, ?_, awShift_nonresonant hA k, fun n ↦ ?_⟩
  · rw [aw_shift_eq]; exact hA04.imp id fun h4 ↦ mul_ne_zero (zpow_ne_zero _ hr0) h4
  · obtain ⟨c, hc0, hPn⟩ := hP_eq (n + k)
    exact ⟨c * (awGammaFact r (n + k) / awGammaFact r n), mul_ne_zero hc0 (div_ne_zero
      (awGammaFact_all_ne_zero hr0 hr_pow _) (awGammaFact_all_ne_zero hr0 hr_pow _)), by
      dsimp only; rw [hPn, awDeriv_C_mul_iterate, awDeriv_iterate_awEigenPoly hr0 hr_pow hA n k,
        ← mul_assoc, ← map_mul]⟩

/-- Unconditional necessity part of Ismail's theorem on `(f, g, h, lam)`. -/
public theorem secondOrderEq_parameters_of_solutions {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    {P : ℕ → K[X]} (hdeg : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) {lam : ℕ → K}
    (heq : ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
      C (lam n) * P n) : ∃ (A : AWQuintic K) (h0 : K), f = awDiffOpPolyF r A ∧
      g = awDiffOpPolyG r A ∧ h = C h0 ∧ (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧
      ∀ n : ℕ, lam n = h0 + A.eigenval r n := by
  have hr2 := sq_ne_one_of_pow hr_pow; have hγ := awGamma_all_ne_zero hr0 hr_pow
  have hP0_C : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0).1
  have hP0c : (P 0).coeff 0 ≠ 0 := fun hc ↦ (hdeg 0).2 (by rw [hP0_C, hc, map_zero])
  have hh_C : h = C (lam 0) := by
    have heq0 := heq 0; rw [hP0_C, awDeriv_C, map_zero, map_zero, mul_zero, mul_zero, add_zero,
      zero_add] at heq0
    exact mul_right_cancel₀ (C_ne_zero.mpr hP0c) (by simpa [mul_comm h] using heq0)
  have hD1_nz : awGamma r 1 * (P 1).leadingCoeff ≠ 0 :=
    mul_ne_zero (hγ 1 le_rfl) (leadingCoeff_ne_zero.mpr (hdeg 1).2)
  have hg_eq : g * C (awGamma r 1 * (P 1).leadingCoeff) = C (lam 1 - lam 0) * P 1 := by
    have heq1 := heq 1; rw [hh_C, awDeriv_deg_zero_eq_C hγ (hdeg 1).1 (hdeg 1).2, awDeriv_C,
      awAvg_C, mul_zero, zero_add] at heq1; linear_combination (norm := (rw [map_sub]; ring)) heq1
  have hg_deg : g.natDegree ≤ 1 := by
    by_cases h10 : lam 1 - lam 0 = 0
    · rw [h10, map_zero, zero_mul, mul_eq_zero] at hg_eq
      rw [hg_eq.resolve_right (C_ne_zero.mpr hD1_nz)]; simp
    · have hm := congrArg natDegree hg_eq
      rw [natDegree_mul_C hD1_nz, natDegree_C_mul h10, (hdeg 1).1] at hm; omega
  have hγ2 : awGamma r (P 2).natDegree ≠ 0 := by rw [(hdeg 2).1]; exact hγ 2 (by omega)
  have hDP2_nz := awDeriv_ne_zero (hdeg 2).2 (by rw [(hdeg 2).1]; omega) hγ2
  have hDP2_deg : (awDeriv r (P 2)).natDegree = 1 := by
    rw [natDegree_awDeriv (hdeg 2).2 (by rw [(hdeg 2).1]; omega) hγ2, (hdeg 2).1]
  have hD2_nz : awGamma r 1 * (awDeriv r (P 2)).leadingCoeff ≠ 0 :=
    mul_ne_zero (hγ 1 le_rfl) (leadingCoeff_ne_zero.mpr hDP2_nz)
  have hf_eq : f * C (awGamma r 1 * (awDeriv r (P 2)).leadingCoeff) =
      C (lam 2 - lam 0) * P 2 - g * awAvg r (awDeriv r (P 2)) := by
    have heq2 := heq 2; rw [hh_C, awDeriv_deg_zero_eq_C hγ hDP2_deg hDP2_nz] at heq2
    linear_combination (norm := (rw [map_sub]; ring)) heq2
  have hf_deg : f.natDegree ≤ 2 := by
    have hrhs := (natDegree_sub_le (C (lam 2 - lam 0) * P 2) (g * awAvg r (awDeriv r (P 2)))).trans
      (max_le ((natDegree_C_mul_le _ _).trans (hdeg 2).1.le) (natDegree_mul_le.trans
        (add_le_add hg_deg ((natDegree_awAvg_le r _).trans hDP2_deg.le))))
    have hm := congrArg natDegree hf_eq; rw [natDegree_mul_C hD2_nz] at hm; omega
  let A : AWQuintic K := (awDiffOpQuinticEquiv r hr0 hr2).symm ⟨(f, g), hf_deg, hg_deg⟩
  have hFG := (awDiffOpQuinticEquiv r hr0 hr2).apply_symm_apply ⟨(f, g), hf_deg, hg_deg⟩
  have hfA : f = awDiffOpPolyF r A := (congrArg (fun x ↦ x.val.1) hFG).symm
  have hgA : g = awDiffOpPolyG r A := (congrArg (fun x ↦ x.val.2) hFG).symm
  have hP_c : ∀ k, (P k).coeff k = (P k).leadingCoeff := fun k ↦ by rw [leadingCoeff, (hdeg k).1]
  have hA04 : A.a0 ≠ 0 ∨ A.a4 ≠ 0 := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨ha0, ha4⟩
    have hg0 : g = 0 := by
      have htop := congrArg (·.coeff 1) hg_eq
      rw [coeff_mul_C, show g.coeff 1 = 0 by rw [hgA, awDiffOpPolyG_def]; simp [ha0, ha4],
        zero_mul, coeff_C_mul, hP_c 1] at htop
      rw [(mul_eq_zero.mp htop.symm).resolve_right (leadingCoeff_ne_zero.mpr (hdeg 1).2),
        map_zero, zero_mul, mul_eq_zero] at hg_eq
      exact hg_eq.resolve_right (C_ne_zero.mpr hD1_nz)
    have hf0 : f = 0 := by
      have htop := congrArg (·.coeff 2) hf_eq
      rw [coeff_mul_C, show f.coeff 2 = 0 by rw [hfA, awDiffOpPolyF_def]; simp [ha0, ha4],
        zero_mul, coeff_sub, coeff_C_mul, hP_c 2, hg0, zero_mul, coeff_zero, sub_zero] at htop
      rw [(mul_eq_zero.mp htop.symm).resolve_right (leadingCoeff_ne_zero.mpr (hdeg 2).2),
        map_zero, zero_mul, hg0, zero_mul, sub_zero, mul_eq_zero] at hf_eq
      exact hf_eq.resolve_right (C_ne_zero.mpr hD2_nz)
    exact hfg.elim (· hf0) (· hg0)
  refine ⟨A, lam 0, hfA, hgA, hh_C, hA04, fun n ↦ ?_⟩
  have hn_eq := heq n; rw [hfA, hgA, hh_C, ← awDiffOp_apply] at hn_eq
  have htop := congrArg (·.coeff n) hn_eq
  have htop_op := coeff_awDiffOp_natDegree hr0 hr_pow A (P n); rw [(hdeg n).1] at htop_op
  rw [coeff_add, htop_op, coeff_C_mul, coeff_C_mul] at htop
  exact mul_right_cancel₀ (hP_c n ▸ leadingCoeff_ne_zero.mpr (hdeg n).2)
    (by linear_combination -htop)

/-- **Ismail's Second-Order Characterization (Theorem 20.1.3)**: characterization of degree-graded
eigenpolynomial families of `f D_q^2 + g S_q D_q + h` with distinct eigenvalues. -/
public theorem ismail_secondOrder_characterization {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    (lam : ℕ → K) :
    (∃ P : ℕ → K[X], (∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) ∧ Function.Injective lam ∧
      ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) + g * awAvg r (awDeriv r (P n)) + h * P n =
        C (lam n) * P n) ↔ ∃ (A : AWQuintic K) (h0 : K), f = awDiffOpPolyF r A ∧
      g = awDiffOpPolyG r A ∧ h = C h0 ∧ (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧
      (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧ ∀ n : ℕ, lam n = h0 + A.eigenval r n := by
  constructor
  · rintro ⟨P, hdeg, hinj, heq⟩
    obtain ⟨A, h0, hfA, hgA, hh0, hA04, hlam⟩ :=
      secondOrderEq_parameters_of_solutions hr0 hr_pow hfg hdeg heq
    exact ⟨A, h0, hfA, hgA, hh0, hA04, fun m hm ↦ absurd (@hinj (m + 1) 0 (by rw [hlam (m + 1),
      hlam 0, aw_eigenval_eq, Nat.add_sub_cancel, hm, sub_self, mul_zero,
      AWQuintic.eigenval_zero])) (by omega), hlam⟩
  · rintro ⟨A, h0, rfl, rfl, rfl, _, hA, hlam⟩
    exact ⟨fun n ↦ awEigenPoly r A n, fun n ↦ ⟨natDegree_awEigenPoly r A n,
      (monic_awEigenPoly r A n).ne_zero⟩, fun m n hmn ↦ by_contra fun hne ↦
      awDiffOp_eigenval_ne hr0 hr_pow hA hne (by linear_combination hmn - hlam m + hlam n),
      fun n ↦ by
        rw [← awDiffOp_apply, awDiffOp_awEigenPoly hr0 hr_pow hA n, hlam n, map_add]; ring⟩

/-- Every solution sequence `P` in Ismail's theorem is an `IsAskeyWilsonFamily r P`. -/
public theorem isAskeyWilsonFamily_of_secondOrderEq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {f g h : K[X]} (hfg : f ≠ 0 ∨ g ≠ 0)
    {P : ℕ → K[X]} (hdeg : ∀ n : ℕ, (P n).natDegree = n ∧ P n ≠ 0) {lam : ℕ → K}
    (hinj : Function.Injective lam) (heq : ∀ n : ℕ, f * awDeriv r (awDeriv r (P n)) +
      g * awAvg r (awDeriv r (P n)) + h * P n = C (lam n) * P n) :
    IsAskeyWilsonFamily r P ∧ ∃ (A : AWQuintic K) (h0 : K), f = awDiffOpPolyF r A ∧
      g = awDiffOpPolyG r A ∧ h = C h0 ∧ (A.a0 ≠ 0 ∨ A.a4 ≠ 0) ∧
      (∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) ∧ (∀ n : ℕ, lam n = h0 + A.eigenval r n) ∧
      ∀ n : ℕ, P n = C (P n).leadingCoeff * awEigenPoly r A n := by
  obtain ⟨A, h0, hfA, hgA, hh0, hA04, hlam⟩ :=
    secondOrderEq_parameters_of_solutions hr0 hr_pow hfg hdeg heq
  have hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m := fun m hm ↦ absurd (@hinj (m + 1) 0 (by
    rw [hlam (m + 1), hlam 0, aw_eigenval_eq, Nat.add_sub_cancel, hm, sub_self, mul_zero,
      AWQuintic.eigenval_zero])) (by omega)
  have hP_smul : ∀ n : ℕ, P n = C (P n).leadingCoeff * awEigenPoly r A n := fun n ↦ by
    have hn_eq := heq n; rw [hfA, hgA, hh0, ← awDiffOp_apply, hlam n, map_add] at hn_eq
    exact awDiffOp_eigenpoly_eq_smul hr0 hr_pow hA (hdeg n).1 (by linear_combination hn_eq)
  exact ⟨⟨A, hA04, hA, fun n ↦ ⟨(P n).leadingCoeff, leadingCoeff_ne_zero.mpr (hdeg n).2,
    hP_smul n⟩⟩, A, h0, hfA, hgA, hh0, hA04, hA, hlam, hP_smul⟩

end CharacteristicZero

end IsmailTheorems

/-! ### Classical Askey–Wilson Subfamilies -/

/-- Chebyshev `T_n` subfamily `AWQuintic.ofRoots 1 1 (-1) r (-r)`. -/
public theorem isAskeyWilsonFamily_chebyshevT {K : Type*} [Field K] [CharZero K] {r : K}
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    IsAskeyWilsonFamily r (fun n ↦ awEigenPoly r (AWQuintic.ofRoots 1 1 (-1) r (-r)) n) :=
  ⟨AWQuintic.ofRoots 1 1 (-1) r (-r), Or.inl one_ne_zero, fun m h ↦ hr_pow (m + 1) (by omega)
    (by rw [aw_ofRoots_eq] at h; dsimp only at h; rw [pow_succ']; linear_combination -h),
    fun _ ↦ ⟨1, one_ne_zero, by simp⟩⟩

/-- Chebyshev `U_n` subfamily `AWQuintic.ofRoots 1 r (-r) (r ^ 2) (-r ^ 2)`. -/
public theorem isAskeyWilsonFamily_chebyshevU {K : Type*} [Field K] [CharZero K] {r : K}
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) :
    IsAskeyWilsonFamily r
      (fun n ↦ awEigenPoly r (AWQuintic.ofRoots 1 r (-r) (r ^ 2) (-r ^ 2)) n) :=
  ⟨AWQuintic.ofRoots 1 r (-r) (r ^ 2) (-r ^ 2), Or.inl one_ne_zero, fun m h ↦ hr_pow (m + 3)
    (by omega) (by rw [aw_ofRoots_eq] at h; dsimp only at h; rw [show (r ^ 2) ^ (m + 3) =
      r * -r * r ^ 2 * -r ^ 2 * (r ^ 2) ^ m by ring]; linear_combination -h),
    fun _ ↦ ⟨1, one_ne_zero, by simp⟩⟩

/-- Continuous `q`-Hermite subfamily `AWQuintic.mk 1 0 0 0 0`. -/
public theorem isAskeyWilsonFamily_continuousQHermite {K : Type*} [Field K] [CharZero K]
    (r : K) :
    IsAskeyWilsonFamily r (fun n ↦ awEigenPoly r ⟨1, 0, 0, 0, 0⟩ n) :=
  ⟨⟨1, 0, 0, 0, 0⟩, Or.inl one_ne_zero, fun _ h ↦ one_ne_zero (by rwa [zero_mul] at h),
    fun _ ↦ ⟨1, one_ne_zero, by simp⟩⟩

/-- Limiting `q⁻¹`-Hermite subfamily `AWQuintic.mk 0 0 0 0 1`. -/
public theorem isAskeyWilsonFamily_qInvHermite {K : Type*} [Field K] [CharZero K] {r : K}
    (hr0 : r ≠ 0) :
    IsAskeyWilsonFamily r (fun n ↦ awEigenPoly r ⟨0, 0, 0, 0, 1⟩ n) :=
  ⟨⟨0, 0, 0, 0, 1⟩, Or.inr one_ne_zero, fun m h ↦ pow_ne_zero m (pow_ne_zero 2 hr0)
    (by simpa using h.symm), fun _ ↦ ⟨1, one_ne_zero, by simp⟩⟩

/-- Al-Salam–Chihara subfamily `AWQuintic.ofRoots 1 a b 0 0`. -/
public theorem isAskeyWilsonFamily_alSalamChihara {K : Type*} [Field K] [CharZero K]
    (r a b : K) :
    IsAskeyWilsonFamily r (fun n ↦ awEigenPoly r (AWQuintic.ofRoots 1 a b 0 0) n) :=
  ⟨AWQuintic.ofRoots 1 a b 0 0, Or.inl one_ne_zero, fun _ h ↦ one_ne_zero (by
    rw [aw_ofRoots_eq] at h; dsimp only at h; rwa [mul_zero, mul_zero, zero_mul] at h),
    fun _ ↦ ⟨1, one_ne_zero, by simp⟩⟩

end Polynomial
