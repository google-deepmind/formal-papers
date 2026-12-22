module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.LehmerSequence.FermatRank
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Lucas Pairs, Integer Lucas Sequences, Carmichael's Theorem, and Primitive Divisors

This module establishes the (under standard Lean axioms) bridge from classical Lucas pairs and
integer Lucas sequences $(L_m(P, Q))_{m \ge 0}$ (realized via `LinearRecurrence.lucasU`) to
`PaperLib.NumberTheory.LehmerSequence`, proves Carmichael's Theorem on the rank of apparition
$m_p$, develops primitive divisors, and records witnesses in Lean with standard axioms.

## Main declarations

* `IsLucasPair`, `isLucasPair_iff`, `IsLucasPair.symm`, `IsLucasPair.toIsLehmerPair`,
  `IsLucasPair.exists_isLehmerPair`, `isLucasPair_of_one_lt_natAbs_Q`, `isLucasPair_quadImag`.
* `lucasSeqInt`, `LinearRecurrence.lucasU_int_eq_lucasSeqInt`, `sub_mul_cast_lucasSeqInt`,
  `lucasSeqInt_of_odd`, `lucasSeqInt_of_even`, `IsLucasPair.cast_lucasSeqInt`,
  `IsLucasPair.lucasSeqInt_ne_zero`.
* `lucasRank`, `two_le_lucasRank_of_not_dvd_Q`, `lucasRank_eq_two_of_dvd_P`,
  `lucasRank_eq_lehmerRank_of_not_dvd_P`, `lucasRank_two_eq_two_or_three`,
  `lucasRank_eq_zero_of_dvd_Q`, `IsLucasPair.not_dvd_lucasSeqInt_of_dvd_Q`,
  `IsLucasPair.dvd_lucasSeqInt_iff`, `IsLucasPair.lucasRank_eq_self_of_dvd_disc`,
  `IsLucasPair.lucasRank_dvd_sub_one_of_legendreSym_eq_one`,
  `IsLucasPair.lucasRank_dvd_add_one_of_legendreSym_eq_neg_one`.
* `IsLucasPrimitiveDivisor`, `IsLucasPair.not_dvd_Q_of_isLucasPrimitiveDivisor`,
  `IsLucasPair.lucasRank_eq_of_isLucasPrimitiveDivisor`,
  `IsLucasPair.dvd_sub_one_or_add_one_of_isLucasPrimitiveDivisor`.

## References

* Michael A. Bennett, Samir Siksek, *Differences between perfect powers : the Lebesgue-Nagell
  Equation*, arXiv:2109.09128 (2021) (source licensed under CC BY 4.0).
-/

public section

section LucasPair

/-- Mixin typeclass asserting that $(\gamma, \delta) \in \mathbb{C}^2$ and $(P, Q) \in \mathbb{Z}^2$
form a non-degenerate coprime Lucas pair. -/
class IsLucasPair (γ δ : ℂ) (P Q : ℤ) : Prop where
  /-- Sum of characteristic roots $\gamma + \delta = P$. -/
  add_eq : γ + δ = (P : ℂ)
  /-- Product of characteristic roots $\gamma \delta = Q$. -/
  mul_eq : γ * δ = (Q : ℂ)
  /-- Non-vanishing of the sum parameter $P \ne 0$. -/
  P_ne_zero : P ≠ 0
  /-- Non-vanishing of the product parameter $Q \ne 0$. -/
  Q_ne_zero : Q ≠ 0
  /-- Coprimality of $P$ and $Q$ in $\mathbb{Z}$. -/
  coprime : IsCoprime P Q
  /-- Non-degeneracy: $(\gamma / \delta)^k \ne 1$ for every $k > 0$. -/
  not_rootOfUnity : ∀ k : ℕ, 0 < k → (γ / δ) ^ k ≠ 1

@[grind =]
theorem isLucasPair_iff {γ δ : ℂ} {P Q : ℤ} :
    IsLucasPair γ δ P Q ↔ γ + δ = (P : ℂ) ∧ γ * δ = (Q : ℂ) ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      IsCoprime P Q ∧ ∀ k : ℕ, 0 < k → (γ / δ) ^ k ≠ 1 :=
  ⟨fun h ↦ ⟨h.add_eq, h.mul_eq, h.P_ne_zero, h.Q_ne_zero, h.coprime, h.not_rootOfUnity⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsLucasPair

variable {γ δ : ℂ} {P Q : ℤ}

variable (P Q) in
/-- For any Lucas pair $(\gamma, \delta, P, Q)$, $\gamma \ne \delta$. -/
theorem gamma_ne_delta [h : IsLucasPair γ δ P Q] : γ ≠ δ :=
  charRoots_ne_of_not_pow_eq_one (h.mul_eq.symm ▸ Int.cast_ne_zero.mpr h.Q_ne_zero)
    h.not_rootOfUnity

variable (γ δ) in
/-- For any Lucas pair $(\gamma, \delta, P, Q)$, $\gcd(|P|, |Q|) = 1$. -/
theorem coprime_natAbs [h : IsLucasPair γ δ P Q] : Nat.Coprime P.natAbs Q.natAbs :=
  Int.isCoprime_iff_nat_coprime.mp h.coprime

/-- Symmetry of `IsLucasPair` under swapping the characteristic roots $(\gamma, \delta)$. -/
theorem symm [h : IsLucasPair γ δ P Q] : IsLucasPair δ γ P Q :=
  ⟨by rw [add_comm, h.add_eq], by rw [mul_comm, h.mul_eq], h.P_ne_zero, h.Q_ne_zero, h.coprime,
    fun k hk hpow ↦ h.not_rootOfUnity k hk (by rwa [← inv_div, inv_pow, inv_eq_one] at hpow)⟩

/-- Ordered bridge from `IsLucasPair γ δ P Q` with $|\delta| \le |\gamma|$ to
`IsLehmerPair γ δ (P ^ 2) Q`. -/
theorem toIsLehmerPair [h : IsLucasPair γ δ P Q] (hnorm : ‖δ‖ ≤ ‖γ‖) :
    IsLehmerPair γ δ (P ^ 2) Q :=
  ⟨by rw [h.add_eq]; push_cast; rfl, h.mul_eq, pow_ne_zero 2 h.P_ne_zero, h.Q_ne_zero,
    Int.isCoprime_iff_nat_coprime.mp h.coprime.pow_left, hnorm, fun {m} hm ↦ h.not_rootOfUnity m hm⟩

/-- Every Lucas pair $(\gamma, \delta, P, Q)$ yields an ordered Lehmer pair $(\zeta, \eta, P^2, Q)$
equal to $(\gamma, \delta)$ or $(\delta, \gamma)$. -/
theorem exists_isLehmerPair [h : IsLucasPair γ δ P Q] :
    ∃ ζ η : ℂ, ((ζ = γ ∧ η = δ) ∨ (ζ = δ ∧ η = γ)) ∧ IsLehmerPair ζ η (P ^ 2) Q := by
  rcases le_total ‖δ‖ ‖γ‖ with hle | hle
  · exact ⟨γ, δ, Or.inl ⟨rfl, rfl⟩, toIsLehmerPair hle⟩
  · exact ⟨δ, γ, Or.inr ⟨rfl, rfl⟩, @toIsLehmerPair δ γ P Q (symm (h := h)) hle⟩

end IsLucasPair

/-- Integrality non-torsion criterion: if $\gamma + \delta = P$, $\gamma \delta = Q$,
$\mathrm{IsCoprime}\, P\, Q$, and $|Q| > 1$, then $(\gamma / \delta)^k \ne 1$ for all $k > 0$. -/
theorem div_pow_ne_one_of_isCoprime_of_one_lt_natAbs {γ δ : ℂ} {P Q : ℤ}
    (hadd : γ + δ = (P : ℂ)) (hmul : γ * δ = (Q : ℂ)) (hcop : IsCoprime P Q)
    (hQ : 1 < Q.natAbs) : ∀ k : ℕ, 0 < k → (γ / δ) ^ k ≠ 1 := by
  intro k hk hpow
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ
  have hγ_ne : γ ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ Int.cast_ne_zero.mpr hQ_ne)
  have hδ_ne : δ ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ Int.cast_ne_zero.mpr hQ_ne)
  have hz_int : IsIntegral ℤ (γ / δ) :=
    ⟨Polynomial.X ^ k - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hpow]⟩
  have hz_inv : (γ / δ)⁻¹ = (γ / δ) ^ (k - 1) :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hk, hpow])).symm
  have hsum : γ / δ + (γ / δ)⁻¹ = (((P ^ 2 : ℚ) / (Q : ℚ) - 2 : ℚ) : ℂ) := by
    rw [inv_div]; push_cast
    have h1 : γ ^ 2 + δ ^ 2 = (γ + δ) ^ 2 - 2 * (γ * δ) := by ring
    field_simp [hγ_ne, hδ_ne, Int.cast_ne_zero.mpr hQ_ne]; rw [h1, hadd, hmul]; ring
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp <| (isIntegral_algebraMap_iff
    (A := ℚ) (B := ℂ)).mp (hsum ▸ hz_int.add (hz_inv ▸ hz_int.pow (k - 1)))
  have hmul_int : (n + 2) * Q = P ^ 2 := by
    have hQ_q : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ_ne
    exact_mod_cast (by
      have hn' : (n : ℚ) = (P ^ 2 : ℚ) / (Q : ℚ) - 2 := hn
      push_cast; field_simp [hQ_q] at hn' ⊢; linarith :
      ((n + 2 : ℤ) : ℚ) * (Q : ℚ) = ((P ^ 2 : ℤ) : ℚ))
  have hcop_sq : IsCoprime (P ^ 2) Q := hcop.pow_left
  have h1 := Int.isUnit_iff_natAbs_eq.mp (hcop_sq.isUnit_of_dvd' ⟨n + 2, by linarith⟩ dvd_rfl)
  omega

/-- Constructor for `IsLucasPair` when $|Q| > 1$, discharging non-torsion via integral closure. -/
theorem isLucasPair_of_one_lt_natAbs_Q {γ δ : ℂ} {P Q : ℤ} (hadd : γ + δ = (P : ℂ))
    (hmul : γ * δ = (Q : ℂ)) (hP : P ≠ 0) (hcop : IsCoprime P Q) (hQ : 1 < Q.natAbs) :
    IsLucasPair γ δ P Q :=
  ⟨hadd, hmul, hP, fun h0 ↦ by simp [h0] at hQ, hcop,
    div_pow_ne_one_of_isCoprime_of_one_lt_natAbs hadd hmul hcop hQ⟩

/-- Imaginary-quadratic Lucas pair constructor: for nonzero $u, v \in \mathbb{Z}$ and $d > 0$ with
$\mathrm{IsCoprime}\, u\, (d v)$ and $2 \nmid u^2 + d v^2$, the conjugates $u \pm v\sqrt{d}\, i$
form a Lucas pair with $(P, Q) = (2 u, u^2 + d v^2)$. -/
theorem isLucasPair_quadImag {u v : ℤ} {d : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hd : 0 < d)
    (hcop : IsCoprime u ((d : ℤ) * v)) (hodd : ¬ (2 : ℤ) ∣ (u ^ 2 + (d : ℤ) * v ^ 2)) :
    IsLucasPair ((u : ℂ) + (v : ℂ) * (Real.sqrt d : ℂ) * Complex.I)
      ((u : ℂ) - (v : ℂ) * (Real.sqrt d : ℂ) * Complex.I) (2 * u) (u ^ 2 + (d : ℤ) * v ^ 2) := by
  have hd_sq : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
  have hmul : ((u : ℂ) + (v : ℂ) * (Real.sqrt d : ℂ) * Complex.I) *
      ((u : ℂ) - (v : ℂ) * (Real.sqrt d : ℂ) * Complex.I) =
      ((u ^ 2 + (d : ℤ) * v ^ 2 : ℤ) : ℂ) := by
    calc _ = (u : ℂ) ^ 2 - (v : ℂ) ^ 2 * ((Real.sqrt d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((u ^ 2 + (d : ℤ) * v ^ 2 : ℤ) : ℂ) := by rw [hd_sq, Complex.I_sq]; push_cast; ring
  have hcop_u_Q : IsCoprime u (u ^ 2 + (d : ℤ) * v ^ 2) := by
    have h1 : IsCoprime u ((d : ℤ) * v ^ 2) := by
      rw [show (d : ℤ) * v ^ 2 = ((d : ℤ) * v) * v by ring]
      exact hcop.mul_right (IsCoprime.of_mul_right_right hcop)
    rw [add_comm, show u ^ 2 = u * u by ring]; exact h1.add_mul_right_right u
  have hcop_2_Q : IsCoprime (2 : ℤ) (u ^ 2 + (d : ℤ) * v ^ 2) :=
    Int.isCoprime_iff_nat_coprime.mpr <| Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
      hodd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2))
  have hQ_ge2 : 2 ≤ u ^ 2 + (d : ℤ) * v ^ 2 := by
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith [Int.one_le_abs hu, sq_abs u, Int.one_le_abs hv, sq_abs v]
  exact isLucasPair_of_one_lt_natAbs_Q (by push_cast; ring) hmul (mul_ne_zero two_ne_zero hu)
    (hcop_2_Q.mul_left hcop_u_Q) (by omega)

end LucasPair

section LucasSequence

/-- The integer Lucas sequence $(L_m)_{m \ge 0}$ with parameters $(P, Q) \in \mathbb{Z}^2$,
defined by $L_0 = 0$, $L_1 = 1$, and $L_{m + 2} = P L_{m + 1} - Q L_m$.
Consolidated as an abbreviation for `LinearRecurrence.lucasU P Q` over `ℤ`. -/
abbrev lucasSeqInt (P Q : ℤ) : ℕ → ℤ :=
  LinearRecurrence.lucasU P Q

/-- Over `ℤ`, `LinearRecurrence.lucasU p q n` coincides with `lucasSeqInt p q n`. -/
theorem _root_.LinearRecurrence.lucasU_int_eq_lucasSeqInt (p q : ℤ) (n : ℕ) :
    LinearRecurrence.lucasU p q n = lucasSeqInt p q n :=
  rfl

/-- Recursive unfolding equation for `lucasSeqInt`. -/
lemma lucasSeqInt_def (P Q : ℤ) (m : ℕ) :
    lucasSeqInt P Q m = match m with
      | 0 => 0 | 1 => 1 | m + 2 => P * lucasSeqInt P Q (m + 1) - Q * lucasSeqInt P Q m :=
  LinearRecurrence.lucasU_def P Q m

@[simp, grind =] theorem lucasSeqInt_zero (P Q : ℤ) : lucasSeqInt P Q 0 = 0 := rfl

@[simp, grind =] theorem lucasSeqInt_one (P Q : ℤ) : lucasSeqInt P Q 1 = 1 := rfl

@[simp, grind =] theorem lucasSeqInt_add_two (P Q : ℤ) (m : ℕ) :
    lucasSeqInt P Q (m + 2) = P * lucasSeqInt P Q (m + 1) - Q * lucasSeqInt P Q m := rfl

/-- Evaluation $L_2 = P$. -/
theorem lucasSeqInt_two (P Q : ℤ) : lucasSeqInt P Q 2 = P :=
  LinearRecurrence.lucasU_two P Q

/-- Evaluation $L_3 = P^2 - Q$. -/
theorem lucasSeqInt_three (P Q : ℤ) : lucasSeqInt P Q 3 = P ^ 2 - Q :=
  LinearRecurrence.lucasU_three P Q

/-- Division-free Binet formula: whenever $\gamma + \delta = P$ and $\gamma \delta = Q$,
$(\gamma - \delta) L_m = \gamma^m - \delta^m$. -/
theorem sub_mul_cast_lucasSeqInt {P Q : ℤ} {γ δ : ℂ} (hadd : γ + δ = (P : ℂ))
    (hmul : γ * δ = (Q : ℂ)) (m : ℕ) : (γ - δ) * (lucasSeqInt P Q m : ℂ) = γ ^ m - δ ^ m := by
  have hmap := LinearRecurrence.map_lucasU (Int.castRingHom ℂ) P Q m
  simp only [eq_intCast] at hmap
  rw [show (lucasSeqInt P Q m : ℂ) = LinearRecurrence.lucasU (P : ℂ) (Q : ℂ) m from hmap,
    ← hadd, ← hmul]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow γ δ m

private lemma lucasSeqInt_eq_lehmerSeqInt_aux (P Q : ℤ) (m : ℕ) :
    lucasSeqInt P Q m = (if Odd m then 1 else P) * lehmerSeqInt (P ^ 2) Q m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasSeqInt_add_two, ih0, ih1]
    rcases Nat.even_or_odd m with hm | hm
    · rw [lehmerSeqInt_add_two_of_even (P ^ 2) Q hm]; simp only [Nat.not_odd_iff_even.mpr hm,
        hm.add_one, Nat.not_odd_iff_even.mpr (hm.add even_two), ↓reduceIte]; ring
    · rw [lehmerSeqInt_add_two_of_odd (P ^ 2) Q hm]; simp only [hm,
        Nat.not_odd_iff_even.mpr (hm.add_odd odd_one), hm.add_even even_two, ↓reduceIte]; ring

/-- Odd-index bridge: $L_m(P, Q) = \widetilde{u}_m(P^2, Q)$ for every odd $m$. -/
theorem lucasSeqInt_of_odd (P Q : ℤ) {m : ℕ} (hm : Odd m) :
    lucasSeqInt P Q m = lehmerSeqInt (P ^ 2) Q m := by
  simpa [hm] using lucasSeqInt_eq_lehmerSeqInt_aux P Q m

/-- Even-index bridge: $L_m(P, Q) = P \widetilde{u}_m(P^2, Q)$ for every even $m$. -/
theorem lucasSeqInt_of_even (P Q : ℤ) {m : ℕ} (hm : Even m) :
    lucasSeqInt P Q m = P * lehmerSeqInt (P ^ 2) Q m := by
  simpa [Nat.not_odd_iff_even.mpr hm] using lucasSeqInt_eq_lehmerSeqInt_aux P Q m

/-- Divisibility $\widetilde{u}_m(P^2, Q) \mid L_m(P, Q)$ for all $P, Q, m$. -/
theorem lehmerSeqInt_dvd_lucasSeqInt (P Q : ℤ) (m : ℕ) :
    lehmerSeqInt (P ^ 2) Q m ∣ lucasSeqInt P Q m := by
  rw [lucasSeqInt_eq_lehmerSeqInt_aux]; exact dvd_mul_left _ _

private lemma coprime_lucasSeqInt_of_coprime {P Q : ℤ} (hcop : Nat.Coprime P.natAbs Q.natAbs)
    {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (lucasSeqInt P Q m).natAbs Q.natAbs := by
  have hcop_sq : Nat.Coprime (P ^ 2).natAbs Q.natAbs := by
    rw [Int.natAbs_pow]; exact hcop.pow_left 2
  have hcop_u := coprime_lehmerSeqInt_of_coprime hcop_sq hm
  rcases Nat.even_or_odd m with he | ho
  · rw [lucasSeqInt_of_even P Q he, Int.natAbs_mul]; exact hcop.mul_left hcop_u
  · rw [lucasSeqInt_of_odd P Q ho]; exact hcop_u

namespace IsLucasPair

variable {γ δ : ℂ} {P Q : ℤ}

variable (γ δ P Q) in
/-- Binet formula for a Lucas pair:
$(L_m : \mathbb{C}) = (\gamma^m - \delta^m) / (\gamma - \delta)$. -/
theorem cast_lucasSeqInt [h : IsLucasPair γ δ P Q] (m : ℕ) :
    (lucasSeqInt P Q m : ℂ) = (γ ^ m - δ ^ m) / (γ - δ) := by
  rw [eq_div_iff (sub_ne_zero.mpr (gamma_ne_delta P Q)), mul_comm]
  exact sub_mul_cast_lucasSeqInt h.add_eq h.mul_eq m

variable (γ δ) in
/-- Non-vanishing of `lucasSeqInt` for any Lucas pair: $L_m \ne 0$ for all $m \ge 1$. -/
theorem lucasSeqInt_ne_zero [h : IsLucasPair γ δ P Q] {m : ℕ} (hm : 1 ≤ m) :
    lucasSeqInt P Q m ≠ 0 := by
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  have hu := @IsLehmerPair.lehmerSeqInt_ne_zero ζ η (P ^ 2) Q hL m hm
  rcases Nat.even_or_odd m with he | ho
  · rw [lucasSeqInt_of_even P Q he]; exact mul_ne_zero h.P_ne_zero hu
  · rw [lucasSeqInt_of_odd P Q ho]; exact hu

end IsLucasPair

end LucasSequence

section LucasRankAndCarmichael

/-- Rank of apparition $m_n$ of $n \in \mathbb{N}$ in `LinearRecurrence.lucasU P Q`: the least
$k \ge 1$ with $(n : \mathbb{Z}) \mid U_k(P, Q)$ when $n \ge 1$ and $\gcd(n, |Q|) = 1$, and $0$
otherwise. -/
@[expose]
noncomputable def lucasRank (P Q : ℤ) (n : ℕ) : ℕ :=
  if 1 ≤ n ∧ Nat.Coprime n Q.natAbs then
    sInf {k : ℕ | 1 ≤ k ∧ (n : ℤ) ∣ LinearRecurrence.lucasU P Q k}
  else 0

/-- Definitional unfolding of `lucasRank`. -/
lemma lucasRank_def (P Q : ℤ) (n : ℕ) :
    lucasRank P Q n = if 1 ≤ n ∧ Nat.Coprime n Q.natAbs then
      sInf {k : ℕ | 1 ≤ k ∧ (n : ℤ) ∣ lucasSeqInt P Q k} else 0 := rfl

@[simp, grind =] theorem lucasRank_zero (P Q : ℤ) : lucasRank P Q 0 = 0 := by simp [lucasRank_def]

@[simp, grind =]
theorem lucasRank_one (P Q : ℤ) : lucasRank P Q 1 = 1 := by
  rw [lucasRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Nat.coprime_one_left _⟩ h]
  have hmem : 1 ∈ {k : ℕ | 1 ≤ k ∧ (1 : ℤ) ∣ lucasSeqInt P Q k} := ⟨le_rfl, one_dvd _⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- Minimality of `lucasRank`. -/
theorem lucasRank_le_of_dvd {P Q : ℤ} {n k : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n Q.natAbs)
    (hk : 1 ≤ k) (hdvd : (n : ℤ) ∣ lucasSeqInt P Q k) : lucasRank P Q n ≤ k := by
  rw [lucasRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hcop⟩ h]; exact Nat.sInf_le ⟨hk, hdvd⟩

private lemma lucasRank_spec (P : ℤ) {Q : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime n Q.natAbs) :
    1 ≤ lucasRank P Q n ∧ (n : ℤ) ∣ lucasSeqInt P Q (lucasRank P Q n) := by
  obtain ⟨k, hk, hdvd⟩ := exists_pos_dvd_lehmerSeqInt (P ^ 2) hn hcop
  have hex : {k : ℕ | 1 ≤ k ∧ (n : ℤ) ∣ lucasSeqInt P Q k}.Nonempty :=
    ⟨k, hk, dvd_trans hdvd (lehmerSeqInt_dvd_lucasSeqInt P Q k)⟩
  rw [lucasRank_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hcop⟩ h]; exact Nat.sInf_mem hex

/-- Positivity `1 ≤ lucasRank P Q n` whenever $n \ge 1$ and $\gcd(n, |Q|) = 1$. -/
theorem lucasRank_pos (P : ℤ) {Q : ℤ} {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n Q.natAbs) :
    1 ≤ lucasRank P Q n := (lucasRank_spec P hn hcop).1

/-- Divisibility $(n : \mathbb{Z}) \mid L_{\mathrm{lucasRank}(P, Q, n)}(P, Q)$ when $n \ge 1$ and
$\gcd(n, |Q|) = 1$. -/
theorem dvd_lucasSeqInt_lucasRank (P : ℤ) {Q : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime n Q.natAbs) : (n : ℤ) ∣ lucasSeqInt P Q (lucasRank P Q n) :=
  (lucasRank_spec P hn hcop).2

private lemma coprime_natAbs_of_prime_not_dvd {p : ℕ} {a : ℤ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ a) : Nat.Coprime p a.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

/-- For any integers $P, Q$ and any prime $p \nmid Q$, $1 \le m_p$. -/
theorem lucasRank_pos_of_not_dvd_Q (P : ℤ) {Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) : 1 ≤ lucasRank P Q p :=
  lucasRank_pos P hp.one_lt.le (coprime_natAbs_of_prime_not_dvd hp hpQ)

/-- For any integers $P, Q$ and any prime $p \nmid Q$, $2 \le m_p$. -/
theorem two_le_lucasRank_of_not_dvd_Q (P : ℤ) {Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) : 2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs_of_prime_not_dvd hp hpQ
  have hpos := lucasRank_pos P hp.one_lt.le hcop
  have hne1 : lucasRank P Q p ≠ 1 := fun h1 ↦ by
    have hdvd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
    rw [h1, lucasSeqInt_one] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  omega

private lemma dvd_lucasSeqInt_odd_sub_neg_pow_of_dvd_P {P : ℤ} (Q : ℤ) {p : ℕ}
    (hpP : (p : ℤ) ∣ P) : ∀ k : ℕ, (p : ℤ) ∣ lucasSeqInt P Q (2 * k + 1) - (-Q) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := dvd_lucasSeqInt_odd_sub_neg_pow_of_dvd_P Q hpP k
    have hsub : lucasSeqInt P Q (2 * (k + 1) + 1) - (-Q) ^ (k + 1) =
        P * lucasSeqInt P Q (2 * k + 2) + (-Q) * (lucasSeqInt P Q (2 * k + 1) - (-Q) ^ k) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, lucasSeqInt_add_two, pow_succ']; ring
    exact hsub ▸ dvd_add (dvd_mul_of_dvd_left hpP _) (dvd_mul_of_dvd_right ih _)

/-- When a prime $p$ divides $P$ but not $Q$, its rank of apparition in `lucasSeqInt P Q` is $2$. -/
theorem lucasRank_eq_two_of_dvd_P {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpP : (p : ℤ) ∣ P)
    (hpQ : ¬ (p : ℤ) ∣ Q) : lucasRank P Q p = 2 := by
  have hcop := coprime_natAbs_of_prime_not_dvd hp hpQ
  have h2le := two_le_lucasRank_of_not_dvd_Q P hp hpQ
  have hle : lucasRank P Q p ≤ 2 :=
    lucasRank_le_of_dvd hp.one_lt.le hcop (by omega) (by rw [lucasSeqInt_two]; exact hpP)
  omega

/-- When a prime $p$ divides $P$ but not $Q$, $(p : \mathbb{Z}) \mid L_m(P, Q) \iff 2 \mid m$. -/
theorem dvd_lucasSeqInt_iff_even_of_dvd_P {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpP : (p : ℤ) ∣ P)
    (hpQ : ¬ (p : ℤ) ∣ Q) (m : ℕ) : (p : ℤ) ∣ lucasSeqInt P Q m ↔ 2 ∣ m := by
  refine ⟨fun hdvd ↦ ?_, fun h2m ↦ by
    rw [lucasSeqInt_of_even P Q (even_iff_two_dvd.mpr h2m)]; exact dvd_mul_of_dvd_left hpP _⟩
  by_contra hnot2
  obtain ⟨k, rfl⟩ : Odd m := Nat.odd_iff.mpr (by omega)
  have hpow : (p : ℤ) ∣ (-Q) ^ k := by
    have h := dvd_sub hdvd (dvd_lucasSeqInt_odd_sub_neg_pow_of_dvd_P Q hpP k)
    rwa [sub_sub_cancel] at h
  have hpQ_nat : p ∣ Q.natAbs := hp.dvd_of_dvd_pow (n := k) <| by
    simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpow)
  exact hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpQ_nat))

private lemma dvd_lucasSeqInt_iff_dvd_lehmerSeqInt_of_not_dvd_P {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpP : ¬ (p : ℤ) ∣ P) (m : ℕ) :
    (p : ℤ) ∣ lucasSeqInt P Q m ↔ (p : ℤ) ∣ lehmerSeqInt (P ^ 2) Q m := by
  rcases Nat.even_or_odd m with he | ho
  · rw [lucasSeqInt_of_even P Q he]
    exact ⟨fun h ↦ ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_left hpP,
      fun h ↦ dvd_mul_of_dvd_right h P⟩
  · rw [lucasSeqInt_of_odd P Q ho]

/-- When a prime $p \nmid P$, `lucasRank P Q p = lehmerRank (P ^ 2) Q p`. -/
theorem lucasRank_eq_lehmerRank_of_not_dvd_P {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpP : ¬ (p : ℤ) ∣ P) : lucasRank P Q p = lehmerRank (P ^ 2) Q p := by
  simp only [lucasRank_def, lehmerRank_def,
    dvd_lucasSeqInt_iff_dvd_lehmerSeqInt_of_not_dvd_P hp hpP]

/-- When neither $P$ nor $Q$ is even, `lucasRank P Q 2 = 3`. -/
theorem lucasRank_two_of_not_dvd_P {P Q : ℤ} (h2P : ¬ (2 : ℤ) ∣ P) (h2Q : ¬ (2 : ℤ) ∣ Q) :
    lucasRank P Q 2 = 3 := by
  have hcop := coprime_natAbs_of_prime_not_dvd Nat.prime_two h2Q
  have h2le := two_le_lucasRank_of_not_dvd_Q P Nat.prime_two h2Q
  have h2L3 : (2 : ℤ) ∣ lucasSeqInt P Q 3 := by
    have hP : P = 2 * (P / 2) + 1 := by omega
    have hQ : Q = 2 * (Q / 2) + 1 := by omega
    rw [lucasSeqInt_three, hP, hQ]; exact ⟨2 * (P / 2) ^ 2 + 2 * (P / 2) - Q / 2, by ring⟩
  have hle := lucasRank_le_of_dvd (by decide) hcop (by omega) h2L3
  have hdvd := dvd_lucasSeqInt_lucasRank P (by decide) hcop
  have hne2 : lucasRank P Q 2 ≠ 2 := fun h2 ↦ h2P (by rwa [h2, lucasSeqInt_two] at hdvd)
  omega

/-- Carmichael's Theorem, part (ii)(d): if $2 \nmid Q$, `lucasRank P Q 2` equals $2$ or $3$. -/
theorem lucasRank_two_eq_two_or_three {P Q : ℤ} (h2Q : ¬ (2 : ℤ) ∣ Q) :
    lucasRank P Q 2 = 2 ∨ lucasRank P Q 2 = 3 :=
  if h2P : (2 : ℤ) ∣ P then Or.inl (lucasRank_eq_two_of_dvd_P Nat.prime_two h2P h2Q)
  else Or.inr (lucasRank_two_of_not_dvd_P h2P h2Q)

/-- Carmichael's Theorem, part (i) (rank form): if a prime $p \mid Q$, `lucasRank P Q p = 0`. -/
theorem lucasRank_eq_zero_of_dvd_Q {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : (p : ℤ) ∣ Q) : lucasRank P Q p = 0 := by
  have hncop : ¬ Nat.Coprime p Q.natAbs := fun hcop ↦ hp.not_dvd_one <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ))
  simp [lucasRank_def, hncop]

namespace IsLucasPair

variable {γ δ : ℂ} {P Q : ℤ}

variable (γ δ) in
/-- Carmichael's Theorem, part (i): if a prime $p \mid Q$, then $p \nmid L_m$ for all $m \ge 1$. -/
theorem not_dvd_lucasSeqInt_of_dvd_Q [IsLucasPair γ δ P Q] {p m : ℕ} (hp : p.Prime)
    (hpQ : (p : ℤ) ∣ Q) (hm : 1 ≤ m) : ¬ (p : ℤ) ∣ lucasSeqInt P Q m := fun hdvd ↦
  hp.not_dvd_one <| (coprime_lucasSeqInt_of_coprime (coprime_natAbs γ δ (P := P) (Q := Q))
    hm).gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ))

variable (γ δ) in
/-- Carmichael's Theorem, part (iii): for a Lucas pair and any prime $p \nmid Q$,
$(p : \mathbb{Z}) \mid L_m \iff m_p \mid m$ for all $m \ge 0$. -/
theorem dvd_lucasSeqInt_iff [IsLucasPair γ δ P Q] {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (m : ℕ) : (p : ℤ) ∣ lucasSeqInt P Q m ↔ lucasRank P Q p ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hpP : (p : ℤ) ∣ P
    · rw [lucasRank_eq_two_of_dvd_P hp hpP hpQ]
      exact dvd_lucasSeqInt_iff_even_of_dvd_P hp hpP hpQ m
    · obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
      rw [dvd_lucasSeqInt_iff_dvd_lehmerSeqInt_of_not_dvd_P hp hpP,
        lucasRank_eq_lehmerRank_of_not_dvd_P hp hpP,
        @IsLehmerPair.dvd_lehmerSeqInt_iff ζ η (P ^ 2) Q hL p m hp.one_lt.le hm]
      exact and_iff_right (coprime_natAbs_of_prime_not_dvd hp hpQ)

variable (γ δ) in
private lemma cast_P_mul_lehmerCompanionInt_of_odd [h : IsLucasPair γ δ P Q]
    {k : ℕ} (hk : Odd k) : ((P * lehmerCompanionInt (P ^ 2) Q k : ℤ) : ℂ) = γ ^ k + δ ^ k := by
  obtain ⟨ζ, η, hswap, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  have hsum : ζ + η = (P : ℂ) := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h.add_eq, by rw [add_comm, h.add_eq]]
  have hpow : ζ ^ k + η ^ k = γ ^ k + δ ^ k := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, add_comm _ _]
  push_cast; rw [@IsLehmerPair.cast_lehmerCompanionInt_of_odd ζ η (P ^ 2) Q hL k hk, ← hsum,
    mul_div_cancel₀ _ (hsum.symm ▸ Int.cast_ne_zero.mpr h.P_ne_zero), hpow]

variable (γ δ) in
private lemma zmod_P_mul_lehmerCompanionInt_prime [IsLucasPair γ δ P Q]
    {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    (P : ZMod p) * (lehmerCompanionInt (P ^ 2) Q p : ZMod p) = (P : ZMod p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  have hmod : (lehmerCompanionInt (P ^ 2) Q p : ZMod p) = ((P ^ 2) ^ ((p - 1) / 2) : ZMod p) := by
    simpa only [Int.cast_pow] using ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      (@IsLehmerPair.dvd_lehmerCompanionInt_prime_sub_c1_pow ζ η (P ^ 2) Q hL p hp hp_odd)).symm
  have hp_eq : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨s, hs⟩ := hp.odd_of_ne_two hp_odd; omega
  rw [hmod, ← pow_mul, ← pow_succ', hp_eq]; exact ZMod.pow_card (P : ZMod p)

variable (γ δ) in
/-- Prime-index Lucas congruence: for any Lucas pair and odd prime $p$,
$L_p \equiv \left(\frac{P^2 - 4 Q}{p}\right) \pmod{p}$. -/
theorem dvd_lucasSeqInt_prime_sub_legendreSym [IsLucasPair γ δ P Q]
    {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    (p : ℤ) ∣ lucasSeqInt P Q p - legendreSym p (P ^ 2 - 4 * Q) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  have hodd : Odd p := hp.odd_of_ne_two hp_odd
  have hcong := @IsLehmerPair.dvd_lehmerSeqInt_prime_sub_disc_pow ζ η (P ^ 2) Q hL p hp hp_odd
  rw [← lucasSeqInt_of_odd P Q hodd] at hcong
  have hdiv : (p - 1) / 2 = p / 2 := by obtain ⟨s, hs⟩ := hodd; omega
  have h1 : (lucasSeqInt P Q p : ZMod p) = (((P ^ 2 - 4 * Q : ℤ) : ZMod p) ^ ((p - 1) / 2)) := by
    simpa only [Int.cast_pow] using ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hcong).symm
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (by rw [h1, hdiv, legendreSym.eq_pow])

variable (γ δ) in
/-- Carmichael's Theorem, part (ii)(a): for a Lucas pair and odd prime $p \nmid Q$ with
$p \mid P^2 - 4 Q$, $m_p = p$. -/
theorem lucasRank_eq_self_of_dvd_disc [IsLucasPair γ δ P Q] {p : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) (hpQ : ¬ (p : ℤ) ∣ Q) (hdisc : (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    lucasRank P Q p = p := by
  have hpP : ¬ (p : ℤ) ∣ P := fun hP ↦ by
    have h4Q : (p : ℤ) ∣ 4 * Q := by
      have h := dvd_sub (dvd_pow hP two_ne_zero) hdisc; rwa [sub_sub_cancel] at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4Q with hp4 | hQ
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp4))
      exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one)
    · exact hpQ hQ
  obtain ⟨ζ, η, _, hL⟩ := exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  rw [lucasRank_eq_lehmerRank_of_not_dvd_P hp hpP]
  exact @IsLehmerPair.lehmerRank_eq_self_of_dvd_disc ζ η (P ^ 2) Q hL p hp hp_odd
    (coprime_natAbs_of_prime_not_dvd hp hpQ) hdisc

variable (γ δ) in
/-- Carmichael's Theorem, part (ii)(b): for a Lucas pair and odd prime $p \nmid Q$ with
$\left(\frac{P^2 - 4 Q}{p}\right) = 1$, $m_p \mid p - 1$. -/
theorem lucasRank_dvd_sub_one_of_legendreSym_eq_one [h : IsLucasPair γ δ P Q]
    {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hleg : legendreSym p (P ^ 2 - 4 * Q) = 1) : lucasRank P Q p ∣ p - 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd
  have hid_int : P * lehmerCompanionInt (P ^ 2) Q p =
      P * lucasSeqInt P Q p - 2 * Q * lucasSeqInt P Q (p - 1) := by
    apply Int.cast_injective (α := ℂ)
    refine mul_left_cancel₀ (sub_ne_zero.mpr (gamma_ne_delta (γ := γ) (δ := δ) P Q)) ?_
    rw [hm, show 2 * m + 1 - 1 = 2 * m by omega]
    calc (γ - δ) * ((P * lehmerCompanionInt (P ^ 2) Q (2 * m + 1) : ℤ) : ℂ)
        = (γ + δ) * (γ ^ (2 * m + 1) - δ ^ (2 * m + 1)) -
            2 * (γ * δ) * (γ ^ (2 * m) - δ ^ (2 * m)) := by
          rw [cast_P_mul_lehmerCompanionInt_of_odd γ δ (P := P) (Q := Q) ⟨m, rfl⟩]; ring
      _ = (γ - δ) * ((P * lucasSeqInt P Q (2 * m + 1) -
            2 * Q * lucasSeqInt P Q (2 * m) : ℤ) : ℂ) := by
          rw [h.add_eq, h.mul_eq, ← sub_mul_cast_lucasSeqInt h.add_eq h.mul_eq (2 * m + 1),
            ← sub_mul_cast_lucasSeqInt h.add_eq h.mul_eq (2 * m)]; push_cast; ring
  have hLp : (lucasSeqInt P Q p : ZMod p) = 1 := by
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      (dvd_lucasSeqInt_prime_sub_legendreSym γ δ (P := P) (Q := Q) hp_odd)
    rw [hleg, Int.cast_one] at hc; exact hc.symm
  have hid := congrArg (Int.cast (R := ZMod p)) hid_int; push_cast at hid
  rw [zmod_P_mul_lehmerCompanionInt_prime γ δ (P := P) (Q := Q) hp_odd, hLp, mul_one] at hid
  have hzero : (2 : ZMod p) * (Q : ZMod p) * (lucasSeqInt P Q (p - 1) : ZMod p) = 0 := by
    linear_combination hid
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hQ_ne : (Q : ZMod p) ≠ 0 := fun h0 ↦ hpQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h0)
  exact (dvd_lucasSeqInt_iff γ δ hp hpQ (p - 1)).mp <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero h2_ne hQ_ne))

variable (γ δ) in
/-- Carmichael's Theorem, part (ii)(c): for a Lucas pair and odd prime $p \nmid Q$ with
$\left(\frac{P^2 - 4 Q}{p}\right) = -1$, $m_p \mid p + 1$. -/
theorem lucasRank_dvd_add_one_of_legendreSym_eq_neg_one [h : IsLucasPair γ δ P Q]
    {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hleg : legendreSym p (P ^ 2 - 4 * Q) = -1) : lucasRank P Q p ∣ p + 1 := by
  have hp : p.Prime := Fact.out
  have hid_int : 2 * lucasSeqInt P Q (p + 1) =
      P * lucasSeqInt P Q p + P * lehmerCompanionInt (P ^ 2) Q p := by
    apply Int.cast_injective (α := ℂ)
    refine mul_left_cancel₀ (sub_ne_zero.mpr (gamma_ne_delta (γ := γ) (δ := δ) P Q)) ?_
    calc (γ - δ) * ((2 * lucasSeqInt P Q (p + 1) : ℤ) : ℂ)
        = (γ + δ) * (γ ^ p - δ ^ p) + (γ - δ) * (γ ^ p + δ ^ p) := by
          push_cast
          linear_combination 2 * sub_mul_cast_lucasSeqInt h.add_eq h.mul_eq (p + 1)
      _ = (γ - δ) * ((P * lucasSeqInt P Q p + P * lehmerCompanionInt (P ^ 2) Q p : ℤ) : ℂ) := by
          rw [h.add_eq, ← sub_mul_cast_lucasSeqInt h.add_eq h.mul_eq p,
            ← cast_P_mul_lehmerCompanionInt_of_odd γ δ (P := P) (Q := Q) (hp.odd_of_ne_two hp_odd)]
          push_cast; ring
  have hLp : (lucasSeqInt P Q p : ZMod p) = -1 := by
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
      (dvd_lucasSeqInt_prime_sub_legendreSym γ δ (P := P) (Q := Q) hp_odd)
    rw [hleg, Int.cast_neg, Int.cast_one] at hc; exact hc.symm
  have hid := congrArg (Int.cast (R := ZMod p)) hid_int; push_cast at hid
  rw [zmod_P_mul_lehmerCompanionInt_prime γ δ (P := P) (Q := Q) hp_odd, hLp] at hid
  have hzero : (2 : ZMod p) * (lucasSeqInt P Q (p + 1) : ZMod p) = 0 := by linear_combination hid
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  exact (dvd_lucasSeqInt_iff γ δ hp hpQ (p + 1)).mp <|
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp hzero).resolve_left h2_ne)

end IsLucasPair

end LucasRankAndCarmichael

section LucasPrimitiveDivisor

/-- Predicate asserting that $\ell$ is a primitive prime divisor of $L_m(P, Q)$: $\ell$ is prime,
$\ell \mid L_m(P, Q)$, $\ell \nmid P^2 - 4 Q$, and $\ell \nmid L_k(P, Q)$ for $1 \le k < m$. -/
@[expose]
def IsLucasPrimitiveDivisor (P Q : ℤ) (m ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ (ℓ : ℤ) ∣ lucasSeqInt P Q m ∧ ¬ (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → ¬ (ℓ : ℤ) ∣ lucasSeqInt P Q k

@[grind =]
theorem isLucasPrimitiveDivisor_iff {P Q : ℤ} {m ℓ : ℕ} :
    IsLucasPrimitiveDivisor P Q m ℓ ↔ ℓ.Prime ∧ (ℓ : ℤ) ∣ lucasSeqInt P Q m ∧
      ¬ (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ ∀ k : ℕ, 1 ≤ k → k < m → ¬ (ℓ : ℤ) ∣ lucasSeqInt P Q k :=
  Iff.rfl

namespace IsLucasPair

variable {γ δ : ℂ} {P Q : ℤ}

variable (γ δ) in
/-- Every primitive divisor $\ell$ of $L_m(P, Q)$ ($m \ge 1$) satisfies $\ell \nmid Q$. -/
theorem not_dvd_Q_of_isLucasPrimitiveDivisor [IsLucasPair γ δ P Q] {m ℓ : ℕ} (hm : 1 ≤ m)
    (hprim : IsLucasPrimitiveDivisor P Q m ℓ) : ¬ (ℓ : ℤ) ∣ Q := fun hQ ↦
  not_dvd_lucasSeqInt_of_dvd_Q γ δ hprim.1 hQ hm hprim.2.1

variable (γ δ) in
/-- Any primitive divisor $\ell$ of $L_m(P, Q)$ ($m \ge 1$) has rank of apparition $m_\ell = m$. -/
theorem lucasRank_eq_of_isLucasPrimitiveDivisor [IsLucasPair γ δ P Q] {m ℓ : ℕ} (hm : 1 ≤ m)
    (hprim : IsLucasPrimitiveDivisor P Q m ℓ) : lucasRank P Q ℓ = m := by
  have hcop := coprime_natAbs_of_prime_not_dvd hprim.1
    (not_dvd_Q_of_isLucasPrimitiveDivisor γ δ hm hprim)
  refine le_antisymm (lucasRank_le_of_dvd hprim.1.one_lt.le hcop hm hprim.2.1) ?_
  by_contra! hlt
  exact hprim.2.2.2 (lucasRank P Q ℓ) (lucasRank_pos P hprim.1.one_lt.le hcop) hlt
    (dvd_lucasSeqInt_lucasRank P hprim.1.one_lt.le hcop)

/-- Every primitive divisor $\ell$ of $L_m(P, Q)$ ($m \ge 3$) satisfies $\ell \nmid P$. -/
theorem not_dvd_P_of_isLucasPrimitiveDivisor {P Q : ℤ} {m ℓ : ℕ} (hm : 3 ≤ m)
    (hprim : IsLucasPrimitiveDivisor P Q m ℓ) : ¬ (ℓ : ℤ) ∣ P := by
  simpa [lucasSeqInt_two] using hprim.2.2.2 2 (by omega) (by omega)

variable (γ δ) in
/-- Every primitive divisor $\ell$ of $L_m(P, Q)$ ($m \ge 4$) for a Lucas pair is odd. -/
theorem ne_two_of_isLucasPrimitiveDivisor [IsLucasPair γ δ P Q] {m ℓ : ℕ} (hm : 4 ≤ m)
    (hprim : IsLucasPrimitiveDivisor P Q m ℓ) : ℓ ≠ 2 := by
  rintro rfl
  have hrank := lucasRank_eq_of_isLucasPrimitiveDivisor γ δ (by omega) hprim
  rcases lucasRank_two_eq_two_or_three (P := P)
    (not_dvd_Q_of_isLucasPrimitiveDivisor γ δ (by omega) hprim) with h2 | h3 <;> omega

variable (γ δ) in
/-- Congruence for odd primitive divisors: if $\ell \ne 2$ is a primitive divisor of $L_m(P, Q)$
($m \ge 1$) for a Lucas pair, then $m \mid \ell - 1$ or $m \mid \ell + 1$. -/
theorem dvd_sub_one_or_add_one_of_isLucasPrimitiveDivisor [IsLucasPair γ δ P Q] {m ℓ : ℕ}
    (hm : 1 ≤ m) (hprim : IsLucasPrimitiveDivisor P Q m ℓ) (hℓ_odd : ℓ ≠ 2) :
    m ∣ ℓ - 1 ∨ m ∣ ℓ + 1 := by
  have : Fact ℓ.Prime := ⟨hprim.1⟩
  have hℓQ := not_dvd_Q_of_isLucasPrimitiveDivisor γ δ hm hprim
  have hrank := lucasRank_eq_of_isLucasPrimitiveDivisor γ δ hm hprim
  have hdisc_ne : ((P ^ 2 - 4 * Q : ℤ) : ZMod ℓ) ≠ 0 := fun h0 ↦
    hprim.2.2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h0)
  rcases legendreSym.eq_one_or_neg_one ℓ hdisc_ne with h1 | hm1
  · exact Or.inl (hrank ▸ lucasRank_dvd_sub_one_of_legendreSym_eq_one γ δ hℓ_odd hℓQ h1)
  · exact Or.inr (hrank ▸ lucasRank_dvd_add_one_of_legendreSym_eq_neg_one γ δ hℓ_odd hℓQ hm1)

end IsLucasPair

end LucasPrimitiveDivisor

section NonVacuityWitnesses

/-- Fibonacci Lucas pair witness $((1 + \sqrt{5}) / 2, (1 - \sqrt{5}) / 2, 1, -1)$. -/
instance instIsLucasPairFib : IsLucasPair fibLehmerZeta fibLehmerEta 1 (-1) :=
  ⟨by rw [fibLehmerZeta_def, fibLehmerEta_def]; norm_cast; ring, instIsLehmerPairFib.mul_eq,
    by decide, by decide, Int.isCoprime_iff_nat_coprime.mpr (by decide),
    fun _ hk ↦ instIsLehmerPairFib.div_pow_ne_one hk⟩

/-- Pell Lucas pair witness $(1 + \sqrt{2}, 1 - \sqrt{2}, 2, -1)$. -/
theorem isLucasPair_pell :
    IsLucasPair ((1 + Real.sqrt 2 : ℝ) : ℂ) ((1 - Real.sqrt 2 : ℝ) : ℂ) 2 (-1) := by
  have hs2 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_cast; ring, ?_, by decide, by decide,
    Int.isCoprime_iff_nat_coprime.mpr (by decide), fun k hk hpow ↦ ?_⟩
  · exact_mod_cast (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
      (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = (-1 : ℝ))
  · have hdiv : 1 < ‖((1 + Real.sqrt 2 : ℝ) : ℂ) / ((1 - Real.sqrt 2 : ℝ) : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_neg (by linarith), one_lt_div (by linarith)]; linarith
    have h1 := one_lt_pow₀ hdiv (by omega : k ≠ 0)
    rw [← norm_pow, hpow, norm_one] at h1; exact lt_irrefl 1 h1

/-- Non-vacuity and non-tautology witnesses for `IsLucasPair`. -/
theorem exists_isLucasPair_and_not :
    (∃ (γ δ : ℂ) (P Q : ℤ), IsLucasPair γ δ P Q) ∧
      ∃ (γ δ : ℂ) (P Q : ℤ), ¬ IsLucasPair γ δ P Q :=
  ⟨⟨fibLehmerZeta, fibLehmerEta, 1, -1, inferInstance⟩,
   ⟨1 + Complex.I, 1 - Complex.I, 2, 2, fun h ↦
     absurd (Int.isCoprime_iff_nat_coprime.mp h.coprime) (by decide)⟩⟩

/-- Fibonacci and Pell rank witnesses: $m_2(1, -1) = 3$, $m_5(1, -1) = 5$, and $m_2(2, -1) = 2$. -/
theorem lucasRank_fib_and_pell :
    lucasRank 1 (-1) 2 = 3 ∧ lucasRank 1 (-1) 5 = 5 ∧ lucasRank 2 (-1) 2 = 2 :=
  ⟨lucasRank_two_of_not_dvd_P (by decide) (by decide), IsLucasPair.lucasRank_eq_self_of_dvd_disc
    fibLehmerZeta fibLehmerEta (by decide) (by decide) (by decide) (by decide),
   lucasRank_eq_two_of_dvd_P Nat.prime_two (by decide) (by decide)⟩

/-- Non-vacuity and non-tautology witnesses for `IsLucasPrimitiveDivisor`. -/
theorem exists_isLucasPrimitiveDivisor_and_not :
    (∃ (P Q : ℤ) (m ℓ : ℕ), IsLucasPrimitiveDivisor P Q m ℓ) ∧
      ∃ (P Q : ℤ) (m ℓ : ℕ), ¬ IsLucasPrimitiveDivisor P Q m ℓ :=
  ⟨⟨1, -1, 4, 3, by
      refine ⟨by decide, by decide, by decide, fun k _ _ ↦ ?_⟩; interval_cases k <;> decide⟩,
   ⟨2, -1, 2, 2, fun h ↦ h.2.2.1 (by decide)⟩⟩

-- Imaginary-quadratic Lucas pair witness $(1 + \sqrt{2}\, i, 1 - \sqrt{2}\, i, 2, 3)$ and
-- negative rank witness $3 \nmid L_m(2, 3)$ ($m \ge 1$), $m_3(2, 3) = 0$ when $p \mid Q$.
example {m : ℕ} (hm : 1 ≤ m) :
    ¬ (3 : ℤ) ∣ lucasSeqInt 2 3 m ∧ lucasRank 2 3 3 = 0 := by
  have hLP := isLucasPair_quadImag (u := 1) (v := 1) (d := 2) (by decide) (by decide) (by decide)
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)
  exact ⟨@IsLucasPair.not_dvd_lucasSeqInt_of_dvd_Q _ _ 2 3 hLP 3 m (by decide) (by decide) hm,
    lucasRank_eq_zero_of_dvd_Q (by decide) (by decide)⟩

end NonVacuityWitnesses
