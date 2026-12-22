module

public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
import PaperLib.NumberTheory.ClassFieldHecke.DeuringExistence
import PaperLib.NumberTheory.ClassFieldHecke.DeuringReduction
import PaperLib.NumberTheory.ClassFieldHecke.EndomorphismOrder
import PaperLib.NumberTheory.ClassFieldHecke.HassePolynomial
import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity
import PaperLib.NumberTheory.ClassFieldHecke.IdealAction
import PaperLib.NumberTheory.ClassFieldHecke.IsogenyVolcano
import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

/-!
# Schoof's Elliptic Curve Isomorphism-Class and Full-Torsion Counting Theorems

This module proves Schoof's exact counts (Schoof 1987, Theorems 4.6 and 4.9) for the number of
`F`-isomorphism classes of elliptic curves over a finite field `F` with given Frobenius trace `t`
(and optionally full rational `n`-torsion `E(F)[n] ≃+ (ZMod n)²`):

1. **Fundamental-factor nonemptiness and volcano descent**: every ordinary fiber
   `curveFiber F t D` (`p ∤ t`, `D > 0`, `D % 4 ∈ {0, 3}`, `c² D = 4 |F| - t²`) is nonempty by
   factoring `D = d² D_K` with `D_K` fundamental, invoking
   `DeuringExistence.nonempty_curveFiber_of_fundamental`, and descending along `d`
   (`Nat.Coprime d p`) via `IsogenyVolcano`.
2. **Supersingular fiber nonemptiness** (`p ≥ 5`, `|F| = p ^ (2k + 1)`):
   - for `p ≡ 1 (mod 4)`, `DeuringReduction.exists_supersingular_of_prime` yields a curve in
     `curveFiber F 0 (4 * p)`;
   - for `p ≡ 3 (mod 4)`, the curve `y² = x³ - x` over `F` is supersingular with trace `0` and
     full rational `2`-torsion, placing it in `curveFiber F 0 p`, and volcano descent at `2`
     places a `2`-isogenous curve in `curveFiber F 0 (4 * p)`.
3. **Burnside mass squeeze**: combining the lower bound `m ≥ 1` on every nonempty `Pic(O)`-orbit
   fiber (`IdealAction.exists_orbitCount_of_curveFiber`) with the exact Burnside total/ordinary
   mass formulas (`BurnsideMass`, `SupersingularMass`, `HassePolynomial`, `HurwitzIdentity`)
   forces `m = 1` on every ordinary fiber and every odd-degree supersingular fiber (`p ≥ 5`).
4. **Schoof counts**: summing `m = 1` fibers over `g² ∣ N` via
   `TauCeti.BinaryQuadraticForm.card_reducedForms` proves `schoof_isoClassCount` and
   `schoof_torsionIsoClassCount`.
-/

open WeierstrassCurve TauCeti TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.IdealAction TauCeti.IsogenyVolcano
open scoped BigOperators Finset

namespace TauCeti.SchoofCount

/-! ### 1. Fundamental Factorization and Ordinary Fiber Nonemptiness -/

section ArithmeticAndOrdinary

/-- Every positive integer `D ≡ 0, 3 (mod 4)` factors as `d² * D_K` with `D_K` fundamental. -/
private lemma exists_fundamental_factor (D : ℕ) (hD : 0 < D)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ d D_K : ℕ, 0 < d ∧ 0 < D_K ∧ (D_K % 4 = 0 ∨ D_K % 4 = 3) ∧
      (∀ e : ℕ, 0 < e → e ^ 2 ∣ D_K →
        ((D_K / e ^ 2) % 4 = 0 ∨ (D_K / e ^ 2) % 4 = 3) → e = 1) ∧
      D = d ^ 2 * D_K := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hfund : ∀ e : ℕ, 0 < e → e ^ 2 ∣ D →
        ((D / e ^ 2) % 4 = 0 ∨ (D / e ^ 2) % 4 = 3) → e = 1
    · exact ⟨1, D, one_pos, hD, hmod, hfund, by simp⟩
    · push Not at hfund
      obtain ⟨e, he_pos, he_dvd, he_mod, he_ne1⟩ := hfund
      have he2 : 2 ≤ e := by omega
      have hesq_gt1 : 1 < e ^ 2 := by nlinarith
      have hdiv_pos : 0 < D / e ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd hD he_dvd) (pow_pos he_pos 2)
      have hdiv_lt : D / e ^ 2 < D := Nat.div_lt_self hD hesq_gt1
      obtain ⟨d', D_K, hd'_pos, hDK_pos, hDK_mod, hDK_fund, hdiv_eq⟩ :=
        ih (D / e ^ 2) hdiv_lt hdiv_pos he_mod
      refine ⟨e * d', D_K, Nat.mul_pos he_pos hd'_pos, hDK_pos, hDK_mod, hDK_fund, ?_⟩
      rw [mul_pow, mul_assoc, ← hdiv_eq, Nat.mul_div_cancel' he_dvd]

/-- For a prime `p` and odd `r`, `p ^ r` is not a square. -/
private lemma not_isSquare_prime_pow_odd {p k : ℕ} (hp : p.Prime) :
    ¬ IsSquare (p ^ (2 * k + 1)) := by
  rintro ⟨m, hm⟩
  have hm0 : m ≠ 0 := fun h ↦ by simp [h, hp.ne_zero] at hm
  have hv := congrArg (fun n : ℕ ↦ n.factorization p) hm
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
    Nat.factorization_mul hm0 hm0, add_apply] at hv
  omega

/-- Every ordinary discriminant fiber `curveFiber F t D` with `c² D = 4 |F| - t²` is nonempty. -/
private lemma nonempty_curveFiber_ordinary.{u} {F : Type u} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) [CharP F p] {t : ℤ} {D : ℕ}
    (ht : ¬ (p : ℤ) ∣ t) (hD_pos : 0 < D) (hD_mod : D % 4 = 0 ∨ D % 4 = 3)
    (hdvd : ∃ c : ℕ, 0 < c ∧ (c : ℤ) ^ 2 * (D : ℤ) = 4 * (Nat.card F : ℤ) - t ^ 2) :
    (curveFiber F t D).Nonempty := by
  obtain ⟨c, hc_pos, hc_eq⟩ := hdvd
  obtain ⟨d, D_K, hd_pos, hDK_pos, hDK_mod, hDK_fund, hD_eq⟩ :=
    exists_fundamental_factor D hD_pos hD_mod
  have hnorm : ((c * d : ℕ) : ℤ) ^ 2 * (D_K : ℤ) = 4 * (Nat.card F : ℤ) - t ^ 2 := by
    rw [← hc_eq, hD_eq]; push_cast; ring
  have hne_DK : (curveFiber F t D_K).Nonempty :=
    DeuringExistence.nonempty_curveFiber_of_fundamental hp ht
      (Nat.mul_pos hc_pos hd_pos) hDK_pos hDK_mod hDK_fund hnorm
  have hp_card : (p : ℤ) ∣ (Nat.card F : ℤ) := by
    let _ := Fintype.ofFinite F
    obtain ⟨a, -, ha⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card, ha, Nat.cast_pow]
    exact dvd_pow_self _ a.ne_zero
  have hndvd_p : ¬ p ∣ d := by
    intro hpd
    have hpdZ : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hp_rhs : (p : ℤ) ∣ 4 * (Nat.card F : ℤ) - t ^ 2 := by
      rw [← hnorm]
      refine dvd_mul_of_dvd_left ?_ _
      rw [Nat.cast_mul, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_pow hpdZ two_ne_zero) _
    have hp_tsq : (p : ℤ) ∣ t ^ 2 := by
      have h1 := dvd_sub (dvd_mul_of_dvd_right hp_card 4) hp_rhs
      simpa using h1
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact ht (hp_primeZ.dvd_of_dvd_pow hp_tsq)
  have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hndvd_p).symm
  have hdvd_DK : ((d : ℤ) ^ 2 * (D_K : ℤ)) ∣ (4 * (Nat.card F : ℤ) - t ^ 2) := by
    refine ⟨(c : ℤ) ^ 2, ?_⟩
    rw [← hnorm]; push_cast; ring
  have hres := nonempty_curveFiber_mul_sq_nat_of_nonempty hp hDK_pos hd_pos hcop hdvd_DK hne_DK
  rwa [← hD_eq] at hres

end ArithmeticAndOrdinary

/-! ### 2. Supersingular Fiber Nonemptiness for `p ≥ 5` and Odd Degree -/

section SupersingularNonempty

/-- Any additive abelian group with 4 distinct elements `{0, a, b, c}` of exponent `2` is
isomorphic to `ZMod 2 × ZMod 2`. -/
private lemma nonempty_addEquiv_kleinFour {G : Type*} [AddCommGroup G]
    (a b c : G) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hexp : ∀ g : G, g + g = 0)
    (hall : ∀ g : G, g = 0 ∨ g = a ∨ g = b ∨ g = c) :
    Nonempty (G ≃+ (ZMod 2 × ZMod 2)) := by
  have hne_add : ∀ x y : G, x ≠ 0 → y ≠ 0 → x ≠ y →
      x + y ≠ 0 ∧ x + y ≠ x ∧ x + y ≠ y := by
    intro x y hx hy hxy
    refine ⟨fun h0 ↦ hxy ?_, fun hx' ↦ hy ?_, fun hy' ↦ hx ?_⟩
    · calc x = x + (y + y) := by rw [hexp y, add_zero]
        _ = (x + y) + y := by abel
        _ = y := by rw [h0, zero_add]
    · calc y = (x + y) - x := by abel
        _ = 0 := by rw [hx', sub_self]
    · calc x = (x + y) - y := by abel
        _ = 0 := by rw [hy', sub_self]
  have hab_eq : a + b = c := by
    have ⟨h0, ha', hb'⟩ := hne_add a b ha0 hb0 hab
    rcases hall (a + b) with h | h | h | h
    · exact (h0 h).elim
    · exact (ha' h).elim
    · exact (hb' h).elim
    · exact h
  have hac_eq : a + c = b := by
    calc a + c = a + (a + b) := by rw [← hab_eq]
      _ = (a + a) + b := by abel
      _ = b := by rw [hexp a, zero_add]
  have hbc_eq : b + c = a := by
    calc b + c = b + (a + b) := by rw [← hab_eq]
      _ = (b + b) + a := by abel
      _ = a := by rw [hexp b, zero_add]
  let f : ZMod 2 × ZMod 2 → G := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then 0 else b) else (if p.2 = 0 then a else c)
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hadd : ∀ p q : ZMod 2 × ZMod 2, f (p + q) = f p + f q := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    rcases hz2 u₁ with rfl | rfl <;> rcases hz2 v₁ with rfl | rfl <;>
      rcases hz2 u₂ with rfl | rfl <;> rcases hz2 v₂ with rfl | rfl <;>
      simp only [f, Prod.mk_add_mk, zero_add, add_zero, h11, h10, ↓reduceIte]
    all_goals first
      | exact (hexp _).symm
      | exact hab_eq.symm
      | exact ((add_comm b a).trans hab_eq).symm
      | exact hac_eq.symm
      | exact ((add_comm c a).trans hac_eq).symm
      | exact hbc_eq.symm
      | exact ((add_comm c b).trans hbc_eq).symm
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      rcases hz2 u₁ with rfl | rfl <;> rcases hz2 v₁ with rfl | rfl <;>
        rcases hz2 u₂ with rfl | rfl <;> rcases hz2 v₂ with rfl | rfl <;>
        simp only [f, h10, ↓reduceIte] at h
      all_goals first
        | rfl
        | exact (ha0 h).elim | exact (ha0 h.symm).elim
        | exact (hb0 h).elim | exact (hb0 h.symm).elim
        | exact (hc0 h).elim | exact (hc0 h.symm).elim
        | exact (hab h).elim | exact (hab h.symm).elim
        | exact (hac h).elim | exact (hac h.symm).elim
        | exact (hbc h).elim | exact (hbc h.symm).elim
    · intro g
      rcases hall g with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), by simp [f]⟩
      · exact ⟨(1, 0), by simp [f]⟩
      · exact ⟨(0, 1), by simp [f]⟩
      · exact ⟨(1, 1), by simp [f]⟩
  let hom : (ZMod 2 × ZMod 2) →+ G :=
    { toFun := f, map_zero' := by simp [f], map_add' := hadd }
  exact ⟨(AddEquiv.ofBijective hom hbij).symm⟩

/-- Over a finite field `F` with `|F| = p ^ (2k + 1)`, prime `p ≥ 5`, and `p ≡ 1 (mod 4)`,
the supersingular fiber `curveFiber F 0 (4 * p)` is nonempty. -/
private lemma nonempty_curveFiber_ss_of_mod_one.{u} {F : Type u} [Field F] [Finite F]
    {p k : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) (hp1 : p % 4 = 1)
    (hq : Nat.card F = p ^ (2 * k + 1)) :
    (curveFiber F 0 (4 * p)).Nonempty := by
  have _ : ExpChar F p := ExpChar.prime hp
  obtain ⟨W, hW, hss⟩ := DeuringReduction.exists_supersingular_of_prime (F := F) hp
  have htr : W.frobeniusTrace = 0 :=
    SupersingularMass.frobeniusTrace_eq_zero_of_isSupersingular_odd hp hp5 hq W hss
  have hnsq : ¬ IsSquare (Nat.card F) := hq ▸ not_isSquare_prime_pow_odd hp
  have hπ := frobenius_notMem_intCast_of_not_isSquare (W := W) hnsq
  obtain ⟨d, hd_pos, hd_eq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_four_prime_of_isSupersingular_odd
      hπ hp hp5 ⟨k, rfl⟩ hq hss
  have hd_dvd : d ^ 2 ∣ 4 * p := ⟨QuadraticEnd.endDiscr W hπ, hd_eq.symm⟩
  have hndvd_p : ¬ p ∣ d := fun hpd ↦ by
    have hpsq : p ^ 2 ∣ 4 * p := dvd_trans (pow_dvd_pow_of_dvd hpd 2) hd_dvd
    have hp4 : p ∣ 4 := by
      obtain ⟨m, hm⟩ := hpsq
      exact ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)⟩
    have := Nat.le_of_dvd (by decide) hp4
    omega
  have hcop : Nat.Coprime (d ^ 2) p := (hp.coprime_iff_not_dvd.mpr hndvd_p).symm.pow_left 2
  have hd_dvd4 : d ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hd_dvd
  have hd_le2 : d ≤ 2 := by
    have := Nat.le_of_dvd (by decide) hd_dvd4
    nlinarith
  have hd1 : d = 1 := by
    by_contra hne
    have hd2 : d = 2 := by omega
    subst hd2
    have hdiscr_p : QuadraticEnd.endDiscr W hπ = p := by omega
    have hmod := QuadraticEnd.endDiscr_mod_four hπ
    omega
  have hdiscr_4p : QuadraticEnd.endDiscr W hπ = 4 * p := by
    rw [hd1, one_pow, one_mul] at hd_eq; exact hd_eq
  refine ⟨Quotient.mk (isoSetoid F) ⟨W, hW⟩, ?_, ?_⟩
  · rw [IsoClass.frobeniusTrace_mk]; exact htr
  · rw [isoClassEndDiscr_mk _ hπ, hdiscr_4p]

/-- Over a finite field `F` with `|F| = p ^ (2k + 1)`, prime `p ≥ 5`, and `p ≡ 3 (mod 4)`,
both supersingular fibers `curveFiber F 0 p` and `curveFiber F 0 (4 * p)` are nonempty. -/
private lemma nonempty_curveFiber_ss_of_mod_three.{u} {F : Type u} [Field F] [Finite F]
    {p k : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    (hq : Nat.card F = p ^ (2 * k + 1)) :
    (curveFiber F 0 p).Nonempty ∧ (curveFiber F 0 (4 * p)).Nonempty := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : ExpChar F p := ExpChar.prime hp
  have hq_fin : Fintype.card F = p ^ (2 * k + 1) := by rwa [← Nat.card_eq_fintype_card]
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0))
    omega
  -- `|F| ≡ 3 (mod 4)`, so `-1` is not a square in `F`.
  have hmod4 : Fintype.card F % 4 = 3 := by
    rw [hq_fin]
    clear hq hq_fin
    induction k with
    | zero => simpa using hp3
    | succ n ih =>
      have hp2 : (p ^ 2) % 4 = 1 := by rw [sq, Nat.mul_mod, hp3]
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hp2]
  have hcard5 : 5 ≤ Fintype.card F := by
    rw [hq_fin]
    exact le_trans hp5 (le_trans (by simp : p ≤ p ^ 1)
      (Nat.pow_le_pow_right hp.pos (by omega)))
  have hhalf_odd : Odd ((Fintype.card F - 1) / 2) := ⟨(Fintype.card F - 3) / 4, by omega⟩
  have h2half : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
  have hneg1_nsq : ¬ IsSquare (-1 : F) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
    have h1 : (-1 : F) ^ ((Fintype.card F - 1) / 2) = 1 := by
      rw [ha, ← sq, ← pow_mul, h2half, FiniteField.pow_card_sub_one_eq_one a ha0]
    rw [Odd.neg_one_pow hhalf_odd] at h1
    exact h2F (by linear_combination -h1)
  have hsq_or_neg_sq : ∀ a : F, a ≠ 0 → IsSquare a ∨ IsSquare (-a) := by
    intro a ha0
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha0))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (-1))
    have hn_odd : ¬ (2 : ℤ) ∣ n := by
      rintro ⟨r, rfl⟩
      apply hneg1_nsq
      refine ⟨((g ^ r : Fˣ) : F), ?_⟩
      have : (g ^ r : Fˣ) * (g ^ r : Fˣ) = -1 := by rw [← zpow_add, ← two_mul, hn]
      simpa using (congrArg Units.val this).symm
    rcases Int.even_or_odd m with ⟨r, hm'⟩ | ⟨r, hm'⟩
    · left
      refine ⟨((g ^ r : Fˣ) : F), ?_⟩
      have : (g ^ r : Fˣ) * (g ^ r : Fˣ) = Units.mk0 a ha0 := by
        rw [← zpow_add, ← hm', hm]
      simpa using (congrArg Units.val this).symm
    · right
      obtain ⟨s, hs⟩ :=
        (Int.even_or_odd n).resolve_left fun ⟨s, hs⟩ ↦ hn_odd ⟨s, by omega⟩
      refine ⟨((g ^ (r + s + 1) : Fˣ) : F), ?_⟩
      have hts : (r + s + 1) + (r + s + 1) = m + n := by omega
      have : (g ^ (r + s + 1) : Fˣ) * (g ^ (r + s + 1) : Fˣ) = -(Units.mk0 a ha0) := by
        rw [← zpow_add, hts, zpow_add, hm, hn]; simp
      simpa using (congrArg Units.val this).symm
  have hcnt_pair : ∀ c : F,
      (Finset.univ.filter (fun y : F ↦ y ^ 2 = c)).card +
      (Finset.univ.filter (fun y : F ↦ y ^ 2 = -c)).card = 2 := by
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have h0 : Finset.univ.filter (fun y : F ↦ y ^ 2 = 0) = {0} := by ext y; simp
      rw [neg_zero, h0, Finset.card_singleton]
    · have hcard_sq : ∀ d : F, d ≠ 0 → IsSquare d →
          (Finset.univ.filter (fun y : F ↦ y ^ 2 = d)).card = 2 := by
        rintro d hd ⟨y₀, hy₀⟩
        have hy₀0 : y₀ ≠ 0 := fun h ↦ hd (by simp [hy₀, h])
        have hne : y₀ ≠ -y₀ := fun heq ↦ hy₀0
          ((mul_eq_zero.mp (by linear_combination heq : (2 : F) * y₀ = 0)).resolve_left h2F)
        have hset : Finset.univ.filter (fun y : F ↦ y ^ 2 = d) = {y₀, -y₀} := by
          ext y; simp [hy₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hne]
      have hcard_nsq : ∀ d : F, ¬ IsSquare d →
          (Finset.univ.filter (fun y : F ↦ y ^ 2 = d)).card = 0 := fun d hnsq ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hnsq ⟨y, by rw [← sq, hy]⟩
      rcases hsq_or_neg_sq c hc0 with h1 | h2
      · have hnsq : ¬ IsSquare (-c) := fun h2 ↦ by
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          have ha0 : a ≠ 0 := fun h ↦ hc0 (by simp [ha, h])
          refine hneg1_nsq ⟨b / a, ?_⟩
          field_simp [ha0]; linear_combination hb + ha
        rw [hcard_sq c hc0 h1, hcard_nsq (-c) hnsq]
      · have hnsq : ¬ IsSquare c := fun h1 ↦ by
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          have ha0 : a ≠ 0 := fun h ↦ hc0 (by simp [ha, h])
          refine hneg1_nsq ⟨b / a, ?_⟩
          field_simp [ha0]; linear_combination hb + ha
        rw [hcard_nsq c hnsq, hcard_sq (-c) (neg_ne_zero.mpr hc0) h2]
  -- Consider `W : y² = x³ - x` over `F`.
  let W : WeierstrassCurve F := ⟨0, 0, 0, -1, 0⟩
  have hW_ell : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W.Δ = (2 : F) ^ 6 := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]; exact (pow_ne_zero 6 h2F).isUnit
  have hW_tr : W.frobeniusTrace = 0 := by
    rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have haff : Fintype.card {P : F × F // W.toAffine.Equation P.1 P.2} =
        ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card := by
      have heq : Fintype.card {P : F × F // W.toAffine.Equation P.1 P.2} =
          Fintype.card (Σ x : F, {y : F // y ^ 2 = x ^ 3 - x}) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, ?_⟩⟩
            invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, ?_⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
        · rw [WeierstrassCurve.Affine.equation_iff] at h
          simp only [W] at h
          linear_combination h
        · rw [WeierstrassCurve.Affine.equation_iff]
          simp only [W]
          linear_combination h
      rw [heq, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦ Fintype.card_subtype _
    have h2sum : 2 * ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card =
        2 * Fintype.card F := by
      have hneg_sum : ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card =
          ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 - x))).card := by
        refine Fintype.sum_equiv (Equiv.neg F) _ _ fun x ↦ ?_
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply]
        rw [show -((-x) ^ 3 - -x) = x ^ 3 - x by ring]
      calc 2 * ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card
          = (∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card) +
            (∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 - x))).card) := by
              rw [two_mul, ← hneg_sum]
        _ = ∑ x : F, ((Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card +
            (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 - x))).card) :=
              Finset.sum_add_distrib.symm
        _ = ∑ _x : F, 2 := Finset.sum_congr rfl fun x _ ↦ hcnt_pair (x ^ 3 - x)
        _ = 2 * Fintype.card F := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hsum_eq : ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x)).card =
        Fintype.card F := by omega
    rw [haff, hsum_eq]; omega
  have hW_ss : W.IsSupersingular p :=
    (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p W).mpr
      (by rw [hW_tr]; exact dvd_zero _)
  -- Show `W(F)[2] ≃+ ZMod 2 × ZMod 2`.
  have hW_nonsing : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 → W.toAffine.Nonsingular x 0 := by
    intro x hx
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hW_ell.isUnit.ne_zero,
      WeierstrassCurve.Affine.equation_iff]
    simp only [W]
    rcases hx with rfl | rfl | rfl <;> ring
  let P₀ : W.toAffine.Point := .some 0 0 (hW_nonsing 0 (Or.inl rfl))
  let P₁ : W.toAffine.Point := .some 1 0 (hW_nonsing 1 (Or.inr (Or.inl rfl)))
  let P₂ : W.toAffine.Point := .some (-1) 0 (hW_nonsing (-1) (Or.inr (Or.inr rfl)))
  have h2tors_mk : ∀ (x : F) (hx : W.toAffine.Nonsingular x 0),
      (WeierstrassCurve.Affine.Point.some x 0 hx : W.toAffine.Point) ∈
        AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := fun x hx ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [two_nsmul]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
        simp [WeierstrassCurve.Affine.negY, W])
  let g₀ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := ⟨P₀, h2tors_mk 0 _⟩
  let g₁ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := ⟨P₁, h2tors_mk 1 _⟩
  let g₂ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := ⟨P₂, h2tors_mk (-1) _⟩
  have h1ne_neg1 : (1 : F) ≠ -1 := fun h ↦ h2F (by linear_combination h)
  have h2tors :
      Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)) := by
    refine nonempty_addEquiv_kleinFour g₀ g₁ g₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact WeierstrassCurve.Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
    · intro h; exact WeierstrassCurve.Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
    · intro h; exact WeierstrassCurve.Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
    · intro h
      have hv := congrArg Subtype.val h
      simp only [g₀, g₁, P₀, P₁, WeierstrassCurve.Affine.Point.some.injEq] at hv
      exact zero_ne_one hv.1
    · intro h
      have hv := congrArg Subtype.val h
      simp only [g₀, g₂, P₀, P₂, WeierstrassCurve.Affine.Point.some.injEq] at hv
      exact (neg_ne_zero.mpr one_ne_zero) hv.1.symm
    · intro h
      have hv := congrArg Subtype.val h
      simp only [g₁, g₂, P₁, P₂, WeierstrassCurve.Affine.Point.some.injEq] at hv
      exact h1ne_neg1 hv.1
    · intro g
      apply Subtype.ext
      have hg := AddSubgroup.torsionBy.nsmul_iff.mp g.property
      rwa [two_nsmul] at hg
    · rintro ⟨P, hP⟩
      rcases P with _ | @⟨x, y, hxy⟩
      · exact Or.inl (Subtype.ext rfl)
      · have h2P := AddSubgroup.torsionBy.nsmul_iff.mp hP
        rw [two_nsmul] at h2P
        have hneg : (WeierstrassCurve.Affine.Point.some x y hxy : W.toAffine.Point) =
            -(WeierstrassCurve.Affine.Point.some x y hxy : W.toAffine.Point) :=
          eq_neg_of_add_eq_zero_left h2P
        rw [WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq] at hneg
        have hy0 : y = 0 := by
          have hyneg : y = -y := by simpa [WeierstrassCurve.Affine.negY, W] using hneg.2
          exact (mul_eq_zero.mp (by linear_combination hyneg : (2 : F) * y = 0)).resolve_left h2F
        subst hy0
        have heq := (WeierstrassCurve.Affine.equation_iff x 0).mp hxy.1
        simp only [W] at heq
        have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp hfac with h01 | hneg1
        · rcases mul_eq_zero.mp h01 with rfl | hx1
          · exact Or.inr (Or.inl (Subtype.ext rfl))
          · have : x = 1 := sub_eq_zero.mp hx1
            subst this
            exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
        · have : x = -1 := eq_neg_of_add_eq_zero_left hneg1
          subst this
          exact Or.inr (Or.inr (Or.inr (Subtype.ext rfl)))
  -- Deduce an endomorphism `α` with `α² - α + ((p + 1) / 4) = 0`, hence `endDiscr W = p`.
  obtain ⟨f, hf⟩ :=
    (hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius W (n := 2)
      (by simpa using h2F)).mp h2tors
  obtain ⟨γ, hγsq, hγπ⟩ :=
    SupersingularMass.exists_endomorphism_sq_eq_neg_prime_of_isSupersingular_odd hp hp5 hq W hW_ss
  have hpk_odd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨m, hm⟩ := hpk_odd
  let α : Isogeny.Hom W.toAffine W.toAffine := f + (m : ℤ) • γ
  have h2α : (2 : ℤ) • α = 1 - γ := by
    have hfZ : (2 : ℤ) • f = 1 - Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine) := by
      simpa using hf
    have hpkZ : ((p ^ k : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [hpkZ] at hγπ
    calc (2 : ℤ) • α = (2 : ℤ) • f + (2 : ℤ) • ((m : ℤ) • γ) := by rw [smul_add]
      _ = 1 - ((2 * (m : ℤ) + 1) • γ) + (2 * (m : ℤ)) • γ := by
            rw [hfZ, ← hγπ, smul_smul]
      _ = 1 - γ := by
            rw [add_smul, one_smul]; abel
  have hγ_eq : γ = 1 - (2 : ℤ) • α := by
    calc γ = 1 - (1 - γ) := by abel
      _ = 1 - (2 : ℤ) • α := by rw [← h2α]
  let c₀ : ℤ := ((p + 1) / 4 : ℕ)
  have hc₀ : 4 * c₀ = (p : ℤ) + 1 := by omega
  have h4α : (4 : ℤ) • (α * α - (1 : ℤ) • α + c₀ • 1) = 0 := by
    have hsq : γ * γ = 1 - (4 : ℤ) • α + (4 : ℤ) • (α * α) := by
      have h22 : (2 : ℤ) • α + (2 : ℤ) • α = (4 : ℤ) • α := by rw [← add_smul]; rfl
      calc γ * γ = (1 - (2 : ℤ) • α) * (1 - (2 : ℤ) • α) := by rw [hγ_eq]
        _ = 1 - (2 : ℤ) • α - ((2 : ℤ) • α - (2 : ℤ) • ((2 : ℤ) • (α * α))) := by
              simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
                smul_sub]
        _ = 1 - ((2 : ℤ) • α + (2 : ℤ) • α) + (4 : ℤ) • (α * α) := by
              rw [smul_smul, show (2 : ℤ) * 2 = 4 by rfl]; abel
        _ = 1 - (4 : ℤ) • α + (4 : ℤ) • (α * α) := by rw [h22]
    have hzero : 1 - (4 : ℤ) • α + (4 : ℤ) • (α * α) + (p : ℤ) • 1 = 0 := by
      rw [← hsq, hγsq, neg_smul, neg_add_cancel]
    calc (4 : ℤ) • (α * α - (1 : ℤ) • α + c₀ • 1)
        = (4 : ℤ) • (α * α) - (4 : ℤ) • α + (4 * c₀) • 1 := by
            rw [smul_add, smul_sub, smul_smul, smul_smul, mul_one]
      _ = (4 : ℤ) • (α * α) - (4 : ℤ) • α + ((p : ℤ) + 1) • 1 := by rw [hc₀]
      _ = 1 - (4 : ℤ) • α + (4 : ℤ) • (α * α) + (p : ℤ) • 1 := by
            rw [add_smul, one_smul]; abel
      _ = 0 := hzero
  have hα_quad : α * α - (1 : ℤ) • α + c₀ • 1 = 0 := by
    apply smul_right_injective (Isogeny.Hom W.toAffine W.toAffine) (by decide : (4 : ℤ) ≠ 0)
    dsimp only; rw [smul_zero]; exact h4α
  have hnsq : ¬ IsSquare (Nat.card F) := hq ▸ not_isSquare_prime_pow_odd hp
  have hπ := frobenius_notMem_intCast_of_not_isSquare (W := W) hnsq
  obtain ⟨d, hd_pos, hd_eq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_of_endomorphism hπ hα_quad (by omega)
  have h4c_sub : (4 * c₀ - 1 ^ 2).toNat = p := by omega
  rw [h4c_sub] at hd_eq
  have hd1 : d = 1 := by
    have hd_dvd : d ∣ p := dvd_trans (dvd_pow_self d two_ne_zero) ⟨_, hd_eq.symm⟩
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h1 | hdp
    · exact h1
    · exfalso
      rw [hdp] at hd_eq
      have hpos := QuadraticEnd.endDiscr_pos hπ
      have hp2 : p ^ 2 ≤ p := by nlinarith
      nlinarith [hp.two_le]
  have hdiscr_p : QuadraticEnd.endDiscr W hπ = p := by
    rw [hd1, one_pow, one_mul] at hd_eq; exact hd_eq
  have hne_p : (curveFiber F 0 p).Nonempty := by
    refine ⟨Quotient.mk (isoSetoid F) ⟨W, hW_ell⟩, ?_, ?_⟩
    · rw [IsoClass.frobeniusTrace_mk]; exact hW_tr
    · rw [isoClassEndDiscr_mk _ hπ, hdiscr_p]
  -- Descend by `2` via the isogeny volcano to get `curveFiber F 0 (4 * p)` nonempty.
  have hcop2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun h2p ↦ by
    have := Nat.le_of_dvd (by decide) h2p; omega).symm
  have hdvd_4p : ((2 : ℤ) ^ 2 * (p : ℤ)) ∣ (4 * (Nat.card F : ℤ) - 0 ^ 2) := by
    refine ⟨((p ^ (2 * k) : ℕ) : ℤ), ?_⟩
    rw [hq, pow_succ]
    push_cast
    ring
  have hne_4p := nonempty_curveFiber_mul_sq_nat_of_nonempty hp hp.pos (c := 2)
    (by decide) hcop2p hdvd_4p hne_p
  exact ⟨hne_p, by simpa [show (2 : ℕ) ^ 2 * p = 4 * p by ring] using hne_4p⟩

end SupersingularNonempty

/-! ### 3. Fiber Partition Helpers and Burnside Mass Squeeze -/

section MassSqueeze

/-- If `N ≠ 0`, then `g ↦ N / g ^ 2` is injective on `{g ∈ N.divisors | g ^ 2 ∣ N}`. -/
private lemma div_sq_injOn_sqDivisors {N : ℕ} (hN : N ≠ 0) :
    Set.InjOn (fun g : ℕ ↦ N / g ^ 2)
      ((N.divisors.filter fun g ↦ g ^ 2 ∣ N : Finset ℕ) : Set ℕ) := by
  intro g₁ hg₁ g₂ hg₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hg₁ hg₂
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁.1.1 hN_pos
  have hpos : 0 < N / g₁ ^ 2 := Nat.div_pos (Nat.le_of_dvd hN_pos hg₁.2) (pow_pos hg₁_pos 2)
  have hdiv : N / g₁ ^ 2 = N / g₂ ^ 2 := heq
  have hsq : g₁ ^ 2 = g₂ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.mul_div_cancel' hg₁.2, hdiv, Nat.mul_div_cancel' hg₂.2]
  exact Nat.pow_left_injective two_ne_zero hsq

/-- Fibers indexed by `N / g ^ 2` for `g² ∣ N` (`N ≠ 0`) are pairwise disjoint. -/
private lemma pairwiseDisjoint_fiber_div_sq {F : Type*} [Field F] [Finite F]
    [Fintype (IsoClass F)] (t : ℤ) {N : ℕ} (hN : N ≠ 0) :
    Set.PairwiseDisjoint ((N.divisors.filter fun g ↦ g ^ 2 ∣ N : Finset ℕ) : Set ℕ)
      fun g ↦ (Finset.univ : Finset (IsoClass F)).filter
        (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = N / g ^ 2) := by
  intro g₁ hg₁ g₂ hg₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  exact hne (div_sq_injOn_sqDivisors hN hg₁ hg₂ (hc₁.2.symm.trans hc₂.2))

/-- The cardinality of a filtered `Finset` fiber equals `(curveFiber F t D).ncard`. -/
private lemma card_filter_fiber_eq_ncard {F : Type*} [Field F] [Finite F]
    [Fintype (IsoClass F)] (t : ℤ) (D : ℕ) :
    ((Finset.univ : Finset (IsoClass F)).filter
        (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = D)).card =
      (curveFiber F t D).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext c
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_curveFiber]

/-- Partition of ordinary trace-`t` classes by square divisors of `N = 4 |F| - t²`. -/
private lemma filter_frobeniusTrace_eq_biUnion_ordinary {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] [DecidableEq (IsoClass F)]
    {p : ℕ} (hp : p.Prime) [CharP F p] {t : ℤ}
    (ht_lt : t ^ 2 < 4 * (Fintype.card F : ℤ)) (ht_ord : ¬ (p : ℤ) ∣ t) :
    let N : ℕ := (4 * (Fintype.card F : ℤ) - t ^ 2).toNat
    (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t) =
      (N.divisors.filter fun g ↦ g ^ 2 ∣ N).biUnion fun g ↦
        (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = N / g ^ 2) := by
  intro N
  have hN_ne : N ≠ 0 := by dsimp [N]; omega
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Nat.mem_divisors]
  refine ⟨fun htr ↦ ?_, fun ⟨_, _, htr, _⟩ ↦ htr⟩
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.property
  have hE_tr : E.val.frobeniusTrace = t := by simpa [IsoClass.frobeniusTrace_mk] using htr
  have hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := E.val) hp (by rwa [hE_tr])
  obtain ⟨g, hg_pos, hg_eq⟩ := QuadraticEnd.exists_sq_mul_endDiscr_eq_four_card_sub_sq hπ
  have hg_eq' : g ^ 2 * QuadraticEnd.endDiscr E.val hπ = N := by
    rw [hE_tr, Nat.card_eq_fintype_card] at hg_eq; exact hg_eq
  have hg_sq : g ^ 2 ∣ N := ⟨QuadraticEnd.endDiscr E.val hπ, hg_eq'.symm⟩
  have hg_dvd : g ∣ N := dvd_trans (dvd_pow_self g two_ne_zero) hg_sq
  refine ⟨g, ⟨⟨hg_dvd, hN_ne⟩, hg_sq⟩, htr, ?_⟩
  rw [isoClassEndDiscr_mk E hπ, ← hg_eq', Nat.mul_div_cancel_left _ (pow_pos hg_pos 2)]

/-- Partition of odd-degree supersingular (`trace = 0`, `p ≥ 5`) classes by square divisors of
`4 * p`. -/
private lemma filter_frobeniusTrace_zero_eq_biUnion_ss {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] [DecidableEq (IsoClass F)]
    {p k : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p)
    (hq_fin : Fintype.card F = p ^ (2 * k + 1)) :
    (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0) =
      ((4 * p).divisors.filter fun g ↦ g ^ 2 ∣ 4 * p).biUnion fun g ↦
        (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = (4 * p) / g ^ 2) := by
  have _ : ExpChar F p := ExpChar.prime hp
  have hq : Nat.card F = p ^ (2 * k + 1) := Nat.card_eq_fintype_card.trans hq_fin
  have hN_ne : 4 * p ≠ 0 := by have := hp.pos; omega
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Nat.mem_divisors]
  refine ⟨fun htr ↦ ?_, fun ⟨_, _, htr, _⟩ ↦ htr⟩
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.property
  have hE_tr : E.val.frobeniusTrace = 0 := by simpa [IsoClass.frobeniusTrace_mk] using htr
  have hE_ss : E.val.IsSupersingular p :=
    (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.val).mpr
      (by rw [hE_tr]; exact dvd_zero _)
  have hnsq : ¬ IsSquare (Nat.card F) := hq ▸ not_isSquare_prime_pow_odd hp
  have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.val) hnsq
  obtain ⟨g, hg_pos, hg_eq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_four_prime_of_isSupersingular_odd
      hπ hp hp5 ⟨k, rfl⟩ hq hE_ss
  have hg_sq : g ^ 2 ∣ 4 * p := ⟨QuadraticEnd.endDiscr E.val hπ, hg_eq.symm⟩
  have hg_dvd : g ∣ 4 * p := dvd_trans (dvd_pow_self g two_ne_zero) hg_sq
  refine ⟨g, ⟨⟨hg_dvd, hN_ne⟩, hg_sq⟩, htr, ?_⟩
  rw [isoClassEndDiscr_mk E hπ, ← hg_eq, Nat.mul_div_cancel_left _ (pow_pos hg_pos 2)]

/-- For any ordinary trace `t` (`t² < 4 |F|`, `p ∤ t`), the trace-`t` Burnside mass is at least
`hurwitzClassNumber (4 |F| - t²)`, with equality iff every `D = (4 |F| - t²) / g²` fiber has
exact cardinality `#(primitiveReducedForms D)`. -/
private lemma hurwitzClassNumber_le_trace_mass.{u} {F : Type u} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    {t : ℤ} (ht_lt : t ^ 2 < 4 * (Fintype.card F : ℤ)) (ht_ord : ¬ (p : ℤ) ∣ t) :
    let N : ℕ := (4 * (Fintype.card F : ℤ) - t ^ 2).toNat
    hurwitzClassNumber N ≤
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t),
        (2 : ℚ) / (c.autCard : ℚ) ∧
    (hurwitzClassNumber N =
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t),
        (2 : ℚ) / (c.autCard : ℚ) →
      ∀ g ∈ N.divisors.filter (fun g ↦ g ^ 2 ∣ N),
        (curveFiber F t (N / g ^ 2)).ncard =
          #(TauCeti.primitiveReducedForms (N / g ^ 2))) := by
  classical
  intro N
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN_int : (N : ℤ) = 4 * (Nat.card F : ℤ) - t ^ 2 := by
    rw [Nat.card_eq_fintype_card]; dsimp [N]; omega
  let S : Finset ℕ := N.divisors.filter fun g ↦ g ^ 2 ∣ N
  have hmass_eq :
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t),
          (2 : ℚ) / (c.autCard : ℚ)) =
        ∑ g ∈ S, ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = N / g ^ 2),
          (2 : ℚ) / (c.autCard : ℚ) := by
    rw [filter_frobeniusTrace_eq_biUnion_ordinary hp ht_lt ht_ord,
      Finset.sum_biUnion (pairwiseDisjoint_fiber_div_sq t hN_ne)]
  have hterm : ∀ g ∈ S,
      primHurwitz (N / g ^ 2) ≤
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = N / g ^ 2),
          (2 : ℚ) / (c.autCard : ℚ) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg'.1).1 hN_pos
    have hD_pos : 0 < N / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hN_pos hg'.2) (pow_pos hg_pos 2)
    obtain ⟨m, -, hm_mass, hm_ne⟩ := exists_orbitCount_of_curveFiber (F := F) hp t hD_pos
    rw [hm_mass]
    by_cases hmod : (N / g ^ 2) % 4 = 0 ∨ (N / g ^ 2) % 4 = 3
    · have hdvd_g : ∃ c : ℕ, 0 < c ∧
          (c : ℤ) ^ 2 * ((N / g ^ 2 : ℕ) : ℤ) = 4 * (Nat.card F : ℤ) - t ^ 2 := by
        refine ⟨g, hg_pos, ?_⟩
        rw [← hN_int]; exact_mod_cast Nat.mul_div_cancel' hg'.2
      have hne := nonempty_curveFiber_ordinary hp ht_ord hD_pos hmod hdvd_g
      have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ne.mp hne
      have hph_pos := primHurwitz_pos hD_pos.ne' hmod
      nlinarith
    · have hmod12 : (N / g ^ 2) % 4 = 1 ∨ (N / g ^ 2) % 4 = 2 := by omega
      rw [primHurwitz_eq_zero_of_mod_four hmod12, mul_zero]
  have hH_eq : hurwitzClassNumber N = ∑ g ∈ S, primHurwitz (N / g ^ 2) :=
    hurwitzClassNumber_eq_sum_primHurwitz hN_ne
  refine ⟨by rw [hH_eq, hmass_eq]; exact Finset.sum_le_sum hterm, fun heq g hg ↦ ?_⟩
  rw [hH_eq, hmass_eq] at heq
  have hg_eq := (Finset.sum_eq_sum_iff_of_le hterm).mp heq g hg
  have hg' := Finset.mem_filter.mp hg
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg'.1).1 hN_pos
  have hD_pos : 0 < N / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hN_pos hg'.2) (pow_pos hg_pos 2)
  obtain ⟨m, hm_card, hm_mass, -⟩ := exists_orbitCount_of_curveFiber (F := F) hp t hD_pos
  by_cases hmod : (N / g ^ 2) % 4 = 0 ∨ (N / g ^ 2) % 4 = 3
  · rw [hm_mass] at hg_eq
    have hph_ne : primHurwitz (N / g ^ 2) ≠ 0 := (primHurwitz_pos hD_pos.ne' hmod).ne'
    have hm1Q : (m : ℚ) = 1 :=
      mul_right_cancel₀ hph_ne (hg_eq.symm.trans (one_mul _).symm)
    have hm1 : m = 1 := by exact_mod_cast hm1Q
    rw [hm_card, hm1, one_mul]
  · have hmod12 : (N / g ^ 2) % 4 = 1 ∨ (N / g ^ 2) % 4 = 2 := by omega
    have hprim_empty : TauCeti.primitiveReducedForms (N / g ^ 2) = ∅ :=
      Finset.subset_empty.mp ((TauCeti.primitiveReducedForms_subset_reducedForms _).trans
        (by rw [TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two hmod12]))
    rw [hprim_empty, Finset.card_empty, mul_zero] at hm_card
    rw [hm_card, hprim_empty, Finset.card_empty]

/-- For `p ≥ 5` and odd degree `|F| = p ^ (2k + 1)`, the supersingular Burnside mass is at least
`hurwitzClassNumber (4 * p)`, with equality iff every `D = (4 * p) / g²` fiber has exact
cardinality `#(primitiveReducedForms D)`. -/
private lemma hurwitzClassNumber_le_ss_mass.{u} {F : Type u} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {p k : ℕ} (hp : p.Prime) [CharP F p] (hp5 : 5 ≤ p)
    (hq_fin : Fintype.card F = p ^ (2 * k + 1)) :
    hurwitzClassNumber (4 * p) ≤
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0),
        (2 : ℚ) / (c.autCard : ℚ) ∧
    (hurwitzClassNumber (4 * p) =
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0),
        (2 : ℚ) / (c.autCard : ℚ) →
      ∀ g ∈ (4 * p).divisors.filter (fun g ↦ g ^ 2 ∣ 4 * p),
        (curveFiber F 0 ((4 * p) / g ^ 2)).ncard =
          #(TauCeti.primitiveReducedForms ((4 * p) / g ^ 2))) := by
  classical
  have _ : ExpChar F p := ExpChar.prime hp
  have hq : Nat.card F = p ^ (2 * k + 1) := Nat.card_eq_fintype_card.trans hq_fin
  have hN_pos : 0 < 4 * p := by have := hp.pos; omega
  have hN_ne : 4 * p ≠ 0 := hN_pos.ne'
  let S : Finset ℕ := (4 * p).divisors.filter fun g ↦ g ^ 2 ∣ 4 * p
  have hmass_eq :
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0),
          (2 : ℚ) / (c.autCard : ℚ)) =
        ∑ g ∈ S, ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = (4 * p) / g ^ 2),
          (2 : ℚ) / (c.autCard : ℚ) := by
    rw [filter_frobeniusTrace_zero_eq_biUnion_ss hp hp5 hq_fin,
      Finset.sum_biUnion (pairwiseDisjoint_fiber_div_sq 0 hN_ne)]
  have hg12 : ∀ g ∈ S, g = 1 ∨ g = 2 := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg'.1).1 hN_pos
    have hndvd_p : ¬ p ∣ g := fun hpg ↦ by
      have hpsq : p ^ 2 ∣ 4 * p := dvd_trans (pow_dvd_pow_of_dvd hpg 2) hg'.2
      obtain ⟨m, hm⟩ := hpsq
      have hp4 : p ∣ 4 := ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)⟩
      have := Nat.le_of_dvd (by decide) hp4; omega
    have hcop : Nat.Coprime (g ^ 2) p := (hp.coprime_iff_not_dvd.mpr hndvd_p).symm.pow_left 2
    have hg_dvd4 : g ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hg'.2
    have hg_le2 : g ≤ 2 := by have := Nat.le_of_dvd (by decide) hg_dvd4; nlinarith
    omega
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hterm : ∀ g ∈ S,
      primHurwitz ((4 * p) / g ^ 2) ≤
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = (4 * p) / g ^ 2),
          (2 : ℚ) / (c.autCard : ℚ) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg'.1).1 hN_pos
    have hD_pos : 0 < (4 * p) / g ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hN_pos hg'.2) (pow_pos hg_pos 2)
    obtain ⟨m, -, hm_mass, hm_ne⟩ := exists_orbitCount_of_curveFiber (F := F) hp 0 hD_pos
    rw [hm_mass]
    rcases hg12 g hg with rfl | rfl
    · have h4p_eq : (4 * p) / 1 ^ 2 = 4 * p := by simp
      have hne4p : (curveFiber F 0 (4 * p)).Nonempty := by
        rcases hp_mod with hp1 | hp3
        · exact nonempty_curveFiber_ss_of_mod_one hp hp5 hp1 hq
        · exact (nonempty_curveFiber_ss_of_mod_three hp hp5 hp3 hq).2
      rw [h4p_eq] at hm_ne ⊢
      have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ne.mp hne4p
      have hph_pos := primHurwitz_pos hN_ne (Or.inl (by omega))
      nlinarith
    · have hp_eq : (4 * p) / 2 ^ 2 = p := by omega
      rw [hp_eq] at hm_ne ⊢
      rcases hp_mod with hp1 | hp3
      · rw [primHurwitz_eq_zero_of_mod_four (Or.inl hp1), mul_zero]
      · have hne_p := (nonempty_curveFiber_ss_of_mod_three hp hp5 hp3 hq).1
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ne.mp hne_p
        have hph_pos := primHurwitz_pos hp.ne_zero (Or.inr hp3)
        nlinarith
  have hH_eq : hurwitzClassNumber (4 * p) = ∑ g ∈ S, primHurwitz ((4 * p) / g ^ 2) :=
    hurwitzClassNumber_eq_sum_primHurwitz hN_ne
  refine ⟨by rw [hH_eq, hmass_eq]; exact Finset.sum_le_sum hterm, fun heq g hg ↦ ?_⟩
  rw [hH_eq, hmass_eq] at heq
  have hg_eq := (Finset.sum_eq_sum_iff_of_le hterm).mp heq g hg
  have hg' := Finset.mem_filter.mp hg
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg'.1).1 hN_pos
  have hD_pos : 0 < (4 * p) / g ^ 2 :=
    Nat.div_pos (Nat.le_of_dvd hN_pos hg'.2) (pow_pos hg_pos 2)
  obtain ⟨m, hm_card, hm_mass, -⟩ := exists_orbitCount_of_curveFiber (F := F) hp 0 hD_pos
  by_cases hmod : ((4 * p) / g ^ 2) % 4 = 0 ∨ ((4 * p) / g ^ 2) % 4 = 3
  · rw [hm_mass] at hg_eq
    have hph_ne : primHurwitz ((4 * p) / g ^ 2) ≠ 0 := (primHurwitz_pos hD_pos.ne' hmod).ne'
    have hm1Q : (m : ℚ) = 1 :=
      mul_right_cancel₀ hph_ne (hg_eq.symm.trans (one_mul _).symm)
    have hm1 : m = 1 := by exact_mod_cast hm1Q
    rw [hm_card, hm1, one_mul]
  · have hmod12 : ((4 * p) / g ^ 2) % 4 = 1 ∨ ((4 * p) / g ^ 2) % 4 = 2 := by omega
    have hprim_empty : TauCeti.primitiveReducedForms ((4 * p) / g ^ 2) = ∅ :=
      Finset.subset_empty.mp ((TauCeti.primitiveReducedForms_subset_reducedForms _).trans
        (by rw [TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two hmod12]))
    rw [hprim_empty, Finset.card_empty, mul_zero] at hm_card
    rw [hm_card, hprim_empty, Finset.card_empty]

/-- **Master Burnside mass squeeze**: for every finite field `F` of characteristic `p`,
1. every ordinary fiber `(t, (4 |F| - t²) / g²)` (`t² < 4 |F|`, `p ∤ t`, `g² ∣ 4 |F| - t²`)
   has cardinality `#(primitiveReducedForms ((4 |F| - t²) / g²))`;
2. if `5 ≤ p` and `¬ IsSquare |F|`, every supersingular fiber `(0, (4p) / g²)` (`g² ∣ 4p`)
   has cardinality `#(primitiveReducedForms ((4p) / g²))`. -/
private lemma card_curveFiber_squeeze.{u} {F : Type u} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) [CharP F p] :
    (∀ (t : ℤ), t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
      ∀ g ∈ ((4 * (Fintype.card F : ℤ) - t ^ 2).toNat).divisors.filter
          (fun g ↦ g ^ 2 ∣ (4 * (Fintype.card F : ℤ) - t ^ 2).toNat),
        (curveFiber F t ((4 * (Fintype.card F : ℤ) - t ^ 2).toNat / g ^ 2)).ncard =
          #(TauCeti.primitiveReducedForms
            ((4 * (Fintype.card F : ℤ) - t ^ 2).toNat / g ^ 2))) ∧
    (5 ≤ p → ¬ IsSquare (Fintype.card F) →
      ∀ g ∈ (4 * p).divisors.filter (fun g ↦ g ^ 2 ∣ 4 * p),
        (curveFiber F 0 ((4 * p) / g ^ 2)).ncard =
          #(TauCeti.primitiveReducedForms ((4 * p) / g ^ 2))) := by
  classical
  have _ : Finite (IsoClass F) := finite_isoClass F
  let _ : Fintype (IsoClass F) := Fintype.ofFinite (IsoClass F)
  obtain ⟨a, -, hq_fin⟩ := FiniteField.card F p
  let r : ℕ := a
  have hr_pos : 0 < r := a.pos
  have hq : Fintype.card F = p ^ r := hq_fin
  have _ : ExpChar F p := ExpChar.prime hp
  let ordTraces : Finset ℤ :=
    (Finset.Icc (-4 * ((p ^ r : ℕ) : ℤ)) (4 * (p ^ r : ℕ))).filter
      (fun t ↦ t ^ 2 < 4 * ((p ^ r : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ t)
  have hord_part :
      (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p) =
        ordTraces.biUnion fun t ↦
          (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ordTraces,
      Finset.mem_Icc]
    constructor
    · intro hord
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.property
      have hndvd : ¬ (p : ℤ) ∣ E.val.frobeniusTrace := by
        intro hdvd
        exact hord ((IsoClass.isSupersingular_mk p E).mpr
          ((WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.val).mpr hdvd))
      have hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := E.val) hp hndvd
      have hlt : E.val.frobeniusTrace ^ 2 < 4 * ((p ^ r : ℕ) : ℤ) := by
        have hlt0 := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card hπ
        rwa [Nat.card_eq_fintype_card, hq] at hlt0
      have hpr_ge1 : (1 : ℤ) ≤ ((p ^ r : ℕ) : ℤ) := by
        exact_mod_cast Nat.one_le_pow r p hp.pos
      refine ⟨E.val.frobeniusTrace, ⟨⟨?_, ?_⟩, hlt, hndvd⟩, IsoClass.frobeniusTrace_mk E⟩
      · nlinarith
      · nlinarith
    · rintro ⟨t, ⟨-, -, hndvd⟩, htr⟩
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.property
      intro hss
      have hdvd := (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.val).mp
        ((IsoClass.isSupersingular_mk p E).mp hss)
      rw [IsoClass.frobeniusTrace_mk] at htr
      rw [htr] at hdvd
      exact hndvd hdvd
  have hord_disj : Set.PairwiseDisjoint (ordTraces : Set ℤ) fun t ↦
      (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.symm.trans hc₂)
  have hord_mass_eq :
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
          (2 : ℚ) / (c.autCard : ℚ)) =
        ∑ t ∈ ordTraces,
          ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t),
            (2 : ℚ) / (c.autCard : ℚ) := by
    rw [hord_part, Finset.sum_biUnion hord_disj]
  have hord_term_le : ∀ t ∈ ordTraces,
      hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t ^ 2).toNat ≤
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t),
          (2 : ℚ) / (c.autCard : ℚ) := by
    intro t ht
    simp only [ordTraces, Finset.mem_filter] at ht
    have ht_lt' : t ^ 2 < 4 * (Fintype.card F : ℤ) := by rw [hq]; exact ht.2.1
    have h := (hurwitzClassNumber_le_trace_mass (F := F) hp ht_lt' ht.2.2).1
    simpa [hq] using h
  have hord_le : ordHurwitzSum p r ≤
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ) := by
    rw [ordHurwitzSum_def, hord_mass_eq]
    exact Finset.sum_le_sum hord_term_le
  have hord_eq : ordHurwitzSum p r =
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ) := by
    by_cases hp5 : 5 ≤ p
    · rcases Nat.even_or_odd r with hr_even | hr_odd
      · exact (HassePolynomial.sum_two_div_autCard_ordinary_eq_of_even
          hp hp5 hr_even hr_pos hq).symm
      · obtain ⟨k, hk⟩ := hr_odd
        have hq_odd : Fintype.card F = p ^ (2 * k + 1) := by rwa [hk] at hq
        have hss_eq_zero :
            (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p) =
              (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨E, rfl⟩ := Quotient.exists_rep c
          let _ := E.property
          rw [IsoClass.isSupersingular_mk, IsoClass.frobeniusTrace_mk]
          refine ⟨fun hss ↦
            SupersingularMass.frobeniusTrace_eq_zero_of_isSupersingular_odd
              hp hp5 (Nat.card_eq_fintype_card.trans hq_odd) E.val hss,
            fun htr ↦ (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.val).mpr
              (by rw [htr]; exact dvd_zero _)⟩
        have hss_le : hurwitzClassNumber (4 * p) ≤
            ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
              (2 : ℚ) / (c.autCard : ℚ) := by
          rw [hss_eq_zero]
          exact (hurwitzClassNumber_le_ss_mass (F := F) hp hp5 hq_odd).1
        have htotal :
            (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
                (fun c ↦ ¬ c.IsSupersingular p), (2 : ℚ) / (c.autCard : ℚ)) +
            (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
                (fun c ↦ c.IsSupersingular p), (2 : ℚ) / (c.autCard : ℚ)) =
              2 * ((p ^ r : ℕ) : ℚ) := by
          rw [add_comm, Finset.sum_filter_add_sum_filter_not,
            BurnsideMass.sum_two_div_autCard_eq, hq]
        have hhurw := two_mul_pow_sub_ordHurwitzSum_eq_of_odd hp ⟨k, hk⟩
        have hnot3 : ¬ p ≤ 3 := by omega
        simp only [hnot3, ↓reduceIte] at hhurw
        linarith
    · have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le; rcases hp.eq_two_or_odd with rfl | hodd <;> omega
      exact (SupersingularMass.sum_two_div_autCard_ordinary_eq_of_two_or_three
        hp hp23 hr_pos hq).symm
  refine ⟨fun t ht_lt ht_ord g hg ↦ ?_, fun hp5 hnsq g hg ↦ ?_⟩
  · have hpr_ge1 : (1 : ℤ) ≤ ((p ^ r : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_pow r p hp.pos
    have ht_lt' : t ^ 2 < 4 * ((p ^ r : ℕ) : ℤ) := by rwa [← hq]
    have ht_mem : t ∈ ordTraces := by
      simp only [ordTraces, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ht_lt', ht_ord⟩
    have hsum_eq :
        (∑ t' ∈ ordTraces, hurwitzClassNumber (4 * ((p ^ r : ℕ) : ℤ) - t' ^ 2).toNat) =
          ∑ t' ∈ ordTraces,
            ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t'),
              (2 : ℚ) / (c.autCard : ℚ) := by
      rw [← hord_mass_eq, ← ordHurwitzSum_def]
      exact hord_eq
    have ht_eq := (Finset.sum_eq_sum_iff_of_le hord_term_le).mp hsum_eq t ht_mem
    have hstep := (hurwitzClassNumber_le_trace_mass (F := F) hp ht_lt ht_ord).2
    exact hstep (by simpa [hq] using ht_eq) g hg
  · have hr_odd : Odd r := by
      rcases Nat.even_or_odd r with ⟨k, hk⟩ | hodd
      · exfalso
        exact hnsq ⟨p ^ k, by rw [hq, hk, ← pow_add]⟩
      · exact hodd
    obtain ⟨k, hk⟩ := hr_odd
    have hq_odd : Fintype.card F = p ^ (2 * k + 1) := by rwa [hk] at hq
    have hss_eq_zero :
        (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p) =
          (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.property
      rw [IsoClass.isSupersingular_mk, IsoClass.frobeniusTrace_mk]
      refine ⟨fun hss ↦
        SupersingularMass.frobeniusTrace_eq_zero_of_isSupersingular_odd
          hp hp5 (Nat.card_eq_fintype_card.trans hq_odd) E.val hss,
        fun htr ↦ (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.val).mpr
          (by rw [htr]; exact dvd_zero _)⟩
    have htotal :
        (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
            (fun c ↦ ¬ c.IsSupersingular p), (2 : ℚ) / (c.autCard : ℚ)) +
        (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter
            (fun c ↦ c.IsSupersingular p), (2 : ℚ) / (c.autCard : ℚ)) =
          2 * ((p ^ r : ℕ) : ℚ) := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not,
        BurnsideMass.sum_two_div_autCard_eq, hq]
    have hhurw := two_mul_pow_sub_ordHurwitzSum_eq_of_odd hp ⟨k, hk⟩
    have hnot3 : ¬ p ≤ 3 := by omega
    simp only [hnot3, ↓reduceIte] at hhurw
    have hss_eq : hurwitzClassNumber (4 * p) =
        ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0),
          (2 : ℚ) / (c.autCard : ℚ) := by
      rw [← hss_eq_zero]; linarith
    exact (hurwitzClassNumber_le_ss_mass (F := F) hp hp5 hq_odd).2 hss_eq g hg

end MassSqueeze

/-! ### 4. Schoof's Counting Theorems on `BurnsideMass.IsoClass` -/

section SchoofTheorems

/-- Predicate on `BurnsideMass.IsoClass F` asserting full rational `n`-torsion
`E(F)[n] ≃+ ZMod n × ZMod n`. -/
public def hasFullNTorsion {F : Type*} [Field F] (n : ℕ) : IsoClass F → Prop := by
  classical
  exact Quotient.lift (s := isoSetoid F)
    (fun E : EllipticCurveF F ↦
      Nonempty (AddSubgroup.torsionBy E.val.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)))
    fun E₁ E₂ ⟨C, hC⟩ ↦ propext <| by
      rcases E₁ with ⟨W₁, hW₁⟩; rcases E₂ with ⟨W₂, hW₂⟩
      dsimp only at hC ⊢; subst hC
      let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W₁ C
      let etors :
          AddSubgroup.torsionBy (C • W₁).toAffine.Point (n : ℤ) ≃+
            AddSubgroup.torsionBy W₁.toAffine.Point (n : ℤ) :=
        { toFun := fun P ↦ ⟨e P.val, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]⟩
          invFun := fun Q ↦ ⟨e.symm Q.val, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.property, map_zero]⟩
          left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.val)
          right_inv := fun Q ↦ Subtype.ext (e.apply_symm_apply Q.val)
          map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add e P₁.val P₂.val) }
      exact ⟨fun ⟨φ⟩ ↦ ⟨etors.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨etors.symm.trans ψ⟩⟩

@[simp]
public theorem hasFullNTorsion_mk_iff {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (E : EllipticCurveF F) :
    hasFullNTorsion n (Quotient.mk (isoSetoid F) E) ↔
      Nonempty (AddSubgroup.torsionBy E.val.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) := by
  dsimp only [hasFullNTorsion]
  have hdec : Classical.decEq F = ‹DecidableEq F› := Subsingleton.elim _ _
  cases hdec; rfl

/-- **Schoof's isomorphism-class counting theorem** (Schoof 1987, Theorem 4.6) on
`BurnsideMass.IsoClass F`. -/
public theorem schoof_isoClassCount.{u} {F : Type u} [Field F] [Fintype F]
    (hp : (ringChar F).Prime) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ))
    (hcase : ¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ (t = 0 ∧ ¬ IsSquare (Fintype.card F))) :
    {c : IsoClass F | c.frobeniusTrace = t}.ncard =
      if t = 0 then (TauCeti.reducedForms (4 * ringChar F)).card
      else (TauCeti.reducedForms (4 * (Fintype.card F : ℤ) - t ^ 2).toNat).card := by
  classical
  let p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have _ : ExpChar F p := ExpChar.prime hp
  have _ : Finite (IsoClass F) := finite_isoClass F
  let _ : Fintype (IsoClass F) := Fintype.ofFinite (IsoClass F)
  have hsqueeze := card_curveFiber_squeeze (F := F) (p := p) hp
  rcases hcase with hord | ⟨rfl, hnsq⟩
  · have ht0 : t ≠ 0 := fun h ↦ hord (h ▸ dvd_zero _)
    rw [ite_eq_right ht0]
    let N : ℕ := (4 * (Fintype.card F : ℤ) - t ^ 2).toNat
    have hN_ne : N ≠ 0 := by dsimp [N]; omega
    have hncard : {c : IsoClass F | c.frobeniusTrace = t}.ncard =
        ((Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = t)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
    rw [hncard, filter_frobeniusTrace_eq_biUnion_ordinary hp ht hord,
      Finset.card_biUnion (pairwiseDisjoint_fiber_div_sq t hN_ne),
      TauCeti.BinaryQuadraticForm.card_reducedForms hN_ne]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [card_filter_fiber_eq_ncard]
    exact hsqueeze.1 t ht hord g hg
  · rw [ite_eq_left rfl]
    obtain ⟨a, -, hq_fin⟩ := FiniteField.card F p
    have hr_odd : Odd (a : ℕ) := by
      rcases Nat.even_or_odd (a : ℕ) with ⟨k, hk⟩ | hodd
      · exfalso; exact hnsq ⟨p ^ k, by rw [hq_fin, hk, ← pow_add]⟩
      · exact hodd
    obtain ⟨k, hk⟩ := hr_odd
    have hq_odd : Fintype.card F = p ^ (2 * k + 1) := by rwa [hk] at hq_fin
    have hncard : {c : IsoClass F | c.frobeniusTrace = 0}.ncard =
        ((Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
    rw [hncard]
    by_cases hp5 : 5 ≤ p
    · have hN_ne : 4 * p ≠ 0 := by have := hp.pos; omega
      rw [filter_frobeniusTrace_zero_eq_biUnion_ss hp hp5 hq_odd,
        Finset.card_biUnion (pairwiseDisjoint_fiber_div_sq 0 hN_ne),
        TauCeti.BinaryQuadraticForm.card_reducedForms hN_ne]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [card_filter_fiber_eq_ncard]
      exact hsqueeze.2 hp5 hnsq g hg
    · have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le; rcases hp.eq_two_or_odd with h2 | hodd
        · exact Or.inl h2
        · exact Or.inr (by omega)
      rcases hp23 with hp2 | hp3
      · have hchar2 : CharP F 2 := hp2 ▸ ‹CharP F p›
        have hq2 : Fintype.card F = 2 ^ (2 * k + 1) := hp2 ▸ hq_odd
        rw [SupersingularMass.card_frobeniusTrace_zero_of_char_two_odd hq2,
          show ringChar F = 2 from hp2]
        decide +kernel
      · have hchar3 : CharP F 3 := hp3 ▸ ‹CharP F p›
        have hq3 : Fintype.card F = 3 ^ (2 * k + 1) := hp3 ▸ hq_odd
        rw [SupersingularMass.card_frobeniusTrace_zero_of_char_three_odd hq3,
          show ringChar F = 3 from hp3]
        decide +kernel

/-- **Schoof's full-`n`-torsion counting theorem** (Schoof 1987, Theorem 4.9) on
`BurnsideMass.IsoClass F`. -/
public theorem schoof_torsionIsoClassCount.{u} {F : Type u} [Field F] [Fintype F]
    (hp : (ringChar F).Prime) {n : ℕ} (hn1 : 1 ≤ n)
    {t : ℤ} (ht_le : t ^ 2 ≤ 4 * (Fintype.card F : ℤ))
    (hord : ¬ ((ringChar F : ℕ) : ℤ) ∣ t)
    (hnq : (n : ℤ) ∣ (Fintype.card F : ℤ) - 1)
    (hnt : (n : ℤ) ^ 2 ∣ t - ((Fintype.card F : ℤ) + 1)) :
    {c : IsoClass F | c.frobeniusTrace = t ∧ hasFullNTorsion n c}.ncard =
      (TauCeti.reducedForms ((4 * (Fintype.card F : ℤ) - t ^ 2) / (n : ℤ) ^ 2).toNat).card := by
  classical
  let p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have _ : Finite (IsoClass F) := finite_isoClass F
  let _ : Fintype (IsoClass F) := Fintype.ofFinite (IsoClass F)
  have ht_lt : t ^ 2 < 4 * (Fintype.card F : ℤ) := by
    by_contra hge
    have heq : t ^ 2 = 4 * (Fintype.card F : ℤ) := by omega
    obtain ⟨a, -, ha⟩ := FiniteField.card F p
    have hpq : (p : ℤ) ∣ (Fintype.card F : ℤ) := by
      rw [ha, Nat.cast_pow]; exact dvd_pow_self _ a.ne_zero
    have hpt2 : (p : ℤ) ∣ t ^ 2 := by rw [heq]; exact dvd_mul_of_dvd_right hpq 4
    exact hord ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpt2)
  let N : ℕ := (4 * (Fintype.card F : ℤ) - t ^ 2).toNat
  let M : ℕ := ((4 * (Fintype.card F : ℤ) - t ^ 2) / (n : ℤ) ^ 2).toNat
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_int : (N : ℤ) = 4 * (Fintype.card F : ℤ) - t ^ 2 := by dsimp [N]; omega
  have hn2_dvdZ : (n : ℤ) ^ 2 ∣ 4 * (Fintype.card F : ℤ) - t ^ 2 := by
    obtain ⟨k₁, hk₁⟩ := hnq
    obtain ⟨k₂, hk₂⟩ := hnt
    refine ⟨-(k₁ ^ 2 + 2 * ((Fintype.card F : ℤ) + 1) * k₂ +
        (n : ℤ) ^ 2 * k₂ ^ 2), ?_⟩
    have ht_eq : t = ((Fintype.card F : ℤ) + 1) + (n : ℤ) ^ 2 * k₂ := by linarith
    have hq_eq : (Fintype.card F : ℤ) - 1 = (n : ℤ) * k₁ := hk₁
    rw [ht_eq]
    linear_combination -((Fintype.card F : ℤ) - 1 + (n : ℤ) * k₁) * hq_eq
  have hn2_dvd : n ^ 2 ∣ N := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, hN_int]
    exact hn2_dvdZ
  have hM_eq : M = N / n ^ 2 := by
    dsimp only [M]
    rw [← hN_int]
    have h1 : (N : ℤ) / (n : ℤ) ^ 2 = ((N / n ^ 2 : ℕ) : ℤ) := by
      rw [← Nat.cast_pow, Int.natCast_ediv]
    rw [h1, Int.toNat_natCast]
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact Nat.div_pos (Nat.le_of_dvd hN_pos hn2_dvd) (pow_pos (by omega) 2)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hn2M : n ^ 2 * M = N := by rw [hM_eq]; exact Nat.mul_div_cancel' hn2_dvd
  -- Partition by square divisors of `M = N / n²`.
  let S : Finset ℕ := M.divisors.filter fun d ↦ d ^ 2 ∣ M
  have hpart :
      (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion n c) =
        S.biUnion fun d ↦ (Finset.univ : Finset (IsoClass F)).filter
          (fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = M / d ^ 2) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
      Nat.mem_divisors]
    obtain ⟨E, rfl⟩ := Quotient.exists_rep c
    let _ := E.property
    rw [IsoClass.frobeniusTrace_mk, hasFullNTorsion_mk_iff]
    constructor
    · rintro ⟨hE_tr, htors⟩
      have hE_ord : ¬ (p : ℤ) ∣ E.val.frobeniusTrace := by rwa [hE_tr]
      have hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := E.val) hp hE_ord
      have hnq' : (n : ℤ) ∣ (Nat.card F : ℤ) - 1 := by rwa [Nat.card_eq_fintype_card]
      have hnt' : (n : ℤ) ^ 2 ∣ E.val.frobeniusTrace - ((Nat.card F : ℤ) + 1) := by
        rwa [Nat.card_eq_fintype_card, hE_tr]
      obtain ⟨d, hd_pos, hd_eq⟩ :=
        (hasFullNTorsion_iff_exists_sq_mul_endDiscr E.val hp hn1 hE_ord hnq' hnt').mp htors
      have hd_eq' : d ^ 2 * QuadraticEnd.endDiscr E.val hπ = M := by
        rw [Nat.card_eq_fintype_card, hE_tr] at hd_eq; exact hd_eq
      have hd_sq : d ^ 2 ∣ M := ⟨QuadraticEnd.endDiscr E.val hπ, hd_eq'.symm⟩
      have hd_dvd : d ∣ M := dvd_trans (dvd_pow_self d two_ne_zero) hd_sq
      refine ⟨d, ⟨⟨hd_dvd, hM_ne⟩, hd_sq⟩, hE_tr, ?_⟩
      rw [isoClassEndDiscr_mk E hπ, ← hd_eq', Nat.mul_div_cancel_left _ (pow_pos hd_pos 2)]
    · rintro ⟨d, ⟨⟨hd_dvd, -⟩, hd_sq⟩, hE_tr, hdiscr⟩
      refine ⟨hE_tr, ?_⟩
      have hE_ord : ¬ (p : ℤ) ∣ E.val.frobeniusTrace := by rwa [hE_tr]
      have hπ := frobenius_notMem_intCast_of_not_dvd_trace (W := E.val) hp hE_ord
      have hnq' : (n : ℤ) ∣ (Nat.card F : ℤ) - 1 := by rwa [Nat.card_eq_fintype_card]
      have hnt' : (n : ℤ) ^ 2 ∣ E.val.frobeniusTrace - ((Nat.card F : ℤ) + 1) := by
        rwa [Nat.card_eq_fintype_card, hE_tr]
      refine (hasFullNTorsion_iff_exists_sq_mul_endDiscr E.val hp hn1 hE_ord hnq' hnt').mpr ?_
      refine ⟨d, Nat.pos_of_dvd_of_pos hd_dvd hM_pos, ?_⟩
      rw [isoClassEndDiscr_mk E hπ] at hdiscr
      rw [hdiscr, Nat.mul_div_cancel' hd_sq]
      rw [Nat.card_eq_fintype_card, hE_tr]
  have hncard : {c : IsoClass F | c.frobeniusTrace = t ∧ hasFullNTorsion n c}.ncard =
      ((Finset.univ : Finset (IsoClass F)).filter
        (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion n c)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
  have hsqueeze := (card_curveFiber_squeeze (F := F) (p := p) hp).1 t ht_lt hord
  rw [hncard, hpart, Finset.card_biUnion (pairwiseDisjoint_fiber_div_sq t hM_ne),
    TauCeti.BinaryQuadraticForm.card_reducedForms hM_ne]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' := Finset.mem_filter.mp hd
  have hnd_sq : (n * d) ^ 2 ∣ N := by
    rw [mul_pow, ← hn2M]
    exact Nat.mul_dvd_mul_left (n ^ 2) hd'.2
  have hnd_mem : n * d ∈ N.divisors.filter fun g ↦ g ^ 2 ∣ N := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_trans (dvd_pow_self _ two_ne_zero) hnd_sq, hN_pos.ne'⟩, hnd_sq⟩
  have hdiv_eq : N / (n * d) ^ 2 = M / d ^ 2 := by
    rw [← hn2M, mul_pow, Nat.mul_div_mul_left _ _ (pow_pos (by omega) 2)]
  rw [card_filter_fiber_eq_ncard, ← hdiv_eq]
  exact hsqueeze (n * d) hnd_mem

end SchoofTheorems

end TauCeti.SchoofCount
