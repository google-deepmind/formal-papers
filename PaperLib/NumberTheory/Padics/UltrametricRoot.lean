module

public import Mathlib.NumberTheory.Padics.PadicIntegers

import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Ultrametric Root Characterization and Second-Order Hensel Iteration on $\mathbb{Z}_p$

Extended-natural $p$-adic valuations (`PadicInt.enatVal`), Davis's ultrametric root criterion and
greedy binary expansion (`PadicInt.HasDyadicMinPrimeStep`), Clarke's second-order difference
quotient and analytic Hensel/Newton iteration (`PadicInt.secondOrderQuotient`), and sharpness
witnesses.

## Main declarations

- `PadicInt.enatVal`, `PadicInt.enatVal_mul`, `PadicInt.enatVal_pow`,
  `PadicInt.le_enatVal_iff_pow_dvd`, `PadicInt.norm_eq_zpow_neg_enatVal`,
  `PadicInt.enatVal_add_ge_min`, `PadicInt.enatVal_add_eq_min_of_ne`,
  `PadicInt.enatVal_add_gt_of_eq`, `PadicInt.ext_enatVal_intCast_sub`.
- `PadicInt.HasDyadicMinPrimeStep`, `PadicInt.existsUnique_enatVal_sub_iff`,
  `PadicInt.exists_enatVal_sub_iff`, `PadicInt.greedyBinaryPartialSum`, `PadicInt.greedyBinaryExp`,
  `PadicInt.greedyBinaryExp_strictMono`, `PadicInt.enatVal_greedyBinaryPartialSum_sub`,
  `PadicInt.tendsto_greedyBinaryPartialSum`, `PadicInt.hasSum_two_pow_greedyBinaryExp`.
- `PadicInt.secondOrderQuotient`, `PadicInt.sub_sub_mul_eq_sq_mul_secondOrderQuotient`,
  `PadicInt.norm_eq_mul_norm_deriv_of_secondOrderQuotient_le`,
  `PadicInt.norm_eq_mul_norm_deriv_of_secondOrderQuotient_le_div`,
  `PadicInt.norm_deriv_sub_le_of_secondOrderQuotient_le`, `PadicInt.newtonStep`,
  `PadicInt.newtonStepInt`, `PadicInt.newtonIter`,
  `PadicInt.existsUnique_root_of_secondOrderQuotient_le`,
  `PadicInt.existsUnique_root_in_ball_of_secondOrderQuotient_le`,
  `PadicInt.existsUnique_root_of_norm_lt_min`, `PadicInt.existsUnique_root_two_of_norm_lt_min`.
-/

public section
open Filter Topology
namespace PadicInt

section EnatVal
variable {p : ℕ} [hp : Fact p.Prime]

/-- Extended-natural $p$-adic valuation $v_p : \mathbb{Z}_p \to \mathbb{N}_\infty$. -/
noncomputable def enatVal (z : ℤ_[p]) : ℕ∞ :=
  @ite ℕ∞ (z = 0) (Classical.propDecidable _) ⊤ (z.valuation : ℕ∞)

theorem enatVal_def (z : ℤ_[p]) :
    enatVal z = @ite ℕ∞ (z = 0) (Classical.propDecidable _) ⊤ (z.valuation : ℕ∞) := by rw [enatVal]

/-- `PadicInt.enatVal` maps $0$ to $\infty$. -/
@[simp, grind =] theorem enatVal_zero : enatVal (0 : ℤ_[p]) = ⊤ := by classical simp [enatVal_def]

/-- `PadicInt.enatVal` maps $1$ to $0$. -/
@[simp, grind =] theorem enatVal_one : enatVal (1 : ℤ_[p]) = 0 := by classical simp [enatVal_def]

/-- `PadicInt.enatVal` equals $\infty$ if and only if its input vanishes. -/
@[simp] theorem enatVal_eq_top_iff (z : ℤ_[p]) : enatVal z = ⊤ ↔ z = 0 := by
  classical rw [enatVal_def]; split_ifs with hz <;> simp [hz]

theorem enatVal_ne_top_iff (z : ℤ_[p]) : enatVal z ≠ ⊤ ↔ z ≠ 0 := by rw [ne_eq, enatVal_eq_top_iff]

/-- On nonzero $p$-adic integers, `PadicInt.enatVal` coincides with `PadicInt.valuation`. -/
theorem enatVal_of_ne_zero {z : ℤ_[p]} (hz : z ≠ 0) : enatVal z = (z.valuation : ℕ∞) := by
  classical simp [enatVal_def, hz]

theorem enatVal_toNat_of_ne_zero {z : ℤ_[p]} (hz : z ≠ 0) : (enatVal z).toNat = z.valuation := by
  rw [enatVal_of_ne_zero hz, ENat.toNat_natCast]

/-- `PadicInt.enatVal` is invariant under negation. -/
@[simp, grind =] theorem enatVal_neg (z : ℤ_[p]) : enatVal (-z) = enatVal z := by
  by_cases hz : z = 0; · simp [hz]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [enatVal_of_ne_zero hnz, enatVal_of_ne_zero hz]
  have hnorm : ‖-z‖ = ‖z‖ := norm_neg z
  rw [norm_eq_zpow_neg_valuation hnz, norm_eq_zpow_neg_valuation hz] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have heq := (zpow_right_inj₀ (zero_lt_one.trans hp1) hp1.ne').mp hnorm
  exact congrArg Nat.cast (by omega)

/-- The uniformizer $p \in \mathbb{Z}_p$ has extended-natural valuation $1$. -/
@[simp, grind =] theorem enatVal_p : enatVal (p : ℤ_[p]) = 1 := by
  rw [enatVal_of_ne_zero (NeZero.ne (p : ℤ_[p])), valuation_p, Nat.cast_one]

/-- `PadicInt.enatVal` turns multiplication into addition in $\mathbb{N}_\infty$. -/
theorem enatVal_mul (a b : ℤ_[p]) : enatVal (a * b) = enatVal a + enatVal b := by
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  rw [enatVal_of_ne_zero (mul_ne_zero ha hb), enatVal_of_ne_zero ha, enatVal_of_ne_zero hb,
    valuation_mul ha hb, Nat.cast_add]

/-- `PadicInt.enatVal` satisfies $v_p(a^n) = n \cdot v_p(a)$. -/
theorem enatVal_pow (a : ℤ_[p]) (n : ℕ) : enatVal (a ^ n) = (n : ℕ∞) * enatVal a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, enatVal_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- `PadicInt.enatVal` of a nonzero integer equals `padicValInt`. -/
theorem enatVal_intCast_eq_padicValInt {n : ℤ} (hn : n ≠ 0) :
    enatVal (n : ℤ_[p]) = (padicValInt p n : ℕ∞) := by
  rw [enatVal_of_ne_zero (by exact_mod_cast hn : (n : ℤ_[p]) ≠ 0)]
  have hval : ((n : ℤ_[p]).valuation : ℤ) = (padicValInt p n : ℤ) := by
    rw [← PadicInt.valuation_coe, PadicInt.coe_intCast, Padic.valuation_intCast]
  exact congrArg Nat.cast (by exact_mod_cast hval)

/-- Formula for `PadicInt.enatVal` on rational integers. -/
theorem enatVal_intCast (n : ℤ) :
    enatVal (n : ℤ_[p]) = if n = 0 then ⊤ else (padicValInt p n : ℕ∞) := by
  split_ifs with hn; · simp [hn]
  exact enatVal_intCast_eq_padicValInt hn

theorem enatVal_natCast_eq_padicValNat {n : ℕ} (hn : n ≠ 0) :
    enatVal (n : ℤ_[p]) = (padicValNat p n : ℕ∞) := by
  have h := enatVal_intCast_eq_padicValInt (p := p) (by exact_mod_cast hn : (n : ℤ) ≠ 0)
  rwa [Int.cast_natCast, padicValInt.of_nat, ← Nat.padicValNat_def] at h

/-- Formula for `PadicInt.enatVal` on natural numbers. -/
theorem enatVal_natCast (n : ℕ) :
    enatVal (n : ℤ_[p]) = if n = 0 then ⊤ else (padicValNat p n : ℕ∞) := by
  split_ifs with hn; · simp [hn]
  exact enatVal_natCast_eq_padicValNat hn

/-- `PadicInt.enatVal` of a $p$-adically integral rational lift matches `padicValRat`. -/
theorem enatVal_lift_ratCast {q : ℚ} (hq : ‖(q : ℚ_[p])‖ ≤ 1) :
    enatVal (Padic.lift (q : ℚ_[p]) hq) = if q = 0 then ⊤ else ((padicValRat p q).toNat : ℕ∞) := by
  split_ifs with hq0
  · subst hq0; rw [enatVal_eq_top_iff]; exact Subtype.ext (by simp [Padic.lift])
  · have hne : Padic.lift (q : ℚ_[p]) hq ≠ 0 := fun h0 ↦ hq0 <| by
      exact_mod_cast (show (q : ℚ_[p]) = 0 by simpa [Padic.lift] using congrArg Subtype.val h0)
    rw [enatVal_of_ne_zero hne]
    exact congrArg Nat.cast (by rw [PadicInt.valuation, coe_lift, Padic.valuation_ratCast])

/-- Divisibility characterization of `PadicInt.enatVal`: $n \le v_p(z) \iff p^n \mid z$. -/
theorem le_enatVal_iff_pow_dvd (z : ℤ_[p]) (n : ℕ) :
    (n : ℕ∞) ≤ enatVal z ↔ (p : ℤ_[p]) ^ n ∣ z := by
  by_cases hz : z = 0; · simp [hz]
  rw [enatVal_of_ne_zero hz, Nat.cast_le, ← mem_span_pow_iff_le_valuation z hz,
    Ideal.mem_span_singleton]

/-- Norm characterization of `PadicInt.enatVal`: $n \le v_p(z) \iff |z|_p \le p^{-n}$. -/
theorem le_enatVal_iff_norm_le (z : ℤ_[p]) (n : ℕ) :
    (n : ℕ∞) ≤ enatVal z ↔ ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [le_enatVal_iff_pow_dvd, ← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow]

/-- For nonzero $z \in \mathbb{Z}_p$, $|z|_p = p^{-v_p(z)}$. -/
theorem norm_eq_zpow_neg_enatVal {z : ℤ_[p]} (hz : z ≠ 0) :
    ‖z‖ = (p : ℝ) ^ (-((enatVal z).toNat : ℤ)) := by
  rw [enatVal_toNat_of_ne_zero hz, norm_eq_zpow_neg_valuation hz]

/-- Ultrametric inequality for `PadicInt.enatVal`: $\min(v_p(a), v_p(b)) \le v_p(a + b)$. -/
theorem enatVal_add_ge_min (a b : ℤ_[p]) : min (enatVal a) (enatVal b) ≤ enatVal (a + b) := by
  by_cases hab : a + b = 0; · simp [hab]
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  rw [enatVal_of_ne_zero ha, enatVal_of_ne_zero hb, enatVal_of_ne_zero hab]
  have hle := le_valuation_add hab
  rcases le_total a.valuation b.valuation with h | h
  · rw [min_eq_left h] at hle; rw [min_eq_left (ENat.natCast_le_natCast.mpr h)]
    exact ENat.natCast_le_natCast.mpr hle
  · rw [min_eq_right h] at hle; rw [min_eq_right (ENat.natCast_le_natCast.mpr h)]
    exact ENat.natCast_le_natCast.mpr hle

theorem enatVal_sub_ge_min (a b : ℤ_[p]) : min (enatVal a) (enatVal b) ≤ enatVal (a - b) := by
  rw [sub_eq_add_neg, ← enatVal_neg b]; exact enatVal_add_ge_min a (-b)

/-- Strict ultrametric equality: if $v_p(a) \neq v_p(b)$, then
$v_p(a + b) = \min(v_p(a), v_p(b))$. -/
theorem enatVal_add_eq_min_of_ne {a b : ℤ_[p]} (h : enatVal a ≠ enatVal b) :
    enatVal (a + b) = min (enatVal a) (enatVal b) := by
  apply le_antisymm _ (enatVal_add_ge_min a b)
  have aux : ∀ x y : ℤ_[p], enatVal x < enatVal y → enatVal (x + y) ≤ enatVal x := fun x y hlt ↦ by
    by_contra hnot; push Not at hnot
    have h1 : enatVal x < min (enatVal (x + y)) (enatVal (-y)) :=
      (enatVal_neg y).symm ▸ lt_min hnot hlt
    have h2 : min (enatVal (x + y)) (enatVal (-y)) ≤ enatVal x := by
      simpa [add_neg_cancel_right] using enatVal_add_ge_min (x + y) (-y)
    exact (h1.trans_le h2).false
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [min_eq_left hlt.le]; exact aux a b hlt
  · rw [min_eq_right hgt.le, add_comm]; exact aux b a hgt

/-- In $\mathbb{Z}_2$, two elements with the same finite $2$-adic valuation $d$ have sum of
strictly larger $2$-adic valuation. -/
theorem enatVal_add_gt_of_eq {a b : ℤ_[2]} {d : ℕ} (ha : enatVal a = d) (hb : enatVal b = d) :
    (d : ℕ∞) < enatVal (a + b) := by
  have ha0 : a ≠ 0 := (enatVal_ne_top_iff a).mp (by simp [ha])
  have hb0 : b ≠ 0 := (enatVal_ne_top_iff b).mp (by simp [hb])
  have hva : a.valuation = d := by rw [enatVal_of_ne_zero ha0] at ha; exact_mod_cast ha
  have hvb : b.valuation = d := by rw [enatVal_of_ne_zero hb0] at hb; exact_mod_cast hb
  have hunit : ∀ u : ℤ_[2]ˣ, (2 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := fun u ↦ by
    have hlt : (u : ℤ_[2]).appr 1 < 2 := by simpa using appr_lt (u : ℤ_[2]) 1
    have hdvd : (2 : ℤ_[2]) ∣ (u : ℤ_[2]) - ((u : ℤ_[2]).appr 1 : ℤ_[2]) := by
      simpa [Ideal.mem_span_singleton] using appr_spec 1 (u : ℤ_[2])
    have hne0 : (u : ℤ_[2]).appr 1 ≠ 0 := fun h0 ↦
      not_isUnit_iff_dvd.mpr (by simpa [h0] using hdvd) u.isUnit
    simpa [show (u : ℤ_[2]).appr 1 = 1 by omega] using hdvd
  have hsum : (2 : ℤ_[2]) ∣ (unitCoeff ha0 : ℤ_[2]) + (unitCoeff hb0 : ℤ_[2]) := by
    simpa only [show ((unitCoeff ha0 : ℤ_[2]) - 1 + ((unitCoeff hb0 : ℤ_[2]) - 1)) + 2 =
      (unitCoeff ha0 : ℤ_[2]) + (unitCoeff hb0 : ℤ_[2]) by ring] using
      dvd_add (dvd_add (hunit (unitCoeff ha0)) (hunit (unitCoeff hb0))) dvd_rfl
  have hdvd : (2 : ℤ_[2]) ^ (d + 1) ∣ a + b := by
    rw [unitCoeff_spec ha0, unitCoeff_spec hb0, hva, hvb, ← add_mul, pow_succ']
    exact mul_dvd_mul_right hsum ((2 : ℤ_[2]) ^ d)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d)
    ((le_enatVal_iff_pow_dvd (a + b) (d + 1)).mpr hdvd)

/-- Two $p$-adic integers are equal if their extended-natural valuations of $n - E$ agree for all
$n \in \mathbb{Z}$. -/
theorem ext_enatVal_intCast_sub {E₁ E₂ : ℤ_[p]}
    (h : ∀ n : ℤ, enatVal ((n : ℤ_[p]) - E₁) = enatVal ((n : ℤ_[p]) - E₂)) : E₁ = E₂ := by
  suffices htop : enatVal (E₁ - E₂) = ⊤ from sub_eq_zero.mp ((enatVal_eq_top_iff _).mp htop)
  by_contra hne
  let m := (enatVal (E₁ - E₂)).toNat
  have hle1 : ((m + 1 : ℕ) : ℕ∞) ≤ enatVal ((E₁.appr (m + 1) : ℤ_[p]) - E₁) := by
    rw [← neg_sub, enatVal_neg, le_enatVal_iff_pow_dvd]
    simpa [Ideal.mem_span_singleton] using appr_spec (m + 1) E₁
  have hle2 : ((m + 1 : ℕ) : ℕ∞) ≤ enatVal ((E₁.appr (m + 1) : ℤ_[p]) - E₂) := by
    simpa only [Int.cast_natCast] using hle1.trans_eq (h (E₁.appr (m + 1) : ℤ))
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ enatVal (E₁ - E₂) := by
    rw [show E₁ - E₂ = ((E₁.appr (m + 1) : ℤ_[p]) - E₂) - ((E₁.appr (m + 1) : ℤ_[p]) - E₁) by ring]
    exact (le_min hle2 hle1).trans (enatVal_sub_ge_min _ _)
  rw [(ENat.natCast_toNat hne).symm] at hle
  exact Nat.not_succ_le_self m (by exact_mod_cast hle)
end EnatVal

section DavisUltrametricRoot
/-- Davis's dyadic $\min'$ step law on $f : \mathbb{Z} \to \mathbb{N}_\infty$: shifting by $2^d$
takes the minimum with $d$ when $f(n) \neq d$, and strictly exceeds $d$ when $f(n) = d$. -/
def HasDyadicMinPrimeStep (f : ℤ → ℕ∞) : Prop :=
  ∀ (n : ℤ) (d : ℕ),
    (f n ≠ d → f (n + (2 : ℤ) ^ d) = min (f n) d) ∧ (f n = d → (d : ℕ∞) < f (n + (2 : ℤ) ^ d))

theorem hasDyadicMinPrimeStep_def (f : ℤ → ℕ∞) :
    HasDyadicMinPrimeStep f ↔ ∀ (n : ℤ) (d : ℕ),
      (f n ≠ d → f (n + (2 : ℤ) ^ d) = min (f n) d) ∧
        (f n = d → (d : ℕ∞) < f (n + (2 : ℤ) ^ d)) := Iff.rfl

/-- Unfolding characterization of `PadicInt.HasDyadicMinPrimeStep`. -/
@[simp, grind =] theorem hasDyadicMinPrimeStep_iff (f : ℤ → ℕ∞) :
    HasDyadicMinPrimeStep f ↔ ∀ (n : ℤ) (d : ℕ),
      (f n ≠ d → f (n + (2 : ℤ) ^ d) = min (f n) d) ∧
        (f n = d → (d : ℕ∞) < f (n + (2 : ℤ) ^ d)) := Iff.rfl

private noncomputable def dyadicApprox (f : ℤ → ℕ∞) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if f (dyadicApprox f m : ℤ) = (m : ℕ∞) then dyadicApprox f m + 2 ^ m else
      dyadicApprox f m

private lemma dyadicApprox_props {f : ℤ → ℕ∞} (hf : HasDyadicMinPrimeStep f) :
    (∀ m : ℕ, (m : ℕ∞) ≤ f (dyadicApprox f m : ℤ)) ∧
    (∀ m j : ℕ, m ≤ j →
      ((2 : ℕ) : ℤ_[2]) ^ m ∣ (dyadicApprox f j : ℤ_[2]) - (dyadicApprox f m : ℤ_[2])) ∧
    (∀ (m : ℕ) (n : ℤ), (m : ℕ∞) ≤ f n ↔ (((2 : ℕ) ^ m : ℤ) ∣ n - (dyadicApprox f m : ℤ))) := by
  have hsucc : ∀ {m : ℕ} {x : ℕ∞}, (m : ℕ∞) < x → ((m + 1 : ℕ) : ℕ∞) ≤ x := fun {m x} h ↦ by
    cases x with
    | top => exact le_top
    | coe k => exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp h))
  have hmul_lt : ∀ (a : ℤ) (d : ℕ) (j : ℤ), f a < d → f (a + j * (2 : ℤ) ^ d) = f a :=
    fun a d j ha ↦ by
      induction j using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [show a + ((j : ℤ) + 1) * (2 : ℤ) ^ d = (a + (j : ℤ) * (2 : ℤ) ^ d) + (2 : ℤ) ^ d by
          ring, (hf _ d).1 (ih.trans_lt ha).ne, min_eq_left (ih.trans_lt ha).le, ih]
      | pred j ih =>
        set b := (a + (-(j : ℤ)) * (2 : ℤ) ^ d) - (2 : ℤ) ^ d
        have hba : b + (2 : ℤ) ^ d = a + (-(j : ℤ)) * (2 : ℤ) ^ d := sub_add_cancel _ _
        have hb_lt : f (b + (2 : ℤ) ^ d) < d := hba.symm ▸ ih.trans_lt ha
        have hmin := (hf b d).1 (fun heq ↦ (hb_lt.trans ((hf b d).2 heq)).false)
        have hfb : f b = f (b + (2 : ℤ) ^ d) := by
          rcases le_total (f b) (d : ℕ∞) with hle | hge
          · rw [min_eq_left hle] at hmin; exact hmin.symm
          · rw [min_eq_right hge] at hmin; exact absurd hmin hb_lt.ne
        rw [show a + (-(j : ℤ) - 1) * (2 : ℤ) ^ d = b by dsimp [b]; ring, hfb, hba, ih]
  have hper : ∀ (n : ℤ) (d : ℕ) (k : ℤ), (d : ℕ∞) ≤ f n ↔ (d : ℕ∞) ≤ f (n + k * (2 : ℤ) ^ d) :=
    fun n d k ↦ by
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩ <;> (by_contra hlt; push Not at hlt)
      · have hb := hmul_lt (n + k * (2 : ℤ) ^ d) d (-k) hlt
        rw [show n + k * (2 : ℤ) ^ d + -k * (2 : ℤ) ^ d = n by ring] at hb
        exact (hb.trans_lt hlt).not_ge hle
      · exact ((hmul_lt n d k hlt).trans_lt hlt).not_ge hle
  have hspec : ∀ m : ℕ, (m : ℕ∞) ≤ f (dyadicApprox f m : ℤ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      dsimp only [dyadicApprox]; split_ifs with heq
      · rw [show ((dyadicApprox f m + 2 ^ m : ℕ) : ℤ) = (dyadicApprox f m : ℤ) + (2 : ℤ) ^ m by
          push_cast; ring]
        exact hsucc ((hf (dyadicApprox f m : ℤ) m).2 heq)
      · exact hsucc (lt_of_le_of_ne ih (Ne.symm heq))
  have hdvd : ∀ m j : ℕ, m ≤ j →
      ((2 : ℕ) : ℤ_[2]) ^ m ∣ (dyadicApprox f j : ℤ_[2]) - (dyadicApprox f m : ℤ_[2]) :=
    fun m j h ↦ by
      have hstep : ∀ i : ℕ, ((2 : ℕ) : ℤ_[2]) ^ i ∣
          (dyadicApprox f (i + 1) : ℤ_[2]) - (dyadicApprox f i : ℤ_[2]) := fun i ↦ by
        dsimp only [dyadicApprox]; split_ifs
        · push_cast; rw [add_sub_cancel_left]
        · rw [sub_self]; exact dvd_zero _
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (dyadicApprox f (m + (k + 1)) : ℤ_[2]) - (dyadicApprox f m : ℤ_[2]) =
          ((dyadicApprox f (m + k + 1) : ℤ_[2]) - (dyadicApprox f (m + k) : ℤ_[2])) +
            ((dyadicApprox f (m + k) : ℤ_[2]) - (dyadicApprox f m : ℤ_[2])) by
              rw [← add_assoc]; ring]
        exact dvd_add ((pow_dvd_pow ((2 : ℕ) : ℤ_[2]) (Nat.le_add_right m k)).trans
          (hstep (m + k))) ih
  refine ⟨hspec, hdvd, fun m n ↦ ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · induction m generalizing n with
    | zero => intro _; simp
    | succ m ih =>
      intro hle
      obtain ⟨k, hk⟩ := ih n ((by exact_mod_cast Nat.le_succ m : (m : ℕ∞) ≤ m + 1).trans hle)
      have hn : n = (dyadicApprox f m : ℤ) + k * (2 : ℤ) ^ m := by
        have : n - (dyadicApprox f m : ℤ) = (2 : ℤ) ^ m * k := by simpa using hk
        linarith
      rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hn' : n = (dyadicApprox f m : ℤ) + q * (2 : ℤ) ^ (m + 1) := by
          rw [hn, hq, pow_succ]; ring
        have hle_r : ((m + 1 : ℕ) : ℕ∞) ≤ f (dyadicApprox f m : ℤ) := by
          rwa [hper _ (m + 1) q, ← hn']
        have hne : f (dyadicApprox f m : ℤ) ≠ (m : ℕ∞) := fun heq ↦
          Nat.not_succ_le_self m (by exact_mod_cast heq ▸ hle_r)
        dsimp only [dyadicApprox]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact ⟨q, by rw [hn']; push_cast; ring⟩
      · have hn' : n = ((dyadicApprox f m : ℤ) + (2 : ℤ) ^ m) + q * (2 : ℤ) ^ (m + 1) := by
          rw [hn, hq, pow_succ]; ring
        have hle_r : ((m + 1 : ℕ) : ℕ∞) ≤ f ((dyadicApprox f m : ℤ) + (2 : ℤ) ^ m) := by
          rwa [hper _ (m + 1) q, ← hn']
        have heq : f (dyadicApprox f m : ℤ) = (m : ℕ∞) := by
          by_contra hne
          rw [(hf (dyadicApprox f m : ℤ) m).1 hne, min_eq_right (hspec m)] at hle_r
          exact Nat.not_succ_le_self m (by exact_mod_cast hle_r)
        dsimp only [dyadicApprox]; rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
        exact ⟨q, by push_cast; rw [hn']; ring⟩
  · have hn : n = (dyadicApprox f m : ℤ) + k * (2 : ℤ) ^ m := by
      have : n - (dyadicApprox f m : ℤ) = (2 : ℤ) ^ m * k := by simpa using hk
      linarith
    rw [hn, ← hper _ m k]; exact hspec m

/-- **Davis's ultrametric root characterization**: $f : \mathbb{Z} \to \mathbb{N}_\infty$ equals
$n \mapsto v_2(n - E)$ for a unique $E \in \mathbb{Z}_2$ iff `PadicInt.HasDyadicMinPrimeStep f`. -/
theorem existsUnique_enatVal_sub_iff (f : ℤ → ℕ∞) :
    (∃! E : ℤ_[2], ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E)) ↔ HasDyadicMinPrimeStep f := by
  constructor
  · rintro ⟨E, hE, -⟩ n d
    have hpow : enatVal ((2 : ℤ_[2]) ^ d) = (d : ℕ∞) := by
      rw [enatVal_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, enatVal_p, mul_one]
    have hshift : (((n + (2 : ℤ) ^ d : ℤ) : ℤ_[2]) - E) =
        ((n : ℤ_[2]) - E) + (2 : ℤ_[2]) ^ d := by push_cast; ring
    exact ⟨fun hne ↦ by rw [hE (n + (2 : ℤ) ^ d), hshift,
        enatVal_add_eq_min_of_ne (by rwa [hpow, ← hE n]), hpow, hE n],
      fun heq ↦ by rw [hE (n + (2 : ℤ) ^ d), hshift]
                   exact enatVal_add_gt_of_eq ((hE n).symm.trans heq) hpow⟩
  · intro hf; rcases dyadicApprox_props hf with ⟨-, hdvd, hiff⟩
    have hcauchy : CauchySeq (fun m ↦ (dyadicApprox f m : ℤ_[2])) := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun m ↦ ?_
      rw [one_mul, dist_eq_norm, ← norm_neg, neg_sub]
      have hnorm : ‖(dyadicApprox f (m + 1) : ℤ_[2]) - (dyadicApprox f m : ℤ_[2])‖ ≤
          ((2 : ℕ) : ℝ) ^ (-(m : ℤ)) := by
        rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
        exact hdvd m (m + 1) (Nat.le_succ m)
      simpa [one_div, inv_pow, zpow_neg] using hnorm
    obtain ⟨E, hE_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hE_close : ∀ m : ℕ, (m : ℕ∞) ≤ enatVal ((dyadicApprox f m : ℤ_[2]) - E) := fun m ↦ by
      rw [le_enatVal_iff_norm_le]
      refine le_of_tendsto (tendsto_const_nhds.sub hE_lim).norm ?_
      filter_upwards [eventually_ge_atTop m] with j hmj
      rw [← norm_neg, neg_sub, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact hdvd m j hmj
    have hE_eq : ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E) := fun n ↦
      ENat.eq_of_forall_natCast_le_iff fun m ↦ by
        rw [hiff m n, ← pow_p_dvd_int_iff (p := 2), ← le_enatVal_iff_pow_dvd,
          show ((n - (dyadicApprox f m : ℤ) : ℤ) : ℤ_[2]) =
            (n : ℤ_[2]) - (dyadicApprox f m : ℤ_[2]) by push_cast; ring]
        exact ⟨fun h1 ↦ by
            rw [show (n : ℤ_[2]) - E = ((n : ℤ_[2]) - (dyadicApprox f m : ℤ_[2])) +
              ((dyadicApprox f m : ℤ_[2]) - E) by ring]
            exact (le_min h1 (hE_close m)).trans (enatVal_add_ge_min _ _),
          fun h1 ↦ by
            rw [show (n : ℤ_[2]) - (dyadicApprox f m : ℤ_[2]) =
              ((n : ℤ_[2]) - E) - ((dyadicApprox f m : ℤ_[2]) - E) by ring]
            exact (le_min h1 (hE_close m)).trans (enatVal_sub_ge_min _ _)⟩
    exact ⟨E, hE_eq, fun E' hE' ↦ ext_enatVal_intCast_sub fun n ↦ (hE' n).symm.trans (hE_eq n)⟩

/-- Existence version of Davis's ultrametric root characterization. -/
theorem exists_enatVal_sub_iff (f : ℤ → ℕ∞) :
    (∃ E : ℤ_[2], ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E)) ↔ HasDyadicMinPrimeStep f := by
  rw [← existsUnique_enatVal_sub_iff]
  exact ⟨fun ⟨E, hE⟩ ↦ ⟨E, hE, fun E' hE' ↦ ext_enatVal_intCast_sub fun n ↦
    (hE' n).symm.trans (hE n)⟩, fun ⟨E, hE, _⟩ ↦ ⟨E, hE⟩⟩

/-- Greedy binary partial sums $s_0 = 0$, $s_{k+1} = s_k + 2^{f(s_k)}$. -/
noncomputable def greedyBinaryPartialSum (f : ℤ → ℕ∞) : ℕ → ℕ
  | 0 => 0
  | k + 1 => greedyBinaryPartialSum f k + 2 ^ (f (greedyBinaryPartialSum f k : ℤ)).toNat

/-- Greedy binary exponent sequence $t_k = f(s_k) \in \mathbb{N}$. -/
noncomputable def greedyBinaryExp (f : ℤ → ℕ∞) (k : ℕ) : ℕ :=
  (f (greedyBinaryPartialSum f k : ℤ)).toNat

theorem greedyBinaryExp_def (f : ℤ → ℕ∞) (k : ℕ) :
    greedyBinaryExp f k = (f (greedyBinaryPartialSum f k : ℤ)).toNat := by rw [greedyBinaryExp]

@[simp, grind =] theorem greedyBinaryPartialSum_zero (f : ℤ → ℕ∞) :
    greedyBinaryPartialSum f 0 = 0 := by rw [greedyBinaryPartialSum]

@[simp, grind =] theorem greedyBinaryPartialSum_succ (f : ℤ → ℕ∞) (k : ℕ) :
    greedyBinaryPartialSum f (k + 1) = greedyBinaryPartialSum f k + 2 ^ greedyBinaryExp f k := by
  rw [greedyBinaryPartialSum, greedyBinaryExp]

theorem greedyBinaryPartialSum_eq_sum (f : ℤ → ℕ∞) (k : ℕ) :
    greedyBinaryPartialSum f k = ∑ i ∈ Finset.range k, 2 ^ greedyBinaryExp f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [greedyBinaryPartialSum_succ, ih, Finset.sum_range_succ]

/-- When `HasDyadicMinPrimeStep f` holds and $f$ is finite, `greedyBinaryExp f` is strictly
increasing. -/
theorem greedyBinaryExp_strictMono {f : ℤ → ℕ∞} (hf : HasDyadicMinPrimeStep f)
    (hfin : ∀ n : ℤ, f n ≠ ⊤) : StrictMono (greedyBinaryExp f) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hgt := (hf (greedyBinaryPartialSum f k : ℤ) (greedyBinaryExp f k)).2
    (ENat.natCast_toNat (hfin _)).symm
  have hcast : ((greedyBinaryPartialSum f (k + 1) : ℕ) : ℤ) =
      (greedyBinaryPartialSum f k : ℤ) + (2 : ℤ) ^ greedyBinaryExp f k := by
    rw [greedyBinaryPartialSum_succ]; push_cast; ring
  rw [← hcast, ← ENat.natCast_toNat (hfin (greedyBinaryPartialSum f (k + 1) : ℤ))] at hgt
  exact_mod_cast hgt

/-- Exact valuation of the residual between the $k$-th greedy partial sum and the root $E$. -/
theorem enatVal_greedyBinaryPartialSum_sub {f : ℤ → ℕ∞} {E : ℤ_[2]}
    (hE : ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E)) (hfin : ∀ n : ℤ, f n ≠ ⊤) (k : ℕ) :
    enatVal ((greedyBinaryPartialSum f k : ℤ_[2]) - E) = (greedyBinaryExp f k : ℕ∞) := by
  have heq := hE (greedyBinaryPartialSum f k : ℤ)
  rw [Int.cast_natCast] at heq; rw [← heq, greedyBinaryExp_def, ENat.natCast_toNat (hfin _)]

/-- The greedy binary partial sums converge $2$-adically to the unique root $E \in \mathbb{Z}_2$. -/
theorem tendsto_greedyBinaryPartialSum {f : ℤ → ℕ∞} {E : ℤ_[2]}
    (hE : ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E)) (hfin : ∀ n : ℤ, f n ≠ ⊤) :
    Tendsto (fun k ↦ (greedyBinaryPartialSum f k : ℤ_[2])) atTop (nhds E) := by
  have hmono := greedyBinaryExp_strictMono ((exists_enatVal_sub_iff f).mp ⟨E, hE⟩) hfin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hle : (k : ℕ∞) ≤ enatVal ((greedyBinaryPartialSum f k : ℤ_[2]) - E) := by
    rw [enatVal_greedyBinaryPartialSum_sub hE hfin k]; exact_mod_cast hmono.id_le k
  simpa [one_div, inv_pow, zpow_neg] using (le_enatVal_iff_norm_le _ k).mp hle

/-- The greedy binary series $\sum_{k=0}^\infty 2^{t_k}$ converges in $\mathbb{Z}_2$ to $E$. -/
theorem hasSum_two_pow_greedyBinaryExp {f : ℤ → ℕ∞} {E : ℤ_[2]}
    (hE : ∀ n : ℤ, f n = enatVal ((n : ℤ_[2]) - E)) (hfin : ∀ n : ℤ, f n ≠ ⊤) :
    HasSum (fun k ↦ (2 : ℤ_[2]) ^ greedyBinaryExp f k) E := by
  have hmono := greedyBinaryExp_strictMono ((exists_enatVal_sub_iff f).mp ⟨E, hE⟩) hfin
  have hsumm : Summable (fun k ↦ (2 : ℤ_[2]) ^ greedyBinaryExp f k) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) fun k ↦ ?_
    rw [norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, norm_p]
    simpa [one_div] using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (hmono.id_le k)
  have htend_sum := hsumm.hasSum.tendsto_sum_nat
  have htend_eq : (fun k ↦ ∑ i ∈ Finset.range k, (2 : ℤ_[2]) ^ greedyBinaryExp f i) =
      fun k ↦ (greedyBinaryPartialSum f k : ℤ_[2]) := by
    ext k; rw [greedyBinaryPartialSum_eq_sum]; push_cast; rfl
  rw [htend_eq] at htend_sum
  rw [← tendsto_nhds_unique htend_sum (tendsto_greedyBinaryPartialSum hE hfin)]
  exact hsumm.hasSum
end DavisUltrametricRoot

section ClarkeHensel
variable {p : ℕ} [hp : Fact p.Prime]

/-- Clarke's second-order difference quotient $(f(x + h) - f(x) - h f'(x)) / h^2$. -/
noncomputable def secondOrderQuotient (f f' : ℤ_[p] → ℚ_[p]) (x h : ℤ_[p]) : ℚ_[p] :=
  @ite ℚ_[p] (h = 0) (Classical.propDecidable _) 0
    ((f (x + h) - f x - (h : ℚ_[p]) * f' x) / ((h : ℚ_[p]) ^ 2))

theorem secondOrderQuotient_def (f f' : ℤ_[p] → ℚ_[p]) (x h : ℤ_[p]) :
    secondOrderQuotient f f' x h = @ite ℚ_[p] (h = 0) (Classical.propDecidable _) 0
      ((f (x + h) - f x - (h : ℚ_[p]) * f' x) / ((h : ℚ_[p]) ^ 2)) := by rw [secondOrderQuotient]

@[simp, grind =] theorem secondOrderQuotient_zero (f f' : ℤ_[p] → ℚ_[p]) (x : ℤ_[p]) :
    secondOrderQuotient f f' x 0 = 0 := by classical simp [secondOrderQuotient_def]

theorem secondOrderQuotient_of_ne_zero {f f' : ℤ_[p] → ℚ_[p]} {x h : ℤ_[p]} (hh : h ≠ 0) :
    secondOrderQuotient f f' x h =
      (f (x + h) - f x - (h : ℚ_[p]) * f' x) / ((h : ℚ_[p]) ^ 2) := by
  classical simp [secondOrderQuotient_def, hh]

/-- Second-order Taylor expansion identity for `PadicInt.secondOrderQuotient`. -/
theorem sub_sub_mul_eq_sq_mul_secondOrderQuotient (f f' : ℤ_[p] → ℚ_[p]) (x h : ℤ_[p]) :
    f (x + h) - f x - (h : ℚ_[p]) * f' x = (h : ℚ_[p]) ^ 2 * secondOrderQuotient f f' x h := by
  by_cases hh : h = 0; · simp [hh]
  rw [secondOrderQuotient_of_ne_zero hh]
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 (coe_ne_zero.mpr hh))).symm

/-- **Linear valuation neighborhood** around a root $x_0$: $|f(x)|_p = |x - x_0|_p |f'(x_0)|_p$
when $|x - x_0|_p \le r$ and $C |x - x_0|_p < |f'(x_0)|_p$. -/
theorem norm_eq_mul_norm_deriv_of_secondOrderQuotient_le {f f' : ℤ_[p] → ℚ_[p]} {x₀ : ℤ_[p]}
    {r C : ℝ} (h0 : f x₀ = 0)
    (hbnd : ∀ h : ℤ_[p], ‖h‖ ≤ r → ‖secondOrderQuotient f f' x₀ h‖ ≤ C)
    {x : ℤ_[p]} (hx : ‖x - x₀‖ ≤ r) (hlt : C * ‖x - x₀‖ < ‖f' x₀‖) :
    ‖f x‖ = ‖x - x₀‖ * ‖f' x₀‖ := by
  by_cases heq : x = x₀; · simp [heq, h0]
  set h := x - x₀
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hfx : f x = (h : ℚ_[p]) * f' x₀ + (h : ℚ_[p]) ^ 2 * secondOrderQuotient f f' x₀ h := by
    have htay := sub_sub_mul_eq_sq_mul_secondOrderQuotient f f' x₀ h
    rw [show x₀ + h = x by simp [h], h0, sub_zero] at htay; linear_combination htay
  have hrem_lt : ‖(h : ℚ_[p]) ^ 2 * secondOrderQuotient f f' x₀ h‖ < ‖(h : ℚ_[p]) * f' x₀‖ := by
    rw [norm_mul, norm_pow, norm_coe, norm_mul, norm_coe]
    exact ((mul_le_mul_of_nonneg_left (hbnd h hx) (sq_nonneg _)).trans_eq (by ring :
      ‖h‖ ^ 2 * C = ‖h‖ * (C * ‖h‖))).trans_lt (mul_lt_mul_of_pos_left hlt hh_pos)
  rw [hfx, Padic.add_eq_max_of_ne hrem_lt.ne', max_eq_left hrem_lt.le, norm_mul, norm_coe]

/-- Division form of the linear valuation neighborhood when $C > 0$. -/
theorem norm_eq_mul_norm_deriv_of_secondOrderQuotient_le_div {f f' : ℤ_[p] → ℚ_[p]} {x₀ : ℤ_[p]}
    {r C : ℝ} (hC : 0 < C) (h0 : f x₀ = 0)
    (hbnd : ∀ h : ℤ_[p], ‖h‖ ≤ r → ‖secondOrderQuotient f f' x₀ h‖ ≤ C)
    {x : ℤ_[p]} (hx : ‖x - x₀‖ ≤ r) (hlt : ‖x - x₀‖ < ‖f' x₀‖ / C) :
    ‖f x‖ = ‖x - x₀‖ * ‖f' x₀‖ :=
  norm_eq_mul_norm_deriv_of_secondOrderQuotient_le h0 hbnd hx
    (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hlt)

/-- **Ultrametric derivative Lipschitz bound**: $|f'(x + h) - f'(x)|_p \le C |h|_p$. -/
theorem norm_deriv_sub_le_of_secondOrderQuotient_le {f f' : ℤ_[p] → ℚ_[p]} {x h : ℤ_[p]} {C : ℝ}
    (h1 : ‖secondOrderQuotient f f' x h‖ ≤ C)
    (h2 : ‖secondOrderQuotient f f' (x + h) (-h)‖ ≤ C) : ‖f' (x + h) - f' x‖ ≤ C * ‖h‖ := by
  by_cases hh : h = 0; · simp [hh]
  have ht1 := sub_sub_mul_eq_sq_mul_secondOrderQuotient f f' x h
  have ht2 := sub_sub_mul_eq_sq_mul_secondOrderQuotient f f' (x + h) (-h)
  rw [add_neg_cancel_right, coe_neg] at ht2
  have hdiff : f' (x + h) - f' x =
      (h : ℚ_[p]) * (secondOrderQuotient f f' x h + secondOrderQuotient f f' (x + h) (-h)) :=
    mul_left_cancel₀ (coe_ne_zero.mpr hh) (by linear_combination ht1 + ht2)
  rw [hdiff, norm_mul, norm_coe, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Padic.nonarchimedean _ _).trans (max_le h1 h2)) (norm_nonneg h)

/-- One Newton step $x \mapsto x - f(x) / f'(x)$ in $\mathbb{Q}_p$. -/
noncomputable def newtonStep (f f' : ℤ_[p] → ℚ_[p]) (x : ℤ_[p]) : ℚ_[p] :=
  (x : ℚ_[p]) - f x / f' x

theorem newtonStep_def (f f' : ℤ_[p] → ℚ_[p]) (x : ℤ_[p]) :
    newtonStep f f' x = (x : ℚ_[p]) - f x / f' x := by rw [newtonStep]

theorem newtonStep_of_eq_zero {f f' : ℤ_[p] → ℚ_[p]} {x : ℤ_[p]} (hx : f x = 0) :
    newtonStep f f' x = x := by simp [newtonStep_def, hx]

/-- Integral lift of `PadicInt.newtonStep` to $\mathbb{Z}_p$. -/
noncomputable def newtonStepInt (f f' : ℤ_[p] → ℚ_[p]) (x : ℤ_[p]) : ℤ_[p] :=
  @dite ℤ_[p] (‖newtonStep f f' x‖ ≤ 1) (Classical.propDecidable _)
    (fun h ↦ Padic.lift (newtonStep f f' x) h) (fun _ ↦ x)

theorem newtonStepInt_def (f f' : ℤ_[p] → ℚ_[p]) (x : ℤ_[p]) :
    newtonStepInt f f' x = @dite ℤ_[p] (‖newtonStep f f' x‖ ≤ 1) (Classical.propDecidable _)
      (fun h ↦ Padic.lift (newtonStep f f' x) h) (fun _ ↦ x) := by rw [newtonStepInt]

theorem coe_newtonStepInt_of_norm_le_one {f f' : ℤ_[p] → ℚ_[p]} {x : ℤ_[p]}
    (h : ‖newtonStep f f' x‖ ≤ 1) : (newtonStepInt f f' x : ℚ_[p]) = newtonStep f f' x := by
  classical simp [newtonStepInt_def, h]

/-- Iterated Newton sequence in $\mathbb{Z}_p$ starting from $x_0$. -/
noncomputable def newtonIter (f f' : ℤ_[p] → ℚ_[p]) (x₀ : ℤ_[p]) : ℕ → ℤ_[p]
  | 0 => x₀
  | n + 1 => newtonStepInt f f' (newtonIter f f' x₀ n)

@[simp, grind =] theorem newtonIter_zero (f f' : ℤ_[p] → ℚ_[p]) (x₀ : ℤ_[p]) :
    newtonIter f f' x₀ 0 = x₀ := by rw [newtonIter]

@[simp, grind =] theorem newtonIter_succ (f f' : ℤ_[p] → ℚ_[p]) (x₀ : ℤ_[p]) (n : ℕ) :
    newtonIter f f' x₀ (n + 1) = newtonStepInt f f' (newtonIter f f' x₀ n) := by rw [newtonIter]

private lemma norm_sub_le_of_ball {x y c : ℤ_[p]} {R : ℝ} (hx : ‖x - c‖ ≤ R) (hy : ‖y - c‖ ≤ R) :
    ‖x - y‖ ≤ R := by
  rw [show x - y = (x - c) + -(y - c) by ring]
  exact (nonarchimedean _ _).trans (max_le hx (by rw [norm_neg]; exact hy))

/-- **Clarke's analytic Hensel/Newton theorem** on $c + p^k \mathbb{Z}_p$: under a bound $C$ on
`secondOrderQuotient`, Newton iterates converge to a root $r$ with
$|r - x_0|_p = |f(x_0)|_p / |f'(x_0)|_p$ and $|f'(r)|_p = |f'(x_0)|_p$, unique among points $y$ in
the ball with $C |y - x_0|_p < |f'(x_0)|_p$. -/
theorem existsUnique_root_of_secondOrderQuotient_le {f f' : ℤ_[p] → ℚ_[p]} {c x₀ : ℤ_[p]} {k : ℕ}
    {C : ℝ} (hx₀ : ‖x₀ - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hbound : ∀ x h : ℤ_[p], ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖h‖ ≤ (p : ℝ) ^ (-(k : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ C)
    (hd0 : f' x₀ ≠ 0) (hstep : ‖f x₀‖ ≤ ‖f' x₀‖ * (p : ℝ) ^ (-(k : ℤ)))
    (hquad : C * ‖f x₀‖ < ‖f' x₀‖ ^ 2) :
    ∃ r : ℤ_[p], ‖r - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ f r = 0 ∧
      ‖r - x₀‖ = ‖f x₀‖ / ‖f' x₀‖ ∧ ‖f' r‖ = ‖f' x₀‖ ∧
      (∀ n : ℕ, ‖newtonIter f f' x₀ n - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
        (newtonIter f f' x₀ (n + 1) : ℚ_[p]) = newtonStep f f' (newtonIter f f' x₀ n)) ∧
      Tendsto (newtonIter f f' x₀) atTop (nhds r) ∧
      ∀ y : ℤ_[p], ‖y - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → C * ‖y - x₀‖ < ‖f' x₀‖ → f y = 0 →
        y = r := by
  have hR_pos : 0 < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  have hC : 0 ≤ C := by
    simpa using hbound c 0 (by rw [sub_self, norm_zero]; exact hR_pos.le)
      (by rw [norm_zero]; exact hR_pos.le)
  have hd_pos : 0 < ‖f' x₀‖ := norm_pos_iff.mpr hd0
  have hR1 : (p : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le))
  have hpres : ∀ x : ℤ_[p], ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖f' x‖ = ‖f' x₀‖ →
      ‖f x‖ ≤ ‖f' x₀‖ * (p : ℝ) ^ (-(k : ℤ)) → C * ‖f x‖ < ‖f' x₀‖ ^ 2 →
      let x' := newtonStepInt f f' x
      (x' : ℚ_[p]) = newtonStep f f' x ∧ ‖x' - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
      ‖x' - x‖ = ‖f x‖ / ‖f' x₀‖ ∧ ‖f' x'‖ = ‖f' x₀‖ ∧ ‖f x'‖ ≤ C * (‖f x‖ / ‖f' x₀‖) ^ 2 :=
    fun x hxc hdx hfx_s hfx_q ↦ by
      have hfx_ne : f' x ≠ 0 := norm_pos_iff.mp (hdx.symm ▸ hd_pos)
      have hdiv_R : ‖f x / f' x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rwa [norm_div, hdx, div_le_iff₀ hd_pos, mul_comm]
      have hx'_coe : (newtonStepInt f f' x : ℚ_[p]) = newtonStep f f' x :=
        coe_newtonStepInt_of_norm_le_one <| by
          rw [newtonStep_def, sub_eq_add_neg]
          exact (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_coe]; exact norm_le_one x)
            (by rw [norm_neg]; exact hdiv_R.trans hR1))
      set x' := newtonStepInt f f' x
      have hδ_coe : ((x' - x : ℤ_[p]) : ℚ_[p]) = -(f x / f' x) := by
        rw [coe_sub, hx'_coe, newtonStep_def]; ring
      have hδ_norm : ‖x' - x‖ = ‖f x‖ / ‖f' x₀‖ := by
        rw [← norm_coe, hδ_coe, norm_neg, norm_div, hdx]
      have hδ_R : ‖x' - x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by rwa [← norm_coe, hδ_coe, norm_neg]
      have hx'c : ‖x' - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [show x' - c = (x' - x) + (x - c) by ring]
        exact (nonarchimedean _ _).trans (max_le hδ_R hxc)
      have hq1 := hbound x (x' - x) hxc hδ_R
      have hq2 : ‖secondOrderQuotient f f' (x + (x' - x)) (-(x' - x))‖ ≤ C := by
        rw [add_sub_cancel]; exact hbound x' (-(x' - x)) hx'c (by rw [norm_neg]; exact hδ_R)
      have hdd : ‖f' x' - f' x‖ < ‖f' x‖ := by
        have hlip := norm_deriv_sub_le_of_secondOrderQuotient_le hq1 hq2
        rw [add_sub_cancel, hδ_norm] at hlip
        exact (hlip.trans_eq (mul_div_assoc _ _ _).symm).trans_lt
          ((div_lt_div_of_pos_right hfx_q hd_pos).trans_eq (by rw [← hdx]; field_simp))
      have hdx' : ‖f' x'‖ = ‖f' x₀‖ := by
        rw [show f' x' = (f' x' - f' x) + f' x by ring, Padic.add_eq_max_of_ne hdd.ne,
          max_eq_right hdd.le, hdx]
      have htay := sub_sub_mul_eq_sq_mul_secondOrderQuotient f f' x (x' - x)
      rw [add_sub_cancel, hδ_coe, neg_mul, div_mul_cancel₀ _ hfx_ne, sub_neg_eq_add,
        sub_add_cancel] at htay
      exact ⟨hx'_coe, hx'c, hδ_norm, hdx', by
        rw [htay, norm_mul, norm_pow, norm_neg, norm_div, hdx, mul_comm]
        exact mul_le_mul_of_nonneg_right hq1 (sq_nonneg _)⟩
  set q : ℝ := C * ‖f x₀‖ / ‖f' x₀‖ ^ 2
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hC (norm_nonneg _)) (sq_nonneg _)
  have hq1 : q < 1 := (div_lt_one (sq_pos_of_pos hd_pos)).mpr hquad
  have hinv : ∀ n : ℕ, ‖newtonIter f f' x₀ n - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
      ‖f' (newtonIter f f' x₀ n)‖ = ‖f' x₀‖ ∧ ‖f (newtonIter f f' x₀ n)‖ ≤ q ^ n * ‖f x₀‖ ∧
      (newtonIter f f' x₀ (n + 1) : ℚ_[p]) = newtonStep f f' (newtonIter f f' x₀ n) ∧
      ‖newtonIter f f' x₀ (n + 1) - newtonIter f f' x₀ n‖ =
        ‖f (newtonIter f f' x₀ n)‖ / ‖f' x₀‖ := by
    have hcore : ∀ n : ℕ, ‖newtonIter f f' x₀ n - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
        ‖f' (newtonIter f f' x₀ n)‖ = ‖f' x₀‖ ∧ ‖f (newtonIter f f' x₀ n)‖ ≤ q ^ n * ‖f x₀‖ := by
      intro n; induction n with
      | zero => exact ⟨hx₀, rfl, by simp⟩
      | succ n ih =>
        rcases ih with ⟨hnc, hnd, hnf⟩
        have hfx0 := hnf.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1.le))
        have hn := hpres _ hnc hnd (hfx0.trans hstep) ((mul_le_mul_of_nonneg_left hfx0 hC).trans_lt
          hquad)
        refine ⟨hn.2.1, hn.2.2.2.1, (hn.2.2.2.2.trans_eq (by ring :
          C * (‖f (newtonIter f f' x₀ n)‖ / ‖f' x₀‖) ^ 2 =
          (C * ‖f (newtonIter f f' x₀ n)‖ / ‖f' x₀‖ ^ 2) * ‖f (newtonIter f f' x₀ n)‖)).trans ?_⟩
        exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfx0 hC)
          (sq_nonneg _)) hnf (norm_nonneg _) hq0).trans_eq (by rw [pow_succ']; ring)
    intro n; rcases hcore n with ⟨hnc, hnd, hnf⟩
    have hfx0 := hnf.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1.le))
    have hn := hpres _ hnc hnd (hfx0.trans hstep) ((mul_le_mul_of_nonneg_left hfx0 hC).trans_lt
      hquad)
    exact ⟨hnc, hnd, hnf, hn.1, hn.2.2.1⟩
  have hcauchy : CauchySeq (newtonIter f f' x₀) := by
    refine cauchySeq_of_le_geometric q (‖f x₀‖ / ‖f' x₀‖) hq1 fun n ↦ ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub, (hinv n).2.2.2.2]
    exact (div_le_div_of_nonneg_right (hinv n).2.2.1 hd_pos.le).trans_eq (by ring)
  obtain ⟨r, hr_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hrc : ‖r - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
    le_of_tendsto (hr_lim.sub tendsto_const_nhds).norm (Eventually.of_forall fun n ↦ (hinv n).1)
  have hnr : Tendsto (fun n ↦ ‖newtonIter f f' x₀ n - r‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hr_lim
  have hfr : f r = 0 := by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hnr.mul_const ‖f' r‖).add ((hnr.pow 2).mul_const C)))
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| by
        simp only [sub_zero]; exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hinv n).2.2.1)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖f x₀‖))
    set h := newtonIter f f' x₀ n - r
    have hhR : ‖h‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := norm_sub_le_of_ball (hinv n).1 hrc
    have htay := sub_sub_mul_eq_sq_mul_secondOrderQuotient f f' r h
    rw [show r + h = newtonIter f f' x₀ n by simp [h]] at htay
    rw [show f (newtonIter f f' x₀ n) - f r =
      (h : ℚ_[p]) * f' r + (h : ℚ_[p]) ^ 2 * secondOrderQuotient f f' r h by
        linear_combination htay]
    exact (norm_add_le _ _).trans <| by
      rw [norm_mul, norm_mul, norm_pow, norm_coe]; gcongr; exact hbound r h hrc hhR
  have hdr : ‖f' r‖ = ‖f' x₀‖ := by
    have hdt : Tendsto (fun n ↦ f' (newtonIter f f' x₀ n)) atTop (nhds (f' r)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hnr.const_mul C)
      set h := newtonIter f f' x₀ n - r
      have hhR : ‖h‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := norm_sub_le_of_ball (hinv n).1 hrc
      simpa [h] using norm_deriv_sub_le_of_secondOrderQuotient_le (hbound r h hrc hhR)
        (by rw [show r + h = newtonIter f f' x₀ n by simp [h]]
            exact hbound _ (-h) (hinv n).1 (by rw [norm_neg]; exact hhR))
    exact tendsto_nhds_unique hdt.norm
      (by simpa only [fun n ↦ (hinv n).2.1] using tendsto_const_nhds)
  have hrx0_le : ‖r - x₀‖ ≤ ‖f x₀‖ / ‖f' x₀‖ := by
    refine le_of_tendsto (hr_lim.sub tendsto_const_nhds).norm (Eventually.of_forall fun n ↦ ?_)
    induction n with
    | zero => simp [div_nonneg (norm_nonneg _) hd_pos.le]
    | succ n ih =>
      rw [show newtonIter f f' x₀ (n + 1) - x₀ =
        (newtonIter f f' x₀ (n + 1) - newtonIter f f' x₀ n) + (newtonIter f f' x₀ n - x₀) by ring]
      refine (nonarchimedean _ _).trans (max_le ?_ ih)
      rw [(hinv n).2.2.2.2]
      exact div_le_div_of_nonneg_right
        ((hinv n).2.2.1.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1.le)))
        hd_pos.le
  have hCrx0 : C * ‖r - x₀‖ < ‖f' x₀‖ :=
    ((mul_le_mul_of_nonneg_left hrx0_le hC).trans_eq (mul_div_assoc _ _ _).symm).trans_lt
      ((div_lt_div_of_pos_right hquad hd_pos).trans_eq (by field_simp))
  have hrx0 : ‖r - x₀‖ = ‖f x₀‖ / ‖f' x₀‖ := by
    have hlin := norm_eq_mul_norm_deriv_of_secondOrderQuotient_le hfr (hbound r · hrc)
      (norm_sub_le_of_ball hx₀ hrc) (by rw [norm_sub_rev, hdr]; exact hCrx0)
    rw [norm_sub_rev, hdr] at hlin; exact (eq_div_iff hd_pos.ne').mpr hlin.symm
  refine ⟨r, hrc, hfr, hrx0, hdr, fun n ↦ ⟨(hinv n).1, (hinv n).2.2.2.1⟩, hr_lim, ?_⟩
  intro y hyc hCy hfy
  have hCyr : C * ‖y - r‖ < ‖f' r‖ := by
    rw [hdr, show y - r = (y - x₀) + -(r - x₀) by ring]
    exact (mul_le_mul_of_nonneg_left
      (by have hna := nonarchimedean (y - x₀) (-(r - x₀)); rwa [norm_neg] at hna) hC).trans_lt
      ((mul_max_of_nonneg _ _ hC).trans_lt (max_lt hCy hCrx0))
  have hlin := norm_eq_mul_norm_deriv_of_secondOrderQuotient_le hfr (hbound r · hrc)
    (norm_sub_le_of_ball hyc hrc) hCyr
  rw [hfy, norm_zero, hdr] at hlin
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_right hd_pos.ne'))

/-- When $C p^{-k} < |f'(x_0)|_p$, the root is unique in the entire closed ball $c + p^k
\mathbb{Z}_p$. -/
theorem existsUnique_root_in_ball_of_secondOrderQuotient_le {f f' : ℤ_[p] → ℚ_[p]} {c x₀ : ℤ_[p]}
    {k : ℕ} {C : ℝ} (hx₀ : ‖x₀ - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hbound : ∀ x h : ℤ_[p], ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖h‖ ≤ (p : ℝ) ^ (-(k : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ C)
    (hd0 : f' x₀ ≠ 0) (hstep : ‖f x₀‖ ≤ ‖f' x₀‖ * (p : ℝ) ^ (-(k : ℤ)))
    (hball : C * (p : ℝ) ^ (-(k : ℤ)) < ‖f' x₀‖) :
    ∃! r : ℤ_[p], ‖r - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ f r = 0 := by
  have hR_pos : 0 < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  have hC : 0 ≤ C := by
    simpa using hbound c 0 (by rw [sub_self, norm_zero]; exact hR_pos.le)
      (by rw [norm_zero]; exact hR_pos.le)
  have hquad : C * ‖f x₀‖ < ‖f' x₀‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_left hstep hC).trans_eq (by ring :
      C * (‖f' x₀‖ * (p : ℝ) ^ (-(k : ℤ))) = (C * (p : ℝ) ^ (-(k : ℤ))) * ‖f' x₀‖)).trans_lt
      (by rw [sq]; exact mul_lt_mul_of_pos_right hball (norm_pos_iff.mpr hd0))
  obtain ⟨r, hrc, hfr, -, -, -, -, huniq⟩ :=
    existsUnique_root_of_secondOrderQuotient_le hx₀ hbound hd0 hstep hquad
  exact ⟨r, ⟨hrc, hfr⟩, fun y ⟨hyc, hfy⟩ ↦ huniq y hyc
    ((mul_le_mul_of_nonneg_left (norm_sub_le_of_ball hyc hx₀) hC).trans_lt hball) hfy⟩

/-- Strict $\min$-bound corollary of `PadicInt.existsUnique_root_of_secondOrderQuotient_le`. -/
theorem existsUnique_root_of_norm_lt_min {f f' : ℤ_[p] → ℚ_[p]} {c x₀ : ℤ_[p]} {k : ℕ} {C : ℝ}
    (hC : 0 < C) (hx₀ : ‖x₀ - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hbound : ∀ x h : ℤ_[p], ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖h‖ ≤ (p : ℝ) ^ (-(k : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ C)
    (hconv : ‖f x₀‖ < min (‖f' x₀‖ / (p : ℝ) ^ ((k : ℤ) - 1)) (‖f' x₀‖ ^ 2 / C)) :
    ∃ r : ℤ_[p], ‖r - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ f r = 0 ∧
      ‖r - x₀‖ = ‖f x₀‖ / ‖f' x₀‖ ∧ ‖f' r‖ = ‖f' x₀‖ ∧
      (∀ n : ℕ, ‖newtonIter f f' x₀ n - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
        (newtonIter f f' x₀ (n + 1) : ℚ_[p]) = newtonStep f f' (newtonIter f f' x₀ n)) ∧
      Tendsto (newtonIter f f' x₀) atTop (nhds r) ∧
      ∀ y : ℤ_[p], ‖y - c‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → C * ‖y - x₀‖ < ‖f' x₀‖ → f y = 0 →
        y = r := by
  have hd0 : f' x₀ ≠ 0 := fun h0 ↦ by
    have hlt := lt_of_lt_of_le hconv (min_le_right _ _)
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_div] at hlt
    exact (norm_nonneg (f x₀)).not_gt hlt
  have hd_pos : 0 < ‖f' x₀‖ := norm_pos_iff.mpr hd0
  have hquad : C * ‖f x₀‖ < ‖f' x₀‖ ^ 2 := by
    rw [mul_comm]; exact (lt_div_iff₀ hC).mp (lt_of_lt_of_le hconv (min_le_right _ _))
  have hstep : ‖f x₀‖ ≤ ‖f' x₀‖ * (p : ℝ) ^ (-(k : ℤ)) := by
    have hdiv : ‖f x₀ / f' x₀‖ < (p : ℝ) ^ (-(k : ℤ) + 1) := by
      rw [norm_div, div_lt_iff₀ hd_pos, show (p : ℝ) ^ (-(k : ℤ) + 1) =
        ((p : ℝ) ^ ((k : ℤ) - 1))⁻¹ by rw [← zpow_neg]; congr 1; ring, mul_comm, ← div_eq_mul_inv]
      exact lt_of_lt_of_le hconv (min_le_left _ _)
    have hle := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (f x₀ / f' x₀) (-(k : ℤ))).mpr hdiv
    rwa [norm_div, div_le_iff₀ hd_pos, mul_comm] at hle
  exact existsUnique_root_of_secondOrderQuotient_le hx₀ hbound hd0 hstep hquad

/-- Clarke's $2$-adic convergence criterion: $|f(x_0)|_2 < \min(|f'(x_0)|_2 / 2^{k-1},
|f'(x_0)|_2^2 / C)$ on $c + 2^k \mathbb{Z}_2$ ($C > 0$) guarantees Newton convergence to a root. -/
theorem existsUnique_root_two_of_norm_lt_min {f f' : ℤ_[2] → ℚ_[2]} {c x₀ : ℤ_[2]} {k : ℕ} {C : ℝ}
    (hC : 0 < C) (hx₀ : ‖x₀ - c‖ ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hbound : ∀ x h : ℤ_[2], ‖x - c‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → ‖h‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ C)
    (hconv : ‖f x₀‖ < min (‖f' x₀‖ / (2 : ℝ) ^ ((k : ℤ) - 1)) (‖f' x₀‖ ^ 2 / C)) :
    ∃ r : ℤ_[2], ‖r - c‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧ f r = 0 ∧
      ‖r - x₀‖ = ‖f x₀‖ / ‖f' x₀‖ ∧ ‖f' r‖ = ‖f' x₀‖ ∧
      (∀ n : ℕ, ‖newtonIter f f' x₀ n - c‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧
        (newtonIter f f' x₀ (n + 1) : ℚ_[2]) = newtonStep f f' (newtonIter f f' x₀ n)) ∧
      Tendsto (newtonIter f f' x₀) atTop (nhds r) ∧
      ∀ y : ℤ_[2], ‖y - c‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) → C * ‖y - x₀‖ < ‖f' x₀‖ → f y = 0 →
        y = r :=
  existsUnique_root_of_norm_lt_min (p := 2) hC (by simpa using hx₀) (by simpa using hbound)
    (by simpa using hconv)
end ClarkeHensel

section Witnesses
private lemma enatVal_eq_zero_of_isUnit {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (hu : IsUnit z) :
    enatVal z = 0 := by
  have hlt : enatVal z < 1 := not_le.mp <| mt (le_enatVal_iff_pow_dvd z 1).mp <| by
    rw [pow_one]; exact fun hd ↦ not_isUnit_iff_dvd.mpr hd hu
  cases h : enatVal z with
  | top => simp [h] at hlt
  | coe k =>
    rw [h] at hlt
    have hk : k < 1 := ENat.natCast_lt_natCast.mp hlt
    simp [show k = 0 by omega]

/-- Concrete $2$-adic valuation witness: $v_2(12) = 2$ in $\mathbb{Z}_2$. -/
theorem enatVal_twelve_two : enatVal (12 : ℤ_[2]) = 2 := by
  have h3 : enatVal (3 : ℤ_[2]) = 0 :=
    enatVal_eq_zero_of_isUnit (isUnit_natCast_iff.mpr (by decide : ¬ 2 ∣ 3))
  rw [show (12 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 2 * (3 : ℤ_[2]) by norm_num, enatVal_mul, enatVal_pow,
    enatVal_p, h3]; simp

/-- Concrete $3$-adic valuation witness: $v_3(18) = 2$ in $\mathbb{Z}_3$. -/
theorem enatVal_eighteen_three : enatVal (18 : ℤ_[3]) = 2 := by
  have h2 : enatVal (2 : ℤ_[3]) = 0 :=
    enatVal_eq_zero_of_isUnit (isUnit_natCast_iff.mpr (by decide : ¬ 3 ∣ 2))
  rw [show (18 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 2 * (2 : ℤ_[3]) by norm_num, enatVal_mul, enatVal_pow,
    enatVal_p, h2]; simp

/-- Positive non-integer witness for `PadicInt.HasDyadicMinPrimeStep`: $f(n) = v_2(n - (-1/3))$. -/
theorem exists_hasDyadicMinPrimeStep_and_ne_top :
    ∃ f : ℤ → ℕ∞, HasDyadicMinPrimeStep f ∧ ∀ n : ℤ, f n ≠ ⊤ := by
  have hu3 : IsUnit (3 : ℤ_[2]) := isUnit_natCast_iff.mpr (by decide : ¬ 2 ∣ 3)
  let E : ℤ_[2] := -((hu3.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  refine ⟨fun n ↦ enatVal ((n : ℤ_[2]) - E),
    (exists_enatVal_sub_iff _).mp ⟨E, fun _ ↦ rfl⟩, fun n ↦ ?_⟩
  rw [enatVal_ne_top_iff, sub_ne_zero]; intro hEq
  have h3E : (3 : ℤ_[2]) * E = -1 := by dsimp only [E]; rw [mul_neg, IsUnit.mul_val_inv]
  have hz : (3 * n : ℤ) = -1 := Int.cast_injective (α := ℤ_[2]) (by push_cast; rw [hEq, h3E])
  omega

/-- Negative witness: the constant zero function fails `PadicInt.HasDyadicMinPrimeStep`. -/
theorem not_hasDyadicMinPrimeStep_zero : ¬ HasDyadicMinPrimeStep (fun _ ↦ (0 : ℕ∞)) :=
  fun h ↦ lt_irrefl (0 : ℕ∞) ((h 0 0).2 rfl)

/-- Concrete $2$-adic witness for `PadicInt.secondOrderQuotient` and Clarke's analytic Hensel
theorem on $f(x) = x^2 - 17$ around $x_0 = 1$. -/
theorem secondOrderQuotient_sq_sub_seventeen_and_root :
    (∀ x h : ℤ_[2], h ≠ 0 →
      secondOrderQuotient (fun z : ℤ_[2] ↦ (z : ℚ_[2]) ^ 2 - 17) (fun z ↦ 2 * (z : ℚ_[2])) x h =
        1) ∧
    ∃ r : ℤ_[2], (r : ℚ_[2]) ^ 2 = 17 ∧ ‖r - 1‖ = 1 / 8 := by
  let f : ℤ_[2] → ℚ_[2] := fun z ↦ (z : ℚ_[2]) ^ 2 - 17
  let f' : ℤ_[2] → ℚ_[2] := fun z ↦ 2 * (z : ℚ_[2])
  have hq : ∀ x h : ℤ_[2], h ≠ 0 → secondOrderQuotient f f' x h = 1 := fun x h hh ↦ by
    rw [secondOrderQuotient_of_ne_zero hh, show f (x + h) - f x - (h : ℚ_[2]) * f' x =
      (h : ℚ_[2]) ^ 2 by dsimp only [f, f']; rw [coe_add]; ring,
      div_self (pow_ne_zero 2 (coe_ne_zero.mpr hh))]
  have hbound : ∀ x h : ℤ_[2], ‖x - 1‖ ≤ (2 : ℝ) ^ (-(0 : ℤ)) → ‖h‖ ≤ (2 : ℝ) ^ (-(0 : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ 1 := fun x h _ _ ↦ by
    by_cases hh : h = 0; · simp [hh]
    rw [hq x h hh, norm_one]
  have hf1 : ‖f 1‖ = 1 / 16 := by
    rw [show f 1 = -(((2 : ℕ) : ℚ_[2]) ^ 4) by dsimp only [f]; norm_num, norm_neg, norm_pow,
      Padic.norm_p]; norm_num
  have hd1 : ‖f' 1‖ = 1 / 2 := by
    rw [show f' 1 = ((2 : ℕ) : ℚ_[2]) by dsimp only [f']; norm_num, Padic.norm_p]; norm_num
  obtain ⟨r, -, hfr, hdist, -, -, -, -⟩ :=
    existsUnique_root_two_of_norm_lt_min (k := 0) (c := 1) (x₀ := 1) zero_lt_one (by simp) hbound
      (by rw [hf1, hd1]; norm_num)
  exact ⟨hq, r, sub_eq_zero.mp hfr, by rw [hdist, hf1, hd1]; norm_num⟩

/-- Sharpness counterexample for the uniqueness ball: $f(x) = x(x - 2)$ on $2\mathbb{Z}_2$ has two
distinct roots $0$ and $2$ when $C |2 - 0|_2 = |f'(0)|_2$. -/
theorem exists_two_roots_in_ball_of_secondOrderQuotient_le :
    let f : ℤ_[2] → ℚ_[2] := fun z ↦ (z : ℚ_[2]) * ((z : ℚ_[2]) - 2)
    let f' : ℤ_[2] → ℚ_[2] := fun z ↦ 2 * (z : ℚ_[2]) - 2
    ‖(0 : ℤ_[2]) - 0‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) ∧
    (∀ x h : ℤ_[2], ‖x - 0‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) → ‖h‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) →
      ‖secondOrderQuotient f f' x h‖ ≤ 1) ∧
    f' 0 ≠ 0 ∧ ‖f 0‖ ≤ ‖f' 0‖ * (2 : ℝ) ^ (-(1 : ℤ)) ∧ (1 : ℝ) * ‖f 0‖ < ‖f' 0‖ ^ 2 ∧
    (∃ r₁ r₂ : ℤ_[2], r₁ ≠ r₂ ∧ ‖r₁ - 0‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) ∧
      ‖r₂ - 0‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) ∧ f r₁ = 0 ∧ f r₂ = 0) := by
  intro f f'
  have hd0 : f' 0 ≠ 0 := by dsimp only [f']; norm_num
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  refine ⟨by norm_num, fun x h _ _ ↦ ?_, hd0, by rw [hf0, norm_zero]; positivity,
    by rw [hf0, norm_zero, mul_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hd0),
    ⟨0, (2 : ℕ), by norm_num, by norm_num, ?_, hf0, ?_⟩⟩
  · by_cases hh : h = 0; · simp [hh]
    rw [secondOrderQuotient_of_ne_zero hh, show f (x + h) - f x - (h : ℚ_[2]) * f' x =
      (h : ℚ_[2]) ^ 2 by dsimp only [f, f']; rw [coe_add]; ring,
      div_self (pow_ne_zero 2 (coe_ne_zero.mpr hh)), norm_one]
  · rw [sub_zero, norm_p]; norm_num
  · dsimp only [f]; rw [coe_natCast]; norm_num
end Witnesses

end PadicInt
