module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.Primorial

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler Products and Local Congruence Densities for the Goldston–Yıldırım Sieve

This module develops the local congruence densities `localBetaPrime`, their CRT factorization
`localBeta`, and the finite squarefree Euler-product expansions for the multivariate
Goldston–Yıldırım sieve Dirichlet series `sieveDirichletSum`.

## Main declarations

* `Dynamics.localBetaPrime`, `Dynamics.localBeta`, `Dynamics.card_mod_congr_eq_localBeta`
* `Dynamics.localEulerFactor`, `Dynamics.sieveDirichletTerm`, `Dynamics.sieveDirichletSum`
* `Dynamics.sqfreePairFinset`, `Dynamics.sum_sqfree_eq_prod_localEulerFactor`,
  `Dynamics.sum_norm_sqfree_eq_prod`
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators
open Filter Finset Nat ArithmeticFunction

/-! ### Section 1: Local Linear-Form Congruence Densities and CRT -/

/-- Local density of solutions `v : Fin D → ZMod p` to the affine congruence system
`W * (∑ a, c i a * v a) + b - W * N * q i ≡ 0 [ZMOD p]` for all `i ∈ S`. -/
noncomputable def localBetaPrime {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (S : Finset (Fin t)) : ℝ :=
  if hp : p = 0 then 0
  else
    have : NeZero p := ⟨hp⟩
    ((Finset.univ.filter (fun v : Fin D → ZMod p ↦
        ∀ i ∈ S, (W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
          (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0)).card : ℝ) / ((p : ℝ) ^ D)

lemma localBetaPrime_def {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (S : Finset (Fin t)) :
    localBetaPrime c W b N q p S =
      if hp : p = 0 then 0
      else
        have : NeZero p := ⟨hp⟩
        ((Finset.univ.filter (fun v : Fin D → ZMod p ↦
            ∀ i ∈ S, (W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
              (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0)).card : ℝ) /
          ((p : ℝ) ^ D) := rfl

@[simp, grind =]
lemma localBetaPrime_zero {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (S : Finset (Fin t)) : localBetaPrime c W b N q 0 S = 0 := by
  simp [localBetaPrime_def]

lemma localBetaPrime_nonneg {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (S : Finset (Fin t)) : 0 ≤ localBetaPrime c W b N q p S := by
  unfold localBetaPrime
  split_ifs
  · exact le_rfl
  · positivity

lemma localBetaPrime_le_one {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (S : Finset (Fin t)) : localBetaPrime c W b N q p S ≤ 1 := by
  unfold localBetaPrime
  split_ifs with hp
  · exact zero_le_one
  · have : NeZero p := ⟨hp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) D
    rw [div_le_one hp_pos]
    have hcard : (Finset.univ.filter (fun v : Fin D → ZMod p ↦
        ∀ i ∈ S, (W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
          (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0)).card ≤ p ^ D := by
      calc _ ≤ (Finset.univ : Finset (Fin D → ZMod p)).card := Finset.card_filter_le _ _
        _ = p ^ D := by simp [ZMod.card]
    exact_mod_cast hcard

@[simp]
lemma localBetaPrime_empty {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p ≠ 0) : localBetaPrime c W b N q p ∅ = 1 := by
  have : NeZero p := ⟨hp⟩
  unfold localBetaPrime
  rw [dite_eq_right hp]
  have hpos : (0 : ℝ) < (p : ℝ) ^ D :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) D
  simp [ZMod.card, hpos.ne']

lemma localBetaPrime_mono {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) {S₁ S₂ : Finset (Fin t)} (h : S₁ ⊆ S₂) :
    localBetaPrime c W b N q p S₂ ≤ localBetaPrime c W b N q p S₁ := by
  unfold localBetaPrime
  split_ifs with hp
  · exact le_rfl
  · have : NeZero p := ⟨hp⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact fun i hi ↦ hv i (h hi)

lemma localBetaPrime_of_dvd_W {D t : ℕ} (c : Fin t → Fin D → ℤ) {W b : ℕ} (N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : p ∣ W) (hbW : Nat.Coprime b W)
    {S : Finset (Fin t)} (hS : S.Nonempty) : localBetaPrime c W b N q p S = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold localBetaPrime
  rw [dite_eq_right hp.ne_zero]
  have hW0 : (W : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff W p).mpr hpW
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hpb : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h
    have h1 : p ∣ Nat.gcd b W := Nat.dvd_gcd hpb hpW
    rw [hbW.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  obtain ⟨i₀, hi₀⟩ := hS
  have hempty : Finset.univ.filter (fun v : Fin D → ZMod p ↦
      ∀ i ∈ S, (W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
        (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ hv
    have := hv i₀ hi₀
    rw [hW0, zero_mul, zero_mul, zero_mul, zero_add, sub_zero] at this
    exact hb0 this
  simp [hempty]

private lemma zmod_intCast_ne_zero_of_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hbd : |z| < p) : (z : ZMod p) ≠ 0 := by
  intro h
  have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  have hnat : p ∣ z.natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hle : p ≤ z.natAbs := Nat.le_of_dvd hpos hnat
  have hlt : z.natAbs < p := by
    have : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
    omega
  omega

lemma localBetaPrime_singleton {D t L : ℕ} (c : Fin t → Fin D → ℤ) {W : ℕ} (b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    (i : Fin t) (hnz : ∃ a, c i a ≠ 0) (hcL : ∀ a, |c i a| ≤ L) (hLp : L < p) :
    localBetaPrime c W b N q p {i} = (p : ℝ)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold localBetaPrime
  rw [dite_eq_right hp.ne_zero]
  obtain ⟨a₀, ha₀⟩ := hnz
  have hW_ne : (W : ZMod p) ≠ 0 := fun h ↦ hpW ((ZMod.natCast_eq_zero_iff W p).mp h)
  have hc_ne : (c i a₀ : ZMod p) ≠ 0 :=
    zmod_intCast_ne_zero_of_lt ha₀ (lt_of_le_of_lt (hcL a₀) (by exact_mod_cast hLp))
  have hWc_ne : (W : ZMod p) * (c i a₀ : ZMod p) ≠ 0 := mul_ne_zero hW_ne hc_ne
  let e : (Fin D → ZMod p) ≃ ({a : Fin D // a ≠ a₀} → ZMod p) × ZMod p :=
    { toFun := fun v ↦ (fun a ↦ v a.val, v a₀)
      invFun := fun u a ↦ if h : a = a₀ then u.2 else u.1 ⟨a, h⟩
      left_inv := fun v ↦ by
        ext a; by_cases h : a = a₀ <;> simp [h]
      right_inv := fun u ↦ by
        refine Prod.ext ?_ (by simp)
        ext a; simp [a.property] }
  let sol : ({a : Fin D // a ≠ a₀} → ZMod p) → ZMod p := fun rest ↦
    ((W : ZMod p) * (c i a₀ : ZMod p))⁻¹ *
      ((W : ZMod p) * (N : ZMod p) * (q i : ZMod p) - (b : ZMod p) -
        (W : ZMod p) * ∑ a : {a : Fin D // a ≠ a₀}, (c i a.val : ZMod p) * rest a)
  have hcond : ∀ v : Fin D → ZMod p,
      ((W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
        (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0) ↔
      v a₀ = sol (fun a ↦ v a.val) := by
    intro v
    have hsplit : (∑ a : Fin D, (c i a : ZMod p) * v a) =
        (c i a₀ : ZMod p) * v a₀ +
          ∑ a : {a : Fin D // a ≠ a₀}, (c i a.val : ZMod p) * v a.val := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      congr 1
      exact Finset.sum_subtype (Finset.univ.erase a₀) (p := fun a : Fin D ↦ a ≠ a₀)
        (fun a ↦ by simp) (fun a ↦ (c i a : ZMod p) * v a)
    rw [hsplit]
    constructor
    · intro h
      have h1 : ((W : ZMod p) * (c i a₀ : ZMod p)) * v a₀ =
          (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) - (b : ZMod p) -
            (W : ZMod p) * ∑ a : {a : Fin D // a ≠ a₀}, (c i a.val : ZMod p) * v a.val := by
        have := eq_of_sub_eq_zero h
        grind
      dsimp only [sol]
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hWc_ne, one_mul]
    · intro h
      have h1 : ((W : ZMod p) * (c i a₀ : ZMod p)) * v a₀ =
          (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) - (b : ZMod p) -
            (W : ZMod p) * ∑ a : {a : Fin D // a ≠ a₀}, (c i a.val : ZMod p) * v a.val := by
        rw [h]; dsimp only [sol]; rw [← mul_assoc, mul_inv_cancel₀ hWc_ne, one_mul]
      grind
  have hcard_eq : (Finset.univ.filter (fun v : Fin D → ZMod p ↦
      ∀ j ∈ ({i} : Finset (Fin t)), (W : ZMod p) * (∑ a : Fin D, (c j a : ZMod p) * v a) +
        (b : ZMod p) - (W : ZMod p) * (N : ZMod p) * (q j : ZMod p) = 0)).card =
      p ^ (D - 1) := by
    have hbij : (Finset.univ.filter (fun v : Fin D → ZMod p ↦
        ∀ j ∈ ({i} : Finset (Fin t)), (W : ZMod p) * (∑ a : Fin D, (c j a : ZMod p) * v a) +
          (b : ZMod p) - (W : ZMod p) * (N : ZMod p) * (q j : ZMod p) = 0)).card =
        (Finset.univ : Finset ({a : Fin D // a ≠ a₀} → ZMod p)).card := by
      refine Finset.card_bij (fun v _ a ↦ v a.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ h12
        have hv1' : v₁ a₀ = sol (fun a ↦ v₁ a.val) :=
          (hcond v₁).mp ((Finset.mem_filter.mp hv₁).2 i (Finset.mem_singleton_self i))
        have hv2' : v₂ a₀ = sol (fun a ↦ v₂ a.val) :=
          (hcond v₂).mp ((Finset.mem_filter.mp hv₂).2 i (Finset.mem_singleton_self i))
        ext a
        by_cases ha : a = a₀
        · subst ha; rw [hv1', hv2', h12]
        · exact congrFun h12 ⟨a, ha⟩
      · intro rest _
        refine ⟨e.symm (rest, sol rest), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro j hj
          rw [Finset.mem_singleton.mp hj]
          rw [hcond]
          have h1 : e.symm (rest, sol rest) a₀ = sol rest := by simp [e]
          have h2 : (fun a : {a : Fin D // a ≠ a₀} ↦ e.symm (rest, sol rest) a.val) = rest := by
            ext a; simp [e, a.property]
          rw [h1, h2]
        · ext a; simp [e, a.property]
    rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a₀)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  dsimp only
  rw [hcard_eq, Nat.cast_pow]
  have hpow : (p : ℝ) ^ D = (p : ℝ) ^ (D - 1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hDpos]
  rw [hpow, ← div_div, div_self (pow_ne_zero _ hp_pos.ne'), one_div]

lemma localBetaPrime_pair {D t L : ℕ} (c : Fin t → Fin D → ℤ) {W : ℕ} (b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    {i j : Fin t} (hlin : ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hLp : 2 * L ^ 2 < p) :
    localBetaPrime c W b N q p {i, j} = ((p : ℝ) ^ 2)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold localBetaPrime
  rw [dite_eq_right hp.ne_zero]
  obtain ⟨a₀, a₁, hdet_nz⟩ := hlin
  have ha01 : a₀ ≠ a₁ := fun h ↦ hdet_nz (by subst h; ring)
  let Δ : ℤ := c i a₀ * c j a₁ - c i a₁ * c j a₀
  have hΔ_nz : Δ ≠ 0 := sub_ne_zero.mpr hdet_nz
  have hΔ_bd : |Δ| < p := by
    have h1 : |c i a₀ * c j a₁| ≤ (L : ℤ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hcL i a₀) (hcL j a₁) (abs_nonneg _) (by positivity)
    have h2 : |c i a₁ * c j a₀| ≤ (L : ℤ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hcL i a₁) (hcL j a₀) (abs_nonneg _) (by positivity)
    have h3 : |Δ| ≤ |c i a₀ * c j a₁| + |c i a₁ * c j a₀| := abs_sub _ _
    have h4 : (2 * L ^ 2 : ℤ) < (p : ℤ) := by exact_mod_cast hLp
    linarith
  have hW_ne : (W : ZMod p) ≠ 0 := fun h ↦ hpW ((ZMod.natCast_eq_zero_iff W p).mp h)
  have hΔ_ne : (Δ : ZMod p) ≠ 0 := zmod_intCast_ne_zero_of_lt hΔ_nz hΔ_bd
  have hΔ_eq : (Δ : ZMod p) =
      (c i a₀ : ZMod p) * (c j a₁ : ZMod p) - (c i a₁ : ZMod p) * (c j a₀ : ZMod p) := by
    dsimp only [Δ]; push_cast; rfl
  let Rest := {a : Fin D // a ≠ a₀ ∧ a ≠ a₁}
  let rhs : Fin t → (Rest → ZMod p) → ZMod p := fun r rest ↦
    (W : ZMod p)⁻¹ * ((W : ZMod p) * (N : ZMod p) * (q r : ZMod p) - (b : ZMod p)) -
      ∑ a : Rest, (c r a.val : ZMod p) * rest a
  let sol0 : (Rest → ZMod p) → ZMod p := fun rest ↦
    (Δ : ZMod p)⁻¹ * ((c j a₁ : ZMod p) * rhs i rest - (c i a₁ : ZMod p) * rhs j rest)
  let sol1 : (Rest → ZMod p) → ZMod p := fun rest ↦
    (Δ : ZMod p)⁻¹ * (-(c j a₀ : ZMod p) * rhs i rest + (c i a₀ : ZMod p) * rhs j rest)
  have hsplit : ∀ (r : Fin t) (v : Fin D → ZMod p),
      (∑ a : Fin D, (c r a : ZMod p) * v a) =
      (c r a₀ : ZMod p) * v a₀ + (c r a₁ : ZMod p) * v a₁ +
        ∑ a : Rest, (c r a.val : ZMod p) * v a.val := by
    intro r v
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
    have ha1_mem : a₁ ∈ Finset.univ.erase a₀ :=
      Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ a₁⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a₀) _ ha1_mem, ← add_assoc]
    congr 1
    exact Finset.sum_subtype ((Finset.univ.erase a₀).erase a₁)
      (p := fun a : Fin D ↦ a ≠ a₀ ∧ a ≠ a₁)
      (fun a ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto)
      (fun a ↦ (c r a : ZMod p) * v a)
  have hcond_one : ∀ (r : Fin t) (v : Fin D → ZMod p),
      ((W : ZMod p) * (∑ a : Fin D, (c r a : ZMod p) * v a) + (b : ZMod p) -
        (W : ZMod p) * (N : ZMod p) * (q r : ZMod p) = 0) ↔
      (c r a₀ : ZMod p) * v a₀ + (c r a₁ : ZMod p) * v a₁ = rhs r (fun a ↦ v a.val) := by
    intro r v
    rw [hsplit r v]
    dsimp only [rhs]
    constructor
    · intro h
      have h1 : (W : ZMod p) * ((c r a₀ : ZMod p) * v a₀ + (c r a₁ : ZMod p) * v a₁ +
          ∑ a : Rest, (c r a.val : ZMod p) * v a.val) =
          (W : ZMod p) * (N : ZMod p) * (q r : ZMod p) - (b : ZMod p) := by
        have := eq_of_sub_eq_zero h; grind
      have h2 := congrArg ((W : ZMod p)⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel₀ hW_ne, one_mul] at h2
      grind
    · intro h
      have h1 : (c r a₀ : ZMod p) * v a₀ + (c r a₁ : ZMod p) * v a₁ +
          ∑ a : Rest, (c r a.val : ZMod p) * v a.val =
          (W : ZMod p)⁻¹ * ((W : ZMod p) * (N : ZMod p) * (q r : ZMod p) - (b : ZMod p)) := by
        grind
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hW_ne, one_mul]
      ring
  have hcond_pair : ∀ v : Fin D → ZMod p,
      ((∀ r ∈ ({i, j} : Finset (Fin t)),
        (W : ZMod p) * (∑ a : Fin D, (c r a : ZMod p) * v a) + (b : ZMod p) -
          (W : ZMod p) * (N : ZMod p) * (q r : ZMod p) = 0)) ↔
      (v a₀ = sol0 (fun a ↦ v a.val) ∧ v a₁ = sol1 (fun a ↦ v a.val)) := by
    intro v
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [hcond_one i v, hcond_one j v]
    set x0 := v a₀; set x1 := v a₁
    set r_i := rhs i (fun a ↦ v a.val); set r_j := rhs j (fun a ↦ v a.val)
    set ci0 := (c i a₀ : ZMod p); set ci1 := (c i a₁ : ZMod p)
    set cj0 := (c j a₀ : ZMod p); set cj1 := (c j a₁ : ZMod p)
    constructor
    · rintro ⟨hi, hj⟩
      constructor
      · dsimp only [sol0]
        have h0 : (Δ : ZMod p) * x0 = cj1 * r_i - ci1 * r_j := by
          rw [hΔ_eq, ← hi, ← hj]; ring
        rw [← h0, ← mul_assoc, inv_mul_cancel₀ hΔ_ne, one_mul]
      · dsimp only [sol1]
        have h1 : (Δ : ZMod p) * x1 = -cj0 * r_i + ci0 * r_j := by
          rw [hΔ_eq, ← hi, ← hj]; ring
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ hΔ_ne, one_mul]
    · rintro ⟨hx0, hx1⟩
      dsimp only [sol0, sol1] at hx0 hx1
      constructor
      · have h0 : (Δ : ZMod p) * (ci0 * x0 + ci1 * x1) = (Δ : ZMod p) * r_i := by
          rw [hx0, hx1]
          have : (Δ : ZMod p) * (ci0 * ((Δ : ZMod p)⁻¹ * (cj1 * r_i - ci1 * r_j)) +
              ci1 * ((Δ : ZMod p)⁻¹ * (-cj0 * r_i + ci0 * r_j))) =
              ((Δ : ZMod p) * (Δ : ZMod p)⁻¹) *
                (ci0 * (cj1 * r_i - ci1 * r_j) + ci1 * (-cj0 * r_i + ci0 * r_j)) := by ring
          rw [this, mul_inv_cancel₀ hΔ_ne, one_mul, hΔ_eq]; ring
        exact mul_left_cancel₀ hΔ_ne h0
      · have h1 : (Δ : ZMod p) * (cj0 * x0 + cj1 * x1) = (Δ : ZMod p) * r_j := by
          rw [hx0, hx1]
          have : (Δ : ZMod p) * (cj0 * ((Δ : ZMod p)⁻¹ * (cj1 * r_i - ci1 * r_j)) +
              cj1 * ((Δ : ZMod p)⁻¹ * (-cj0 * r_i + ci0 * r_j))) =
              ((Δ : ZMod p) * (Δ : ZMod p)⁻¹) *
                (cj0 * (cj1 * r_i - ci1 * r_j) + cj1 * (-cj0 * r_i + ci0 * r_j)) := by ring
          rw [this, mul_inv_cancel₀ hΔ_ne, one_mul, hΔ_eq]; ring
        exact mul_left_cancel₀ hΔ_ne h1
  have hcard_Rest : Fintype.card Rest = D - 2 := by
    have hcard_er : ((Finset.univ.erase a₀).erase a₁).card = D - 2 := by
      have ha1_mem : a₁ ∈ Finset.univ.erase a₀ :=
        Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ a₁⟩
      rw [Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_fin]
      omega
    rw [← hcard_er]
    rw [Fintype.card_subtype]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  have hcard_eq : (Finset.univ.filter (fun v : Fin D → ZMod p ↦
      ∀ r ∈ ({i, j} : Finset (Fin t)), (W : ZMod p) * (∑ a : Fin D, (c r a : ZMod p) * v a) +
        (b : ZMod p) - (W : ZMod p) * (N : ZMod p) * (q r : ZMod p) = 0)).card =
      p ^ (D - 2) := by
    have hbij : (Finset.univ.filter (fun v : Fin D → ZMod p ↦
        ∀ r ∈ ({i, j} : Finset (Fin t)),
          (W : ZMod p) * (∑ a : Fin D, (c r a : ZMod p) * v a) +
          (b : ZMod p) - (W : ZMod p) * (N : ZMod p) * (q r : ZMod p) = 0)).card =
        (Finset.univ : Finset (Rest → ZMod p)).card := by
      refine Finset.card_bij (fun v _ a ↦ v a.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ h12
        obtain ⟨h10, h11⟩ := (hcond_pair v₁).mp (Finset.mem_filter.mp hv₁).2
        obtain ⟨h20, h21⟩ := (hcond_pair v₂).mp (Finset.mem_filter.mp hv₂).2
        ext a
        by_cases h0 : a = a₀
        · subst h0; rw [h10, h20, h12]
        · by_cases h1 : a = a₁
          · subst h1; rw [h11, h21, h12]
          · exact congrFun h12 ⟨a, h0, h1⟩
      · intro rest _
        let v : Fin D → ZMod p := fun a ↦
          if h0 : a = a₀ then sol0 rest
          else if h1 : a = a₁ then sol1 rest
          else rest ⟨a, h0, h1⟩
        have hv_rest : (fun a : Rest ↦ v a.val) = rest := by
          ext a; simp [v, a.property.1, a.property.2]
        refine ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hcond_pair v).mpr ?_⟩, hv_rest⟩
        rw [hv_rest]
        exact ⟨by simp [v], by simp [v, ha01.symm]⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, hcard_Rest]
  have hDge2 : 2 ≤ D := by
    have : (({a₀, a₁} : Finset (Fin D)).card) ≤ (Finset.univ : Finset (Fin D)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair ha01, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  dsimp only
  rw [hcard_eq, Nat.cast_pow]
  have hpow : (p : ℝ) ^ D = (p : ℝ) ^ (D - 2) * (p : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hDge2]
  rw [hpow, ← div_div, div_self (pow_ne_zero _ hp_pos.ne'), one_div]

lemma localBetaPrime_le_inv_sq {D t L : ℕ} (c : Fin t → Fin D → ℤ) {W : ℕ} (b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hLp : 2 * L ^ 2 < p)
    {S : Finset (Fin t)} (hS : 2 ≤ S.card) :
    localBetaPrime c W b N q p S ≤ ((p : ℝ) ^ 2)⁻¹ := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hsub : ({i, j} : Finset (Fin t)) ⊆ S := by
    intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hi
    · rw [Finset.mem_singleton.mp hr]; exact hj
  calc localBetaPrime c W b N q p S
      ≤ localBetaPrime c W b N q p {i, j} := localBetaPrime_mono c W b N q p hsub
    _ = ((p : ℝ) ^ 2)⁻¹ := localBetaPrime_pair c b N q hp hpW (hlin i j hij) hcL hLp

/-- Global CRT product of local congruence densities over all prime divisors of `∏ i, d i * d' i`
for squarefree tuples `(d, d')`. -/
noncomputable def localBeta {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (d d' : Fin t → ℕ) : ℝ :=
  if (∀ i, Squarefree (d i) ∧ Squarefree (d' i)) then
    ∏ p ∈ (∏ i : Fin t, d i * d' i).primeFactors,
      localBetaPrime c W b N q p (Finset.univ.filter fun i : Fin t ↦ p ∣ d i ∨ p ∣ d' i)
  else 0

lemma localBeta_def {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ) (q : Fin t → ℤ)
    (d d' : Fin t → ℕ) :
    localBeta c W b N q d d' =
      if (∀ i, Squarefree (d i) ∧ Squarefree (d' i)) then
        ∏ p ∈ (∏ i : Fin t, d i * d' i).primeFactors,
          localBetaPrime c W b N q p (Finset.univ.filter fun i : Fin t ↦ p ∣ d i ∨ p ∣ d' i)
      else 0 := rfl

@[simp]
lemma localBeta_one {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ) (q : Fin t → ℤ) :
    localBeta c W b N q (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  simp [localBeta_def]

lemma localBeta_nonneg {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ) (q : Fin t → ℤ)
    (d d' : Fin t → ℕ) : 0 ≤ localBeta c W b N q d d' := by
  unfold localBeta
  split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ localBetaPrime_nonneg _ _ _ _ _ _ _
  · exact le_rfl

/-- Exact CRT congruence-count formula for squarefree moduli `d, d' : Fin t → ℕ` with common
multiple `M` divisible by every `d i` and `d' i`: the fraction of `v ∈ (ZMod M)^D` satisfying
`d i ∣ W * ψ_i(v) + b - W * N * q i` and `d' i ∣ W * ψ_i(v) + b - W * N * q i` for all `i`
equals `localBeta c W b N q d d'`. -/
theorem card_mod_congr_eq_localBeta {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (d d' : Fin t → ℕ) (hsq : ∀ i, Squarefree (d i) ∧ Squarefree (d' i))
    {M : ℕ} [NeZero M] (hM_sq : Squarefree M) (hM_dvd : ∀ i, d i ∣ M ∧ d' i ∣ M) :
    ((Finset.univ.filter (fun v : Fin D → ZMod M ↦
        ∀ i : Fin t,
          (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i) ∧
          (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((M : ℝ) ^ D) =
      localBeta c W b N q d d' := by
  -- Reformulate divisibility by `d i, d' i` via prime factors of `M`.
  have hiff : ∀ v : Fin D → ZMod M,
      (∀ i : Fin t,
        (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i) ∧
        (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i)) ↔
      (∀ p ∈ M.primeFactors, ∀ i : Fin t, (p ∣ d i ∨ p ∣ d' i) →
        (p : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i)) := by
    intro v
    constructor
    · intro hv p _ i hp
      rcases hp with hpd | hpd'
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (hv i).1
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr hpd') (hv i).2
    · intro hp i
      have hsub_dvd : ∀ m : ℕ, Squarefree m → m ∣ M →
          (∀ p ∈ M.primeFactors, p ∣ m →
            (p : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i)) →
          (m : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i) := by
        intro m hm hmM hpm
        rw [← Nat.prod_primeFactors_of_squarefree hm, Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime ?_ fun p hpmem ↦ ?_
        · intro p₁ hp₁ p₂ hp₂ h12
          have hcop_nat : Nat.Coprime p₁ p₂ :=
            (Nat.prime_of_mem_primeFactors hp₁).coprime_iff_not_dvd.mpr fun h ↦
              h12 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp₁)
                (Nat.prime_of_mem_primeFactors hp₂)).mp h)
          exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop_nat)
        · have hp_prime := Nat.prime_of_mem_primeFactors hpmem
          have hpdvd := Nat.dvd_of_mem_primeFactors hpmem
          exact hpm p (Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpdvd hmM, hM_sq.ne_zero⟩)
            hpdvd
      exact ⟨hsub_dvd (d i) (hsq i).1 (hM_dvd i).1 fun p hpM hpd ↦ hp p hpM i (Or.inl hpd),
        hsub_dvd (d' i) (hsq i).2 (hM_dvd i).2 fun p hpM hpd' ↦ hp p hpM i (Or.inr hpd')⟩
  have hcast_eq : ∀ (m : ℕ) [NeZero m] (v : Fin D → ZMod m)
      (r : ℕ) [NeZero r] (hr : r ∣ m) (i : Fin t),
      ((r : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i)) ↔
      ((W : ZMod r) * (∑ a : Fin D, (c i a : ZMod r) * ZMod.castHom hr (ZMod r) (v a)) +
        (b : ZMod r) - (W : ZMod r) * (N : ZMod r) * (q i : ZMod r) = 0) := by
    intro m _ v r _ hr i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hval : ∀ a : Fin D, ((v a).val : ZMod r) = ZMod.castHom hr (ZMod r) (v a) := by
      intro a
      rw [← map_natCast (ZMod.castHom hr (ZMod r)), ZMod.natCast_zmod_val]
    simp_rw [hval]
  -- Prove the prime-factor CRT product identity by induction on `P`.
  have hcrt : ∀ (P : Finset ℕ) (hPr : ∀ p ∈ P, p.Prime) (M' : ℕ) [NeZero M'],
      M' = ∏ p ∈ P, p →
      ((Finset.univ.filter (fun v : Fin D → ZMod M' ↦
          ∀ p ∈ P, ∀ i : Fin t, (p ∣ d i ∨ p ∣ d' i) →
            (p : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((M' : ℝ) ^ D) =
        ∏ p ∈ P, localBetaPrime c W b N q p
          (Finset.univ.filter fun i : Fin t ↦ p ∣ d i ∨ p ∣ d' i) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _ M' _ hM'
      rw [Finset.prod_empty] at hM'
      subst hM'
      simp
    | @insert p s hps ih =>
      intro hPr M' _ hM'
      have hp : p.Prime := hPr p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hPr q (Finset.mem_insert_of_mem hq)
      set Ms : ℕ := ∏ q ∈ s, q
      have hMs_pos : 0 < Ms := Finset.prod_pos fun q hq ↦ (hs q hq).pos
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero Ms := ⟨hMs_pos.ne'⟩
      have hcop : Nat.Coprime p Ms := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hqp : p ≠ q := fun h ↦ hps (h ▸ hq)
        exact (hp.coprime_iff_not_dvd).mpr fun hd ↦
          hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd)
      have hM_eq : M' = p * Ms := hM'.trans (Finset.prod_insert hps)
      subst hM_eq
      let eCR : (Fin D → ZMod (p * Ms)) ≃ (Fin D → ZMod p) × (Fin D → ZMod Ms) :=
        { toFun := fun v ↦ (fun a ↦ (ZMod.chineseRemainder hcop (v a)).1,
            fun a ↦ (ZMod.chineseRemainder hcop (v a)).2)
          invFun := fun u a ↦ (ZMod.chineseRemainder hcop).symm (u.1 a, u.2 a)
          left_inv := fun v ↦ by ext a; simp
          right_inv := fun u ↦ by refine Prod.ext ?_ ?_ <;> ext a <;> simp }
      have hcard_mul :
          (Finset.univ.filter (fun v : Fin D → ZMod (p * Ms) ↦
            ∀ r ∈ insert p s, ∀ i : Fin t, (r ∣ d i ∨ r ∣ d' i) →
              (r : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
                (W : ℤ) * (N : ℤ) * q i))).card =
          (Finset.univ.filter (fun v : Fin D → ZMod p ↦
            ∀ i ∈ Finset.univ.filter (fun i : Fin t ↦ p ∣ d i ∨ p ∣ d' i),
              (W : ZMod p) * (∑ a : Fin D, (c i a : ZMod p) * v a) + (b : ZMod p) -
                (W : ZMod p) * (N : ZMod p) * (q i : ZMod p) = 0)).card *
          (Finset.univ.filter (fun v : Fin D → ZMod Ms ↦
            ∀ r ∈ s, ∀ i : Fin t, (r ∣ d i ∨ r ∣ d' i) →
              (r : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
                (W : ℤ) * (N : ℤ) * q i))).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun v _ ↦ eCR v) ?_ (fun _ _ _ _ h ↦ eCR.injective h) ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro i hi
            have h1 := hv' p (Finset.mem_insert_self p s) i (Finset.mem_filter.mp hi).2
            rw [hcast_eq (p * Ms) v p (dvd_mul_right p Ms) i] at h1
            simpa [eCR, ZMod.chineseRemainder] using h1
          · intro r hr i hri
            have : NeZero r := ⟨(hs r hr).ne_zero⟩
            have h1 := hv' r (Finset.mem_insert_of_mem hr) i hri
            have hrMs : r ∣ Ms := Finset.dvd_prod_of_mem _ hr
            have hrpMs : r ∣ p * Ms := dvd_mul_of_dvd_right hrMs p
            rw [hcast_eq (p * Ms) v r hrpMs i] at h1
            rw [hcast_eq Ms (eCR v).2 r hrMs i]
            have hcomp : ∀ a : Fin D,
                ZMod.castHom hrMs (ZMod r) ((eCR v).2 a) = ZMod.castHom hrpMs (ZMod r) (v a) := by
              intro a
              have h2 : (eCR v).2 a = ZMod.castHom (dvd_mul_left Ms p) (ZMod Ms) (v a) := by
                simp [eCR, ZMod.chineseRemainder]
              rw [h2, ← RingHom.comp_apply, ZMod.castHom_comp]
            simpa [hcomp] using h1
        · intro u hu
          obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
          refine ⟨eCR.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            eCR.apply_symm_apply u⟩
          intro r hr i hri
          rcases Finset.mem_insert.mp hr with hrp | hrs
          · rw [hrp] at hri ⊢
            rw [hcast_eq (p * Ms) (eCR.symm u) p (dvd_mul_right p Ms) i]
            have h1 := (Finset.mem_filter.mp hu1).2 i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩)
            have hcomp : ∀ a : Fin D,
                ZMod.castHom (dvd_mul_right p Ms) (ZMod p) (eCR.symm u a) = u.1 a := by
              intro a
              have := congrArg Prod.fst
                ((ZMod.chineseRemainder hcop).apply_symm_apply (u.1 a, u.2 a))
              simpa [eCR, ZMod.chineseRemainder] using this
            simpa [hcomp] using h1
          · have : NeZero r := ⟨(hs r hrs).ne_zero⟩
            have hrMs : r ∣ Ms := Finset.dvd_prod_of_mem _ hrs
            have hrpMs : r ∣ p * Ms := dvd_mul_of_dvd_right hrMs p
            rw [hcast_eq (p * Ms) (eCR.symm u) r hrpMs i]
            have h1 := (Finset.mem_filter.mp hu2).2 r hrs i hri
            rw [hcast_eq Ms u.2 r hrMs i] at h1
            have hcomp : ∀ a : Fin D,
                ZMod.castHom hrpMs (ZMod r) (eCR.symm u a) =
                  ZMod.castHom hrMs (ZMod r) (u.2 a) := by
              intro a
              have h2 : ZMod.castHom (dvd_mul_left Ms p) (ZMod Ms) (eCR.symm u a) = u.2 a := by
                have := congrArg Prod.snd
                  ((ZMod.chineseRemainder hcop).apply_symm_apply (u.1 a, u.2 a))
                simpa [eCR, ZMod.chineseRemainder] using this
              rw [← h2, ← RingHom.comp_apply, ZMod.castHom_comp]
            simpa [hcomp] using h1
      rw [hcard_mul, Nat.cast_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm,
        Finset.prod_insert hps]
      congr 1
      · unfold localBetaPrime; rw [dite_eq_right hp.ne_zero]
      · exact ih hs Ms rfl
  -- Connect `M` to `∏ p ∈ M.primeFactors, p` and drop primes not dividing any `d i` or `d' i`.
  have hM_prod : M = ∏ p ∈ M.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hM_sq).symm
  have hstep1 := hcrt M.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) M hM_prod
  have hfilt : (Finset.univ.filter (fun v : Fin D → ZMod M ↦
      ∀ i : Fin t,
        (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i) ∧
        (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i))) =
    (Finset.univ.filter (fun v : Fin D → ZMod M ↦
      ∀ p ∈ M.primeFactors, ∀ i : Fin t, (p ∣ d i ∨ p ∣ d' i) →
        (p : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((v a).val : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff v
  rw [hfilt, hstep1]
  unfold localBeta
  rw [ite_eq_left hsq]
  have hsub_pf : (∏ i : Fin t, d i * d' i).primeFactors ⊆ M.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdvd
    have hpM : p ∣ M := by
      rcases hpr.dvd_mul.mp hi with h1 | h2
      · exact dvd_trans h1 (hM_dvd i).1
      · exact dvd_trans h2 (hM_dvd i).2
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpM, hM_sq.ne_zero⟩
  symm
  refine Finset.prod_subset hsub_pf fun p hpM hpnot ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hpM
  have hempty : Finset.univ.filter (fun i : Fin t ↦ p ∣ d i ∨ p ∣ d' i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    apply hpnot
    have hprod_ne : (∏ j : Fin t, d j * d' j) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ mul_pos (Nat.pos_of_ne_zero (hsq j).1.ne_zero)
        (Nat.pos_of_ne_zero (hsq j).2.ne_zero)).ne'
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hprod_ne⟩
    have hpi : p ∣ d i * d' i := by
      rcases hi with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right h2 _
    exact dvd_trans hpi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [hempty, localBetaPrime_empty c W b N q hpr.ne_zero]

/-! ### Section 2: Euler Product Expansion and Uniform Zeta-Ratio Approximation -/

/-- Local Euler factor at prime `p` for the multivariate Goldston–Yıldırım Dirichlet series. -/
noncomputable def localEulerFactor {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (z z' : Fin t → ℂ) : ℂ :=
  ∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
    (localBetaPrime c W b N q p
      (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) : ℂ) *
      ∏ i : Fin t, (if e i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
        (if e' i = 1 then -((p : ℂ) ^ (-z' i)) else 1)

lemma localEulerFactor_def {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (p : ℕ) (z z' : Fin t → ℂ) :
    localEulerFactor c W b N q p z z' =
      ∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
        (localBetaPrime c W b N q p
          (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) : ℂ) *
          ∏ i : Fin t, (if e i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
            (if e' i = 1 then -((p : ℂ) ^ (-z' i)) else 1) := rfl

@[simp]
lemma localEulerFactor_zero {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) :
    localEulerFactor c W b N q 0 z z' = 0 := by
  simp [localEulerFactor_def]

lemma localEulerFactor_of_dvd_W {D t : ℕ} (c : Fin t → Fin D → ℤ) {W b : ℕ} (N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : p ∣ W) (hbW : Nat.Coprime b W)
    (z z' : Fin t → ℂ) : localEulerFactor c W b N q p z z' = 1 := by
  rw [localEulerFactor_def]
  rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
  · rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
    · simp [localBetaPrime_empty c W b N q hp.ne_zero]
    · intro e' _ he'
      have hne : (Finset.univ.filter fun i : Fin t ↦ (0 : Fin 2) = 1 ∨ e' i = 1).Nonempty := by
        have h : ∃ i, e' i ≠ 0 := by
          by_contra hall; push Not at hall; exact he' (funext hall)
        obtain ⟨i, hi⟩ := h
        have hi1 : e' i = 1 := Fin.ext (by
          have := (e' i).isLt
          have : (e' i).val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          omega)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hi1⟩⟩
      rw [localBetaPrime_of_dvd_W c N q hp hpW hbW hne]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro e _ he
    refine Finset.sum_eq_zero fun e' _ ↦ ?_
    have hne : (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1).Nonempty := by
      have h : ∃ i, e i ≠ 0 := by
        by_contra hall; push Not at hall; exact he (funext hall)
      obtain ⟨i, hi⟩ := h
      have hi1 : e i = 1 := Fin.ext (by
        have := (e i).isLt
        have : (e i).val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        omega)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hi1⟩⟩
    simp [localBetaPrime_of_dvd_W c N q hp hpW hbW hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Single term of the multivariate sieve Dirichlet series indexed by `(d, d')`. -/
noncomputable def sieveDirichletTerm {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) (dd : (Fin t → ℕ) × (Fin t → ℕ)) : ℂ :=
  (localBeta c W b N q dd.1 dd.2 : ℂ) *
    ∏ i : Fin t, ((ArithmeticFunction.moebius (dd.1 i) : ℂ) * (dd.1 i : ℂ) ^ (-z i)) *
      ((ArithmeticFunction.moebius (dd.2 i) : ℂ) * (dd.2 i : ℂ) ^ (-z' i))

lemma sieveDirichletTerm_def {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) (dd : (Fin t → ℕ) × (Fin t → ℕ)) :
    sieveDirichletTerm c W b N q z z' dd =
      (localBeta c W b N q dd.1 dd.2 : ℂ) *
        ∏ i : Fin t, ((ArithmeticFunction.moebius (dd.1 i) : ℂ) * (dd.1 i : ℂ) ^ (-z i)) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℂ) * (dd.2 i : ℂ) ^ (-z' i)) := rfl

@[simp]
lemma sieveDirichletTerm_one {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) :
    sieveDirichletTerm c W b N q z z' (fun _ ↦ 1, fun _ ↦ 1) = 1 := by
  simp [sieveDirichletTerm_def]

lemma sieveDirichletTerm_of_not_squarefree {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) {dd : (Fin t → ℕ) × (Fin t → ℕ)}
    (h : ¬ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)) :
    sieveDirichletTerm c W b N q z z' dd = 0 := by
  simp [sieveDirichletTerm_def, localBeta_def, h]

/-- The multivariate sieve Dirichlet series `G_q(z, z')`. -/
noncomputable def sieveDirichletSum {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) : ℂ :=
  ∑' dd : (Fin t → ℕ) × (Fin t → ℕ), sieveDirichletTerm c W b N q z z' dd

lemma sieveDirichletSum_def {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (z z' : Fin t → ℂ) :
    sieveDirichletSum c W b N q z z' =
      ∑' dd : (Fin t → ℕ) × (Fin t → ℕ), sieveDirichletTerm c W b N q z z' dd := rfl

/-! #### Squarefree finite-support Euler product expansion -/

/-- The finset of all squarefree products of primes drawn from `P`. -/
def sqfreeProdFinset (P : Finset ℕ) : Finset ℕ :=
  P.powerset.image fun S ↦ ∏ p ∈ S, p

lemma sqfreeProdFinset_def (P : Finset ℕ) :
    sqfreeProdFinset P = P.powerset.image fun S ↦ ∏ p ∈ S, p := rfl

/-- The finset of all pairs of `t`-tuples of squarefree numbers supported on `P`. -/
def sqfreePairFinset (P : Finset ℕ) (t : ℕ) :
    Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
  (Fintype.piFinset fun _ : Fin t ↦ sqfreeProdFinset P) ×ˢ
    (Fintype.piFinset fun _ : Fin t ↦ sqfreeProdFinset P)

lemma sqfreePairFinset_def (P : Finset ℕ) (t : ℕ) :
    sqfreePairFinset P t =
      (Fintype.piFinset fun _ : Fin t ↦ sqfreeProdFinset P) ×ˢ
        (Fintype.piFinset fun _ : Fin t ↦ sqfreeProdFinset P) := rfl

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp]
  · intro hqS
    refine ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, ?_⟩
    exact (Finset.prod_pos fun p hp ↦ (hS p hp).pos).ne'

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
      exact hp.coprime_iff_not_dvd.mpr fun hd ↦
        hne ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma mem_sqfreeProdFinset_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ} :
    n ∈ sqfreeProdFinset P ↔ Squarefree n ∧ n.primeFactors ⊆ P := by
  unfold sqfreeProdFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨S, hSP, rfl⟩
    have hSP' : S ⊆ P := Finset.mem_powerset.mp hSP
    have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hSP' hp)
    exact ⟨squarefree_prod_primes hS, by rw [primeFactors_prod_primes hS]; exact hSP'⟩
  · rintro ⟨hsq, hsub⟩
    exact ⟨n.primeFactors, Finset.mem_powerset.mpr hsub,
      Nat.prod_primeFactors_of_squarefree hsq⟩

lemma mem_sqfreePairFinset_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {t : ℕ}
    {dd : (Fin t → ℕ) × (Fin t → ℕ)} :
    dd ∈ sqfreePairFinset P t ↔
      (∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)) ∧
      (∀ i, (dd.1 i).primeFactors ⊆ P ∧ (dd.2 i).primeFactors ⊆ P) := by
  unfold sqfreePairFinset
  simp only [Finset.mem_product, Fintype.mem_piFinset, mem_sqfreeProdFinset_iff hP]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ ⟨(h1 i).1, (h2 i).1⟩, fun i ↦ ⟨(h1 i).2, (h2 i).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ ⟨(h1 i).1, (h2 i).1⟩, fun i ↦ ⟨(h1 i).2, (h2 i).2⟩⟩

private lemma not_dvd_of_primeFactors_subset {p n : ℕ} {s : Finset ℕ} (hps : p ∉ s)
    (hp : p.Prime) (hn : n ≠ 0) (hsub : n.primeFactors ⊆ s) : ¬ p ∣ n := by
  intro hdvd
  exact hps (hsub (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩))

private lemma sum_sqfreePairFinset_insert {α : Type*} [AddCommMonoid α] {t : ℕ}
    {p : ℕ} {s : Finset ℕ} (hps : p ∉ s) (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime)
    (f : (Fin t → ℕ) × (Fin t → ℕ) → α) :
    ∑ dd ∈ sqfreePairFinset (insert p s) t, f dd =
      ∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
        ∑ dd ∈ sqfreePairFinset s t,
          f (fun i ↦ (if e i = 1 then p else 1) * dd.1 i,
             fun i ↦ (if e' i = 1 then p else 1) * dd.2 i) := by
  have hP : ∀ q ∈ insert p s, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hp
    · exact hs q hqs
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun x _ ↦ (fun i ↦ (if x.1.1 i = 1 then p else 1) * x.2.1 i,
      fun i ↦ (if x.1.2 i = 1 then p else 1) * x.2.2 i))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    have hx2 : x.2 ∈ sqfreePairFinset s t := (Finset.mem_product.mp hx).2
    obtain ⟨hsq, hsub⟩ := (mem_sqfreePairFinset_iff hs).mp hx2
    rw [mem_sqfreePairFinset_iff hP]
    have hstep : ∀ (b : Fin 2) (n : ℕ), Squarefree n → n.primeFactors ⊆ s →
        Squarefree ((if b = 1 then p else 1) * n) ∧
        ((if b = 1 then p else 1) * n).primeFactors ⊆ insert p s := by
      intro b n hnsq hnsub
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte]
        have hndvd : ¬ p ∣ n := not_dvd_of_primeFactors_subset hps hp hnsq.ne_zero hnsub
        have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
        refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hnsq⟩, ?_⟩
        rw [Nat.primeFactors_mul hp.ne_zero hnsq.ne_zero, hp.primeFactors]
        intro q hq
        rcases Finset.mem_union.mp hq with hqp | hqn
        · rw [Finset.mem_singleton.mp hqp]; exact Finset.mem_insert_self p s
        · exact Finset.mem_insert_of_mem (hnsub hqn)
      · simp only [hb, ↓reduceIte, one_mul]
        exact ⟨hnsq, Finset.Subset.trans hnsub (Finset.subset_insert p s)⟩
    exact ⟨fun i ↦ ⟨(hstep (x.1.1 i) (x.2.1 i) (hsq i).1 (hsub i).1).1,
        (hstep (x.1.2 i) (x.2.2 i) (hsq i).2 (hsub i).2).1⟩,
      fun i ↦ ⟨(hstep (x.1.1 i) (x.2.1 i) (hsq i).1 (hsub i).1).2,
        (hstep (x.1.2 i) (x.2.2 i) (hsq i).2 (hsub i).2).2⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁2 := (mem_sqfreePairFinset_iff hs).mp (Finset.mem_product.mp hx₁).2
    have hx₂2 := (mem_sqfreePairFinset_iff hs).mp (Finset.mem_product.mp hx₂).2
    have hrec : ∀ (b₁ b₂ : Fin 2) (n₁ n₂ : ℕ), Squarefree n₁ →
        n₁.primeFactors ⊆ s → Squarefree n₂ → n₂.primeFactors ⊆ s →
        (if b₁ = 1 then p else 1) * n₁ = (if b₂ = 1 then p else 1) * n₂ →
        b₁ = b₂ ∧ n₁ = n₂ := by
      intro b₁ b₂ n₁ n₂ hsq1 hsub1 hsq2 hsub2 hm
      have hnd1 := not_dvd_of_primeFactors_subset hps hp hsq1.ne_zero hsub1
      have hnd2 := not_dvd_of_primeFactors_subset hps hp hsq2.ne_zero hsub2
      have hiff : b₁ = 1 ↔ b₂ = 1 := by
        have h1 : p ∣ (if b₁ = 1 then p else 1) * n₁ ↔ b₁ = 1 := by
          by_cases h : b₁ = 1 <;> simp [h, hnd1]
        have h2 : p ∣ (if b₂ = 1 then p else 1) * n₂ ↔ b₂ = 1 := by
          by_cases h : b₂ = 1 <;> simp [h, hnd2]
        rw [← h1, ← h2, hm]
      have hb : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
      subst hb
      refine ⟨rfl, ?_⟩
      by_cases h : b₁ = 1
      · simp only [h, ↓reduceIte] at hm; exact Nat.eq_of_mul_eq_mul_left hp.pos hm
      · simp only [h, ↓reduceIte, one_mul] at hm; exact hm
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have h1i : ∀ i, x₁.1.1 i = x₂.1.1 i ∧ x₁.2.1 i = x₂.2.1 i := fun i ↦
      hrec _ _ _ _ (hx₁2.1 i).1 (hx₁2.2 i).1 (hx₂2.1 i).1 (hx₂2.2 i).1 (congrFun h1 i)
    have h2i : ∀ i, x₁.1.2 i = x₂.1.2 i ∧ x₁.2.2 i = x₂.2.2 i := fun i ↦
      hrec _ _ _ _ (hx₁2.1 i).2 (hx₁2.2 i).2 (hx₂2.1 i).2 (hx₂2.2 i).2 (congrFun h2 i)
    refine Prod.ext (Prod.ext (funext fun i ↦ (h1i i).1) (funext fun i ↦ (h2i i).1))
      (Prod.ext (funext fun i ↦ (h1i i).2) (funext fun i ↦ (h2i i).2))
  · intro dd hdd
    obtain ⟨hsq, hsub⟩ := (mem_sqfreePairFinset_iff hP).mp hdd
    let e : Fin t → Fin 2 := fun i ↦ if p ∣ dd.1 i then 1 else 0
    let e' : Fin t → Fin 2 := fun i ↦ if p ∣ dd.2 i then 1 else 0
    let d₀ : Fin t → ℕ := fun i ↦ if p ∣ dd.1 i then dd.1 i / p else dd.1 i
    let d'₀ : Fin t → ℕ := fun i ↦ if p ∣ dd.2 i then dd.2 i / p else dd.2 i
    have hdecomp : ∀ n : ℕ, Squarefree n → n.primeFactors ⊆ insert p s →
        ((if (if p ∣ n then (1 : Fin 2) else 0) = 1 then p else 1) *
          (if p ∣ n then n / p else n) = n) ∧
        Squarefree (if p ∣ n then n / p else n) ∧
        (if p ∣ n then n / p else n).primeFactors ⊆ s := by
      intro n hnsq hnsub
      by_cases hpn : p ∣ n
      · simp only [hpn, ↓reduceIte]
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
        have hsq_q : Squarefree (n / p) := by
          rw [← hmul] at hnsq; exact hnsq.of_mul_right
        have hnd : ¬ p ∣ n / p := by
          intro h; apply hp.not_isUnit
          have hpp : p * p ∣ n := by rw [← hmul]; exact mul_dvd_mul_left p h
          exact hnsq p hpp
        refine ⟨hmul, hsq_q, fun q hq ↦ ?_⟩
        have hq_in : q ∈ n.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hnsq.ne_zero⟩
          exact dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpn)
        rcases Finset.mem_insert.mp (hnsub hq_in) with rfl | hqs
        · exact (hnd (Nat.dvd_of_mem_primeFactors hq)).elim
        · exact hqs
      · simp only [hpn, ↓reduceIte, zero_ne_one]
        refine ⟨one_mul n, hnsq, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.mp (hnsub hq) with rfl | hqs
        · exact (hpn (Nat.dvd_of_mem_primeFactors hq)).elim
        · exact hqs
    refine ⟨((e, e'), (d₀, d'₀)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_sqfreePairFinset_iff hs]
      exact ⟨fun i ↦ ⟨(hdecomp (dd.1 i) (hsq i).1 (hsub i).1).2.1,
          (hdecomp (dd.2 i) (hsq i).2 (hsub i).2).2.1⟩,
        fun i ↦ ⟨(hdecomp (dd.1 i) (hsq i).1 (hsub i).1).2.2,
          (hdecomp (dd.2 i) (hsq i).2 (hsub i).2).2.2⟩⟩
    · exact Prod.ext (funext fun i ↦ (hdecomp (dd.1 i) (hsq i).1 (hsub i).1).1)
        (funext fun i ↦ (hdecomp (dd.2 i) (hsq i).2 (hsub i).2).1)

private lemma localBeta_mul_prime {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} {s : Finset ℕ} (hps : p ∉ s) (hp : p.Prime)
    (hs : ∀ r ∈ s, r.Prime) (e e' : Fin t → Fin 2) {d₀ d'₀ : Fin t → ℕ}
    (hdd : (d₀, d'₀) ∈ sqfreePairFinset s t) :
    localBeta c W b N q
        (fun i ↦ (if e i = 1 then p else 1) * d₀ i)
        (fun i ↦ (if e' i = 1 then p else 1) * d'₀ i) =
      localBetaPrime c W b N q p (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
        localBeta c W b N q d₀ d'₀ := by
  obtain ⟨hsq0, hsub0⟩ := (mem_sqfreePairFinset_iff hs).mp hdd
  set d : Fin t → ℕ := fun i ↦ (if e i = 1 then p else 1) * d₀ i
  set d' : Fin t → ℕ := fun i ↦ (if e' i = 1 then p else 1) * d'₀ i
  have hsq : ∀ i, Squarefree (d i) ∧ Squarefree (d' i) := by
    intro i
    have h1 : ∀ (u : Fin 2) (n : ℕ), Squarefree n → n.primeFactors ⊆ s →
        Squarefree ((if u = 1 then p else 1) * n) := by
      intro u n hnsq hnsub
      by_cases hu : u = 1
      · simp only [hu, ↓reduceIte]
        have hnd := not_dvd_of_primeFactors_subset hps hp hnsq.ne_zero hnsub
        exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnd)).mpr ⟨hp.squarefree, hnsq⟩
      · simp only [hu, ↓reduceIte, one_mul]; exact hnsq
    exact ⟨h1 _ _ (hsq0 i).1 (hsub0 i).1, h1 _ _ (hsq0 i).2 (hsub0 i).2⟩
  have hp_not_dvd_0 : ∀ i, ¬ p ∣ d₀ i ∧ ¬ p ∣ d'₀ i := fun i ↦
    ⟨not_dvd_of_primeFactors_subset hps hp (hsq0 i).1.ne_zero (hsub0 i).1,
     not_dvd_of_primeFactors_subset hps hp (hsq0 i).2.ne_zero (hsub0 i).2⟩
  have hprod0_ne : (∏ i : Fin t, d₀ i * d'₀ i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ mul_pos (Nat.pos_of_ne_zero (hsq0 i).1.ne_zero)
      (Nat.pos_of_ne_zero (hsq0 i).2.ne_zero)).ne'
  have hprod_ne : (∏ i : Fin t, d i * d' i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ mul_pos (Nat.pos_of_ne_zero (hsq i).1.ne_zero)
      (Nat.pos_of_ne_zero (hsq i).2.ne_zero)).ne'
  have hp_not_mem0 : p ∉ (∏ i : Fin t, d₀ i * d'₀ i).primeFactors := by
    intro hm
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hm)
    rcases hp.dvd_mul.mp hi with h1 | h2
    · exact (hp_not_dvd_0 i).1 h1
    · exact (hp_not_dvd_0 i).2 h2
  have hdiv_other : ∀ {r : ℕ}, r.Prime → r ≠ p → ∀ i,
      (r ∣ d i ∨ r ∣ d' i) ↔ (r ∣ d₀ i ∨ r ∣ d'₀ i) := by
    intro r hr hrp i
    have h1 : ∀ (u : Fin 2) (n : ℕ), r ∣ (if u = 1 then p else 1) * n ↔ r ∣ n := by
      intro u n
      by_cases hu : u = 1
      · simp only [hu, ↓reduceIte, hr.dvd_mul]
        have : ¬ r ∣ p := fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
        simp [this]
      · simp [hu]
    exact or_congr (h1 _ _) (h1 _ _)
  have hdiv_p : ∀ i, (p ∣ d i ∨ p ∣ d' i) ↔ (e i = 1 ∨ e' i = 1) := by
    intro i
    have h1 : ∀ (u : Fin 2) (n : ℕ), ¬ p ∣ n →
        (p ∣ (if u = 1 then p else 1) * n ↔ u = 1) := by
      intro u n hnd
      by_cases hu : u = 1
      · simp [hu]
      · simp [hu, hnd]
    exact or_congr (h1 _ _ (hp_not_dvd_0 i).1) (h1 _ _ (hp_not_dvd_0 i).2)
  change localBeta c W b N q d d' = _
  rw [localBeta_def, localBeta_def, ite_eq_left_of_eq_true _ _ (eq_true hsq),
    ite_eq_left_of_eq_true _ _ (eq_true hsq0)]
  by_cases hne : ∃ i, e i = 1 ∨ e' i = 1
  · have hpf : (∏ i : Fin t, d i * d' i).primeFactors =
        insert p (∏ i : Fin t, d₀ i * d'₀ i).primeFactors := by
      ext r
      simp only [Finset.mem_insert, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        by_cases hrp : r = p
        · exact Or.inl hrp
        · right
          refine ⟨hr, ?_, hprod0_ne⟩
          obtain ⟨i, _, hi⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
          have hri : r ∣ d₀ i ∨ r ∣ d'₀ i := (hdiv_other hr hrp i).mp (hr.dvd_mul.mp hi)
          have hrm : r ∣ d₀ i * d'₀ i := by
            rcases hri with h1 | h2
            · exact dvd_mul_of_dvd_left h1 _
            · exact dvd_mul_of_dvd_right h2 _
          exact dvd_trans hrm (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      · rintro (hrp | ⟨hr, hdvd, _⟩)
        · rw [hrp]
          obtain ⟨i, hi⟩ := hne
          refine ⟨hp, ?_, hprod_ne⟩
          have hpi : p ∣ d i * d' i := by
            rcases (hdiv_p i).mpr hi with h1 | h2
            · exact dvd_mul_of_dvd_left h1 _
            · exact dvd_mul_of_dvd_right h2 _
          exact dvd_trans hpi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        · refine ⟨hr, ?_, hprod_ne⟩
          obtain ⟨i, _, hi⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
          have hrp : r ≠ p := fun h ↦ hp_not_mem0
            (Nat.mem_primeFactors.mpr ⟨hp, h ▸ hdvd, hprod0_ne⟩)
          have hri : r ∣ d i ∨ r ∣ d' i := (hdiv_other hr hrp i).mpr (hr.dvd_mul.mp hi)
          have hrm : r ∣ d i * d' i := by
            rcases hri with h1 | h2
            · exact dvd_mul_of_dvd_left h1 _
            · exact dvd_mul_of_dvd_right h2 _
          exact dvd_trans hrm (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [hpf, Finset.prod_insert hp_not_mem0]
    congr 1
    · congr 1; ext i; simp [hdiv_p]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrp : r ≠ p := fun h ↦ hp_not_mem0 (h ▸ hr)
      congr 1; ext i
      simp [hdiv_other (Nat.prime_of_mem_primeFactors hr) hrp]
  · push Not at hne
    have hd_eq : d = d₀ := funext fun i ↦ by simp [d, (hne i).1]
    have hd'_eq : d' = d'₀ := funext fun i ↦ by simp [d', (hne i).2]
    have hempty : (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases h with h1 | h2
      · exact (hne i).1 h1
      · exact (hne i).2 h2
    rw [hempty, localBetaPrime_empty c W b N q hp.ne_zero, one_mul, hd_eq, hd'_eq]

/-- Finite Euler product expansion of `sieveDirichletTerm` over squarefree tuples supported on
primes in `P`. -/
theorem sum_sqfree_eq_prod_localEulerFactor {D t : ℕ} (c : Fin t → Fin D → ℤ)
    (W b N : ℕ) (q : Fin t → ℤ) (z z' : Fin t → ℂ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ dd ∈ sqfreePairFinset P t, sieveDirichletTerm c W b N q z z' dd =
      ∏ p ∈ P, localEulerFactor c W b N q p z z' := by
  induction P using Finset.induction_on with
  | empty =>
    have h1 : sqfreeProdFinset ∅ = {1} := by simp [sqfreeProdFinset]
    have h2 : sqfreePairFinset ∅ t = {(fun _ ↦ 1, fun _ ↦ 1)} := by
      ext ⟨d, d'⟩
      simp [sqfreePairFinset, h1, funext_iff]
    rw [h2, Finset.sum_singleton, Finset.prod_empty, sieveDirichletTerm_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    rw [sum_sqfreePairFinset_insert hps hp hs, Finset.prod_insert hps, ← ih hs]
    rw [localEulerFactor_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dd hdd ↦ ?_
    obtain ⟨hsq0, hsub0⟩ := (mem_sqfreePairFinset_iff hs).mp hdd
    rw [sieveDirichletTerm_def, sieveDirichletTerm_def]
    rw [localBeta_mul_prime c W b N q hps hp hs e e' hdd, Complex.ofReal_mul]
    have hfac : ∀ (u : Fin 2) (n : ℕ) (w : ℂ), Squarefree n → n.primeFactors ⊆ s →
        (ArithmeticFunction.moebius ((if u = 1 then p else 1) * n) : ℂ) *
          (((if u = 1 then p else 1) * n : ℕ) : ℂ) ^ (-w) =
        (if u = 1 then -((p : ℂ) ^ (-w)) else 1) *
          ((ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-w)) := by
      intro u n w hnsq hnsub
      by_cases hu : u = 1
      · simp only [hu, ↓reduceIte]
        have hnd := not_dvd_of_primeFactors_subset hps hp hnsq.ne_zero hnsub
        have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hnd
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast
        have hcpow : ((p : ℂ) * (n : ℂ)) ^ (-w) = (p : ℂ) ^ (-w) * (n : ℂ) ^ (-w) := by
          simpa using Complex.ofReal_mul_cpow (Nat.cast_nonneg p) (n : ℂ) (-w)
        rw [hcpow]; ring
      · simp [hu]
    have hprod_eq :
        ∏ i : Fin t,
          ((ArithmeticFunction.moebius ((if e i = 1 then p else 1) * dd.1 i) : ℂ) *
            (((if e i = 1 then p else 1) * dd.1 i : ℕ) : ℂ) ^ (-z i)) *
          ((ArithmeticFunction.moebius ((if e' i = 1 then p else 1) * dd.2 i) : ℂ) *
            (((if e' i = 1 then p else 1) * dd.2 i : ℕ) : ℂ) ^ (-z' i)) =
        (∏ i : Fin t, (if e i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
          (if e' i = 1 then -((p : ℂ) ^ (-z' i)) else 1)) *
        (∏ i : Fin t, ((ArithmeticFunction.moebius (dd.1 i) : ℂ) * (dd.1 i : ℂ) ^ (-z i)) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℂ) * (dd.2 i : ℂ) ^ (-z' i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hfac _ _ _ (hsq0 i).1 (hsub0 i).1, hfac _ _ _ (hsq0 i).2 (hsub0 i).2]
      ring
    rw [hprod_eq]; ring

private lemma norm_sieveDirichletTerm_of_squarefree {D t : ℕ} (c : Fin t → Fin D → ℤ)
    (W b N : ℕ) (q : Fin t → ℤ) (z z' : Fin t → ℂ)
    {dd : (Fin t → ℕ) × (Fin t → ℕ)}
    (hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)) :
    ‖sieveDirichletTerm c W b N q z z' dd‖ =
      localBeta c W b N q dd.1 dd.2 *
        ∏ i : Fin t, (dd.1 i : ℝ) ^ (-(z i).re) * (dd.2 i : ℝ) ^ (-(z' i).re) := by
  rw [sieveDirichletTerm_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (localBeta_nonneg _ _ _ _ _ _ _), norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : ∀ (n : ℕ) (w : ℂ), Squarefree n →
      ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-w.re) := by
    intro n w hnsq
    rw [norm_mul, ArithmeticFunction.moebius_apply_of_squarefree hnsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnsq.ne_zero)
    simpa [Complex.neg_re] using Complex.norm_cpow_eq_rpow_re_of_pos hnpos (-w)
  rw [norm_mul, h1 _ _ (hsq i).1, h1 _ _ (hsq i).2]

/-- Finite Euler product expansion of the absolute-value sum `∑ ‖sieveDirichletTerm‖` over
squarefree tuples supported on primes in `P`. -/
theorem sum_norm_sqfree_eq_prod {D t : ℕ} (c : Fin t → Fin D → ℤ)
    (W b N : ℕ) (q : Fin t → ℤ) (z z' : Fin t → ℂ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ dd ∈ sqfreePairFinset P t, ‖sieveDirichletTerm c W b N q z z' dd‖ =
      ∏ p ∈ P, ∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
        localBetaPrime c W b N q p
          (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
          ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
            (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) := by
  induction P using Finset.induction_on with
  | empty =>
    have h1 : sqfreeProdFinset ∅ = {1} := by simp [sqfreeProdFinset]
    have h2 : sqfreePairFinset ∅ t = {(fun _ ↦ 1, fun _ ↦ 1)} := by
      ext ⟨d, d'⟩
      simp [sqfreePairFinset, h1, funext_iff]
    rw [h2, Finset.sum_singleton, Finset.prod_empty, sieveDirichletTerm_one, norm_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    rw [sum_sqfreePairFinset_insert hps hp hs, Finset.prod_insert hps, ← ih hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dd hdd ↦ ?_
    obtain ⟨hsq0, hsub0⟩ := (mem_sqfreePairFinset_iff hs).mp hdd
    have hsq1 : ∀ i, Squarefree ((if e i = 1 then p else 1) * dd.1 i) ∧
        Squarefree ((if e' i = 1 then p else 1) * dd.2 i) := by
      intro i
      have h1 : ∀ (u : Fin 2) (n : ℕ), Squarefree n → n.primeFactors ⊆ s →
          Squarefree ((if u = 1 then p else 1) * n) := by
        intro u n hnsq hnsub
        by_cases hu : u = 1
        · simp only [hu, ↓reduceIte]
          have hnd := not_dvd_of_primeFactors_subset hps hp hnsq.ne_zero hnsub
          exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnd)).mpr ⟨hp.squarefree, hnsq⟩
        · simp [hu, hnsq]
      exact ⟨h1 _ _ (hsq0 i).1 (hsub0 i).1, h1 _ _ (hsq0 i).2 (hsub0 i).2⟩
    rw [norm_sieveDirichletTerm_of_squarefree c W b N q z z' hsq1,
      norm_sieveDirichletTerm_of_squarefree c W b N q z z' hsq0,
      localBeta_mul_prime c W b N q hps hp hs e e' hdd]
    have hprod :
        ∏ i : Fin t,
          (((if e i = 1 then p else 1) * dd.1 i : ℕ) : ℝ) ^ (-(z i).re) *
          (((if e' i = 1 then p else 1) * dd.2 i : ℕ) : ℝ) ^ (-(z' i).re) =
        (∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
          (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) *
        (∏ i : Fin t, (dd.1 i : ℝ) ^ (-(z i).re) * (dd.2 i : ℝ) ^ (-(z' i).re)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : ∀ (u : Fin 2) (n : ℕ) (r : ℝ),
          (((if u = 1 then p else 1) * n : ℕ) : ℝ) ^ r =
          (if u = 1 then (p : ℝ) ^ r else 1) * (n : ℝ) ^ r := by
        intro u n r
        by_cases hu : u = 1
        · simp only [hu, ↓reduceIte, Nat.cast_mul]
          exact Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg n)
        · simp [hu]
      rw [h1, h1]; ring
    rw [hprod]; ring

end Dynamics
