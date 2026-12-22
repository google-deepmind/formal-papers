module

public import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Positivity

/-!
# Herzog--Longobardi--Maj Exact Upper Bound for Non-Cyclic Finite Groups

Formalization of the Herzog--Longobardi--Maj (2018) sharp upper bound on the normalized
element-order sum $\psi'(G) = \psi(G) / \psi(C_{|G|})$ of a non-cyclic finite group $G$ in terms
of the smallest prime divisor $q = \mathrm{minFac}(|G|)$ of its order, together with the complete
characterization of groups attaining equality and the universal $7 / 11$ bound.

## Main declarations

* `Nat.nonCyclicElementOrderBound`, `Real.nonCyclicElementOrderBound`: the Herzog--Longobardi--Maj
  bound function $f(q) = \frac{((q^2 - 1) q + 1)(q + 1)}{q^5 + 1}$ over $\mathbb{Q}$ and
  $\mathbb{R}$, with `_def`, `_natCast`, evaluations at $2$ and $3$, strict antitonicity on
  $[2, \infty)$, and the upper bound $f(x) < 1 / (x - 1)$.
* `Group.not_isCyclic_zmod_prime_prod`, `Group.normalizedElementOrderSum_zmod_prime_prod`:
  elementary abelian groups $C_q \times C_q$ ($q$ prime) are non-cyclic and attain $\psi' = f(q)$.
* `Group.exists_isCyclic_normal_sylow_three_of_card_eq_two_pow_mul_three_pow`: every non-cyclic
  finite group of order $2^a 3^b$ ($a, b \ge 1$) with $\psi'(G) \ge 37 / 63$ has a cyclic normal
  Sylow $3$-subgroup.
* `Group.normalizedElementOrderSum_le_nonCyclicElementOrderBound`,
  `Group.normalizedElementOrderSum_eq_nonCyclicElementOrderBound_iff`: the exact bound
  $\psi'(G) \le f(\mathrm{minFac}(|G|))$ for non-cyclic finite groups and its equality
  characterization $G \simeq^* (C_q \times C_q) \times C_m$ with $\gcd(m, q!) = 1$.
* `Group.normalizedElementOrderSum_le_seven_div_eleven`,
  `Group.normalizedElementOrderSum_eq_seven_div_eleven_iff`: the universal $7 / 11$ upper bound
  for non-cyclic finite groups and its equality characterization
  $G \simeq^* (C_2 \times C_2) \times C_m$ with $m$ odd.
* `Group.normalizedElementOrderSum_lt_one_div_minFac_sub_one`,
  `Group.minFac_card_eq_two_of_not_isCyclic_of_one_half_le`,
  `Group.two_dvd_card_of_not_isCyclic_of_one_half_le`: strict $1 / (q - 1)$ bound and
  even-order consequences of $\psi'(G) \ge 1 / 2$ for non-cyclic finite groups.
* `Group.normalizedElementOrderSum_zmod_two_prod_eq_bound`,
  `Group.normalizedElementOrderSum_zmod_three_prod`: concrete `[Nontrivial]` non-cyclic witnesses
  attaining $f(2) = 7 / 11$ and $f(3) = 25 / 61$.
-/

@[expose] public section

/-! ### The Herzog--Longobardi--Maj Bound Function -/

section BoundFunction

/-- The Herzog--Longobardi--Maj non-cyclic upper bound function
$f(q) = \frac{((q^2 - 1) q + 1)(q + 1)}{q^5 + 1}$ in $\mathbb{Q}$. -/
def Nat.nonCyclicElementOrderBound (q : ℕ) : ℚ :=
  (((q ^ 2 - 1 : ℚ) * q + 1) * (q + 1)) / ((q : ℚ) ^ 5 + 1)

/-- The real Herzog--Longobardi--Maj non-cyclic upper bound function
$f(x) = \frac{((x^2 - 1) x + 1)(x + 1)}{x^5 + 1}$ in $\mathbb{R}$. -/
noncomputable def Real.nonCyclicElementOrderBound (x : ℝ) : ℝ :=
  (((x ^ 2 - 1) * x + 1) * (x + 1)) / (x ^ 5 + 1)

/-- Definitional formula for `Nat.nonCyclicElementOrderBound`. -/
lemma Nat.nonCyclicElementOrderBound_def (q : ℕ) :
    Nat.nonCyclicElementOrderBound q =
      (((q ^ 2 - 1 : ℚ) * q + 1) * (q + 1)) / ((q : ℚ) ^ 5 + 1) := rfl

/-- Definitional formula for `Real.nonCyclicElementOrderBound`. -/
lemma Real.nonCyclicElementOrderBound_def (x : ℝ) :
    Real.nonCyclicElementOrderBound x =
      (((x ^ 2 - 1) * x + 1) * (x + 1)) / (x ^ 5 + 1) := rfl

/-- `Real.nonCyclicElementOrderBound` agrees with `Nat.nonCyclicElementOrderBound` on natural
numbers. -/
@[simp, norm_cast]
theorem Real.nonCyclicElementOrderBound_natCast (q : ℕ) :
    Real.nonCyclicElementOrderBound (q : ℝ) = (Nat.nonCyclicElementOrderBound q : ℝ) := by
  simp only [Real.nonCyclicElementOrderBound_def, Nat.nonCyclicElementOrderBound_def]
  push_cast; rfl

/-- Evaluation $f(2) = 7 / 11$ in $\mathbb{Q}$. -/
@[simp, grind =]
theorem Nat.nonCyclicElementOrderBound_two :
    Nat.nonCyclicElementOrderBound 2 = 7 / 11 := by
  rw [Nat.nonCyclicElementOrderBound_def]; norm_num

/-- Evaluation $f(2) = 7 / 11$ in $\mathbb{R}$. -/
@[simp, grind =]
theorem Real.nonCyclicElementOrderBound_two :
    Real.nonCyclicElementOrderBound 2 = 7 / 11 := by
  rw [Real.nonCyclicElementOrderBound_def]; norm_num

/-- Evaluation $f(3) = 25 / 61$ in $\mathbb{Q}$. -/
@[simp, grind =]
theorem Nat.nonCyclicElementOrderBound_three :
    Nat.nonCyclicElementOrderBound 3 = 25 / 61 := by
  rw [Nat.nonCyclicElementOrderBound_def]; norm_num

/-- The function $f(x) = \frac{((x^2 - 1) x + 1)(x + 1)}{x^5 + 1}$ is strictly decreasing on
$[2, \infty)$. -/
theorem Real.strictAntiOn_nonCyclicElementOrderBound :
    StrictAntiOn Real.nonCyclicElementOrderBound (Set.Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : (2 : ℝ) ≤ x := hx; have hy2 : (2 : ℝ) ≤ y := hy
  rw [Real.nonCyclicElementOrderBound_def, Real.nonCyclicElementOrderBound_def,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  set t : ℝ := y - x; have ht : 0 < t := sub_pos.mpr hxy; rw [(by ring : y = x + t)]
  have hid :
      (((x ^ 2 - 1) * x + 1) * (x + 1)) * ((x + t) ^ 5 + 1) -
        ((((x + t) ^ 2 - 1) * (x + t) + 1) * (x + t + 1)) * (x ^ 5 + 1) =
      t * ((x ^ 6 * (x ^ 2 + 2 * x - 3) + x ^ 2 * (5 * x ^ 2 - 4 * x - 3) + 2 * x) +
        t * (x ^ 5 * (4 * x ^ 2 + 7 * x - 9) + x * (10 * x ^ 2 - 6 * x - 3) + 1) +
        t ^ 2 * (x ^ 4 * (6 * x ^ 2 + 9 * x - 10) + (10 * x ^ 2 - 4 * x - 1)) +
        t ^ 3 * (x ^ 3 * (4 * x ^ 2 + 5 * x - 5) + (5 * x - 1)) +
        t ^ 4 * (x ^ 2 * (x ^ 2 + x - 1) + 1)) := by ring
  have hc0 : 0 < x ^ 6 * (x ^ 2 + 2 * x - 3) + x ^ 2 * (5 * x ^ 2 - 4 * x - 3) + 2 * x :=
    add_pos (add_pos (mul_pos (by positivity) (by nlinarith))
      (mul_pos (by positivity) (by nlinarith))) (by linarith)
  have hc1 : 0 < x ^ 5 * (4 * x ^ 2 + 7 * x - 9) + x * (10 * x ^ 2 - 6 * x - 3) + 1 :=
    add_pos (add_pos (mul_pos (by positivity) (by nlinarith))
      (mul_pos (by linarith) (by nlinarith))) zero_lt_one
  have hc2 : 0 < x ^ 4 * (6 * x ^ 2 + 9 * x - 10) + (10 * x ^ 2 - 4 * x - 1) :=
    add_pos (mul_pos (by positivity) (by nlinarith)) (by nlinarith)
  have hc3 : 0 < x ^ 3 * (4 * x ^ 2 + 5 * x - 5) + (5 * x - 1) :=
    add_pos (mul_pos (by positivity) (by nlinarith)) (by linarith)
  have hc4 : 0 < x ^ 2 * (x ^ 2 + x - 1) + 1 :=
    add_pos (mul_pos (by positivity) (by nlinarith)) zero_lt_one
  linarith [mul_pos ht (show 0 < _ by positivity : 0 <
    (x ^ 6 * (x ^ 2 + 2 * x - 3) + x ^ 2 * (5 * x ^ 2 - 4 * x - 3) + 2 * x) +
      t * (x ^ 5 * (4 * x ^ 2 + 7 * x - 9) + x * (10 * x ^ 2 - 6 * x - 3) + 1) +
      t ^ 2 * (x ^ 4 * (6 * x ^ 2 + 9 * x - 10) + (10 * x ^ 2 - 4 * x - 1)) +
      t ^ 3 * (x ^ 3 * (4 * x ^ 2 + 5 * x - 5) + (5 * x - 1)) +
      t ^ 4 * (x ^ 2 * (x ^ 2 + x - 1) + 1))]

/-- On natural numbers $2 \le a < b$, `Nat.nonCyclicElementOrderBound` is strictly decreasing. -/
theorem Nat.nonCyclicElementOrderBound_lt_nonCyclicElementOrderBound {a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) :
    Nat.nonCyclicElementOrderBound b < Nat.nonCyclicElementOrderBound a := by
  have hreal : Real.nonCyclicElementOrderBound (b : ℝ) < Real.nonCyclicElementOrderBound (a : ℝ) :=
    Real.strictAntiOn_nonCyclicElementOrderBound (Set.mem_Ici.mpr (by exact_mod_cast ha))
      (Set.mem_Ici.mpr (by exact_mod_cast le_trans ha hab.le)) (by exact_mod_cast hab)
  rw [Real.nonCyclicElementOrderBound_natCast, Real.nonCyclicElementOrderBound_natCast] at hreal
  exact_mod_cast hreal

/-- For every $q \ge 2$, $f(q) \le 7 / 11$. -/
theorem Nat.nonCyclicElementOrderBound_le_seven_div_eleven {q : ℕ} (hq : 2 ≤ q) :
    Nat.nonCyclicElementOrderBound q ≤ 7 / 11 := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · simp
  · exact (Nat.nonCyclicElementOrderBound_lt_nonCyclicElementOrderBound le_rfl hlt).le.trans_eq
      Nat.nonCyclicElementOrderBound_two

/-- For every real $x \ge 2$, $f(x) < 1 / (x - 1)$. -/
theorem Real.nonCyclicElementOrderBound_lt_one_div_sub_one {x : ℝ} (hx : 2 ≤ x) :
    Real.nonCyclicElementOrderBound x < 1 / (x - 1) := by
  rw [Real.nonCyclicElementOrderBound_def,
    div_lt_div_iff₀ (by positivity : (0 : ℝ) < x ^ 5 + 1) (by linarith : (0 : ℝ) < x - 1)]
  have : 1 * (x ^ 5 + 1) - (((x ^ 2 - 1) * x + 1) * (x + 1)) * (x - 1) =
      x * (2 * x + 1) * (x - 1) + 2 := by ring
  nlinarith

/-- For every prime $q$, $f(q) < 1 / (q - 1)$ in $\mathbb{Q}$. -/
theorem Nat.Prime.nonCyclicElementOrderBound_lt_one_div_sub_one {q : ℕ} (hq : q.Prime) :
    Nat.nonCyclicElementOrderBound q < 1 / ((q : ℚ) - 1) := by
  have hreal := Real.nonCyclicElementOrderBound_lt_one_div_sub_one
    (by exact_mod_cast hq.two_le : (2 : ℝ) ≤ (q : ℝ))
  rw [Real.nonCyclicElementOrderBound_natCast] at hreal
  exact_mod_cast hreal

end BoundFunction

/-! ### Elementary Abelian Groups and Non-Cyclic $p$-Groups -/

section ElementaryAbelianAndPGroup

private lemma one_lt_natCard_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) : 1 < Nat.card G := by
  by_contra hle
  have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact hnc isCyclic_of_subsingleton

private lemma elementOrderSum_le_add_of_subgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (B : ℕ) (hB : ∀ g : G, g ∉ H → orderOf g ≤ B) :
    Monoid.elementOrderSum G ≤
      Monoid.elementOrderSum H + (Nat.card G - Nat.card H) * B := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  have hH_sum : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ H), orderOf g =
      Monoid.elementOrderSum H := by
    rw [Monoid.elementOrderSum_eq_sum]
    exact Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩)
      (fun g hg ↦ Subgroup.orderOf_coe (⟨g, (Finset.mem_filter.mp hg).2⟩ : H))
  have hH_fcard : (Finset.univ.filter (fun g : G ↦ g ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij (fun g hg ↦ (⟨g, (Finset.mem_filter.mp hg).2⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩)
  have hcompl_card : (Finset.univ.filter (fun g : G ↦ g ∉ H)).card =
      Nat.card G - Nat.card H := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
      (fun g : G ↦ g ∈ H) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hH_fcard] at htot
    omega
  rw [Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g ∈ H), hH_sum]
  exact Nat.add_le_add_left
    ((Finset.sum_le_sum fun g hg ↦ hB g (Finset.mem_filter.mp hg).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hcompl_card])) _

/-- For every prime $q$, the elementary abelian group $C_q \times C_q$ is not cyclic. -/
theorem Group.not_isCyclic_zmod_prime_prod {q : ℕ} (hq : q.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod q) × Multiplicative (ZMod q)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  intro hcyc; obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hpow : x ^ q = 1 := by
    rcases x with ⟨a, b⟩; ext <;> [change Multiplicative.toAdd (a ^ q) = 0;
      change Multiplicative.toAdd (b ^ q) = 0] <;> simp [toAdd_pow]
  have hle : orderOf x ≤ q := Nat.le_of_dvd hq.pos (orderOf_dvd_of_pow_eq_one hpow)
  have hcard : Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod q)) = q ^ 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card q, sq]
  nlinarith [hq.two_le]

private lemma orderOf_eq_prime_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : q.Prime) (hcard : Nat.card G = q ^ 2) (hnc : ¬ IsCyclic G) {x : G} (hx : x ≠ 1) :
    orderOf x = q := by
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hq).mp (hcard ▸ orderOf_dvd_natCard x)
  have hk0 : k ≠ 0 := fun h0 ↦ hx (orderOf_eq_one_iff.mp (by simpa [h0] using hk))
  have hk2 : k ≠ 2 := fun h2 ↦
    hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [hk, h2, hcard]⟩)
  rw [hk, (by omega : k = 1), pow_one]

private lemma normalizedElementOrderSum_eq_of_card_eq_prime_sq {G : Type*} [Group G]
    {q : ℕ} (hq : q.Prime) (hcard : Nat.card G = q ^ 2) (hnc : ¬ IsCyclic G) :
    Group.normalizedElementOrderSum G = Nat.nonCyclicElementOrderBound q := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero 2 hq.ne_zero))
  let _ := Fintype.ofFinite G
  have hsum : Monoid.elementOrderSum G = 1 + (q ^ 2 - 1) * q := by
    classical
    rw [Monoid.elementOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ (fun x : G ↦ orderOf x) (Finset.mem_univ (1 : G)),
      orderOf_one]
    congr 1
    rw [Finset.sum_congr rfl fun x hx ↦
        orderOf_eq_prime_of_card_eq_prime_sq hq hcard hnc (Finset.mem_erase.mp hx).1,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  rw [Group.normalizedElementOrderSum_def, hsum, hcard, hq.cast_cyclicElementOrderSum_pow 2,
    Nat.nonCyclicElementOrderBound_def, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Nat.one_le_pow 2 q hq.pos), Nat.cast_pow, Nat.cast_one]
  have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (q : ℚ) ^ 5 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- For every prime $q$, $\psi'(C_q \times C_q) = f(q)$. -/
theorem Group.normalizedElementOrderSum_zmod_prime_prod {q : ℕ} (hq : q.Prime) :
    Group.normalizedElementOrderSum (Multiplicative (ZMod q) × Multiplicative (ZMod q)) =
      Nat.nonCyclicElementOrderBound q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  refine normalizedElementOrderSum_eq_of_card_eq_prime_sq hq ?_
    (Group.not_isCyclic_zmod_prime_prod hq)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card q, sq]

private lemma mulEquiv_zmod_of_isCyclic_card_eq {H : Type*} [Group H] [IsCyclic H]
    {m : ℕ} (hcard : Nat.card H = m) : Nonempty (H ≃* Multiplicative (ZMod m)) := by
  subst hcard; exact ⟨(zmodCyclicMulEquiv ‹IsCyclic H›).symm⟩

private lemma mulEquiv_zmod_prime_prod_of_card_eq_prime_sq {G : Type*} [Group G]
    {q : ℕ} (hq : q.Prime) (hcard : Nat.card G = q ^ 2) (hnc : ¬ IsCyclic G) :
    Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero 2 hq.ne_zero))
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith [hq.two_le])
  obtain ⟨a, ha⟩ := exists_ne (1 : G); let A : Subgroup G := Subgroup.zpowers a
  have hA_card : Nat.card A = q := by
    rw [Nat.card_zpowers, orderOf_eq_prime_of_card_eq_prime_sq hq hcard hnc ha]
  obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ A := by
    by_contra hall; push Not at hall
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    have : q = q ^ 2 := calc
      q = Nat.card A := hA_card.symm
      _ = Nat.card G := by rw [htop, Subgroup.card_top]
      _ = q ^ 2 := hcard
    nlinarith [hq.two_le]
  let B : Subgroup G := Subgroup.zpowers b
  have hB_card : Nat.card B = q := by
    rw [Nat.card_zpowers, orderOf_eq_prime_of_card_eq_prime_sq hq hcard hnc
      (fun h1 : b = 1 ↦ hbA (h1 ▸ A.one_mem))]
  have hinf_bot : A ⊓ B = ⊥ := by
    rcases (Nat.dvd_prime hq).mp (hB_card ▸ Subgroup.card_dvd_of_le (inf_le_right : A ⊓ B ≤ B)) with
      h1 | hq_eq
    · exact (Subgroup.eq_bot_iff_card _).mpr h1
    · have hAB : A ⊓ B = B := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
      have hb_in : b ∈ A ⊓ B := by rw [hAB]; exact Subgroup.mem_zpowers b
      exact absurd hb_in.1 hbA
  have hcompl : A.IsComplement' B := by
    have hinj : Function.Injective (fun x : A × B ↦ (x.1 : G) * (x.2 : G)) := fun x y hxy ↦ by
      dsimp only at hxy
      have hmem : ((y.1 : G)⁻¹ * (x.1 : G)) ∈ A ⊓ B :=
        ⟨A.mul_mem (A.inv_mem y.1.property) x.1.property, by
          have : (y.1 : G)⁻¹ * (x.1 : G) = (y.2 : G) * (x.2 : G)⁻¹ := by
            calc (y.1 : G)⁻¹ * (x.1 : G)
                = (y.1 : G)⁻¹ * ((x.1 : G) * (x.2 : G)) * (x.2 : G)⁻¹ := by group
              _ = (y.1 : G)⁻¹ * ((y.1 : G) * (y.2 : G)) * (x.2 : G)⁻¹ := by rw [hxy]
              _ = (y.2 : G) * (x.2 : G)⁻¹ := by group
          rw [this]; exact B.mul_mem y.2.property (B.inv_mem x.2.property)⟩
      have hfst : x.1 = y.1 :=
        Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hinf_bot ▸ hmem))).symm
      rw [hfst] at hxy; exact Prod.ext hfst (Subtype.ext (mul_left_cancel hxy))
    let _ := Fintype.ofFinite (A × B); let _ := Fintype.ofFinite G
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod]
      change Nat.card A * Nat.card B = Nat.card G; rw [hA_card, hB_card, hcard, sq]⟩
  have hAnorm : A.Normal := ⟨fun x hx g ↦ by
    rw [hcomm.is_comm.comm g x, mul_inv_cancel_right]; exact hx⟩
  have hBnorm : B.Normal := ⟨fun x hx g ↦ by
    rw [hcomm.is_comm.comm g x, mul_inv_cancel_right]; exact hx⟩
  obtain ⟨eA⟩ := mulEquiv_zmod_of_isCyclic_card_eq hA_card
  obtain ⟨eB⟩ := mulEquiv_zmod_of_isCyclic_card_eq hB_card
  exact ⟨(Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm.trans (eA.prodCongr eB)⟩

private lemma normalizedElementOrderSum_lt_of_card_eq_prime_pow {G : Type*} [Group G]
    {q n : ℕ} (hq : q.Prime) (hn3 : 3 ≤ n) (hcard : Nat.card G = q ^ n) (hnc : ¬ IsCyclic G) :
    Group.normalizedElementOrderSum G < Nat.nonCyclicElementOrderBound q := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero n hq.ne_zero))
  let _ := Fintype.ofFinite G
  have hord_le : ∀ x : G, orderOf x ≤ q ^ (n - 1) := fun x ↦ by
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hq).mp (hcard ▸ orderOf_dvd_natCard x)
    have hk_ne : k ≠ n := fun hkn ↦
      hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [hk, hkn, hcard]⟩)
    rw [hk]; exact Nat.pow_le_pow_right hq.pos (by omega)
  have hsum_le : Monoid.elementOrderSum G ≤
      Nat.cyclicElementOrderSum (q ^ (n - 1)) + (q ^ n - q ^ (n - 1)) * q ^ (n - 1) := by
    by_cases hex : ∃ x : G, orderOf x = q ^ (n - 1)
    · obtain ⟨x, hx⟩ := hex
      have hH_card : Nat.card (Subgroup.zpowers x) = q ^ (n - 1) := by rw [Nat.card_zpowers, hx]
      have hle := elementOrderSum_le_add_of_subgroup (Subgroup.zpowers x) (q ^ (n - 1))
        fun g _ ↦ hord_le g
      rwa [IsCyclic.elementOrderSum_eq (Subgroup.zpowers x), hH_card, hcard] at hle
    · push Not at hex
      have hord_le2 : ∀ x : G, orderOf x ≤ q ^ (n - 2) := fun x ↦ by
        obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hq).mp (hcard ▸ orderOf_dvd_natCard x)
        have h1 : k ≠ n := fun h ↦
          hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [hk, h, hcard]⟩)
        have h2 : k ≠ n - 1 := fun h ↦ hex x (by rw [hk, h])
        rw [hk]; exact Nat.pow_le_pow_right hq.pos (by omega)
      have h1 : Monoid.elementOrderSum G ≤ q ^ n * q ^ (n - 2) := by
        rw [Monoid.elementOrderSum_eq_sum]
        exact (Finset.sum_le_sum fun g _ ↦ hord_le2 g).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
            hcard])
      have h2 : q ^ n * q ^ (n - 2) ≤ (q ^ n - q ^ (n - 1)) * q ^ (n - 1) := by
        have hsub : q ^ n - q ^ (n - 1) = (q - 1) * q ^ (n - 1) := by
          rw [show q ^ n = q * q ^ (n - 1) by rw [← pow_succ', (by omega : n - 1 + 1 = n)],
            Nat.sub_mul, one_mul]
        rw [hsub, ← pow_add, (by omega : n + (n - 2) = (n - 1) + (n - 1)), pow_add, mul_assoc]
        exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hq.one_lt)
      exact le_trans h1 (le_trans h2 (Nat.le_add_left _ _))
  rw [Group.normalizedElementOrderSum_def, hcard, hq.cast_cyclicElementOrderSum_pow n,
    Nat.nonCyclicElementOrderBound_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsumQ : (Monoid.elementOrderSum G : ℚ) ≤
      (Nat.cyclicElementOrderSum (q ^ (n - 1)) : ℚ) +
        ((q : ℚ) ^ n - (q : ℚ) ^ (n - 1)) * (q : ℚ) ^ (n - 1) := by
    have hcast : ((q ^ n - q ^ (n - 1) : ℕ) : ℚ) = (q : ℚ) ^ n - (q : ℚ) ^ (n - 1) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq.pos (by omega)), Nat.cast_pow, Nat.cast_pow]
    calc (Monoid.elementOrderSum G : ℚ)
        ≤ ((Nat.cyclicElementOrderSum (q ^ (n - 1)) +
            (q ^ n - q ^ (n - 1)) * q ^ (n - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hsum_le
      _ = _ := by push_cast; rw [hcast]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsumQ (by positivity)) ?_
  rw [hq.cast_cyclicElementOrderSum_pow (n - 1), mul_div_assoc', lt_div_iff₀ (by positivity)]
  set A : ℚ := (q : ℚ) ^ (2 * n - 2)
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hA_gt : (q : ℚ) ^ 2 < A := by
    dsimp [A]; exact_mod_cast Nat.pow_lt_pow_right hq.one_lt (by omega : 2 < 2 * n - 2)
  have hpow1 : (q : ℚ) ^ (2 * (n - 1) + 1) = (q : ℚ) * A := by
    dsimp [A]; rw [← pow_succ', (by omega : 2 * (n - 1) + 1 = 2 * n - 2 + 1)]
  have hpow2 : (q : ℚ) ^ n * (q : ℚ) ^ (n - 1) = (q : ℚ) * A := by
    dsimp [A]; rw [← pow_add, ← pow_succ', (by omega : n + (n - 1) = 2 * n - 2 + 1)]
  have hpow3 : (q : ℚ) ^ (n - 1) * (q : ℚ) ^ (n - 1) = A := by
    dsimp [A]; rw [← pow_add, (by omega : n - 1 + (n - 1) = 2 * n - 2)]
  have hpow4 : (q : ℚ) ^ (2 * n + 1) = (q : ℚ) ^ 3 * A := by
    dsimp [A]; rw [← pow_add, (by omega : 3 + (2 * n - 2) = 2 * n + 1)]
  have hlhs :
      (((q : ℚ) ^ (2 * (n - 1) + 1) + 1) / ((q : ℚ) + 1) +
        ((q : ℚ) ^ n - (q : ℚ) ^ (n - 1)) * (q : ℚ) ^ (n - 1)) *
        ((q : ℚ) ^ 5 + 1) * ((q : ℚ) + 1) =
      (A * ((q : ℚ) ^ 2 + (q : ℚ) - 1) + 1) * ((q : ℚ) ^ 5 + 1) := by
    have hq1_ne : (q : ℚ) + 1 ≠ 0 := by positivity
    rw [sub_mul, hpow1, hpow2, hpow3]; field_simp [hq1_ne]; ring
  rw [hlhs, hpow4]
  have hdiff :
      (((q : ℚ) ^ 2 - 1) * (q : ℚ) + 1) * ((q : ℚ) + 1) * ((q : ℚ) ^ 3 * A + 1) -
        (A * ((q : ℚ) ^ 2 + (q : ℚ) - 1) + 1) * ((q : ℚ) ^ 5 + 1) =
      (A - (q : ℚ) ^ 2) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) := by ring
  linarith [mul_pos (mul_pos (by linarith : (0 : ℚ) < A - (q : ℚ) ^ 2)
    (by nlinarith : (0 : ℚ) < (q : ℚ) ^ 2 - 1)) (by linarith : (0 : ℚ) < (q : ℚ) - 1)]

end ElementaryAbelianAndPGroup

/-! ### Normal Sylow $3$-Subgroup Criterion for $\{2, 3\}$-Groups -/

section TwoThreeSylow

private lemma minFac_eq_two_of_two_dvd {n : ℕ} (hn : 1 < n) (h2 : 2 ∣ n) : n.minFac = 2 :=
  le_antisymm (Nat.minFac_le_of_dvd le_rfl h2) (Nat.minFac_prime hn.ne').two_le

/-- Every non-cyclic finite group $G$ of order $2^a 3^b$ ($a, b \ge 1$) with
$\psi'(G) \ge 37 / 63$ possesses a cyclic normal Sylow $3$-subgroup. -/
theorem Group.exists_isCyclic_normal_sylow_three_of_card_eq_two_pow_mul_three_pow
    {G : Type*} [Group G] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : Nat.card G = 2 ^ a * 3 ^ b) (hnc : ¬ IsCyclic G)
    (hle : 37 / 63 ≤ Group.normalizedElementOrderSum G) :
    ∃ P : Sylow 3 G, IsCyclic P ∧ (P : Subgroup G).Normal := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set n := 2 ^ a * 3 ^ b; have hn_pos : 0 < n := by positivity
  have hn_gt1 : 1 < n := by
    have h1 := Nat.le_self_pow (by omega : a ≠ 0) 2
    have h2 := Nat.le_self_pow (by omega : b ≠ 0) 3; dsimp [n]; nlinarith
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne hn_pos.ne')
  have hmin : n.minFac = 2 :=
    minFac_eq_two_of_two_dvd hn_gt1 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hmax : n.maxPrimeFac = 3 := by
    refine le_antisymm ?_ (Nat.le_maxPrimeFac hn_pos.ne' Nat.prime_three
      (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _))
    have hp := Nat.prime_maxPrimeFac_of_one_lt hn_gt1
    rcases hp.dvd_mul.mp (Nat.maxPrimeFac_dvd : n.maxPrimeFac ∣ 2 ^ a * 3 ^ b) with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3); omega
  have hcyc_gt : ((1 : ℚ) / 2) * (n : ℚ) ^ 2 < (Nat.cyclicElementOrderSum n : ℚ) := by
    have h := Nat.div_mul_sq_lt_cyclicElementOrderSum hn_gt1
    rw [hmin, hmax] at h; norm_num at h; exact h
  have hsum_ge : (37 / 63 : ℚ) * (Nat.cyclicElementOrderSum n : ℚ) ≤
      (Monoid.elementOrderSum G : ℚ) := by
    rw [Group.normalizedElementOrderSum_def, hcard] at hle
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos hn_pos))).mp hle
  have havg : ((n : ℚ) / 4) * (Nat.card G : ℚ) < (Monoid.elementOrderSum G : ℚ) := by
    rw [hcard]; have : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    nlinarith
  obtain ⟨x, hx⟩ := Monoid.exists_orderOf_gt_of_lt_elementOrderSum havg
  have hx_nat : n < 4 * orderOf x := by
    have h1 := (div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)).mp hx
    rw [mul_comm] at h1; exact_mod_cast h1
  by_cases hex2 : ∃ y : G, (Subgroup.zpowers y).index = 2
  · obtain ⟨y, hy⟩ := hex2
    obtain ⟨P, -, hP_cyc, hP_norm⟩ :=
      Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt (p := 3)
        (C := Subgroup.zpowers y) (by omega)
    exact ⟨P, hP_cyc, hP_norm⟩
  · exfalso
    set B := 2 ^ a * 3 ^ (b - 1)
    have h3B : 3 * B = n := by
      dsimp [B, n]
      rw [(by rw [← pow_succ', (by omega : b - 1 + 1 = b)] : 3 ^ b = 3 * 3 ^ (b - 1))]; ring
    have hidx_ne1 : ∀ y : G, (Subgroup.zpowers y).index ≠ 1 := fun y h1 ↦
      hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
        ⟨y, by rw [← Nat.card_zpowers y, Subgroup.index_eq_one.mp h1, Subgroup.card_top]⟩)
    have hord_le : ∀ y : G, orderOf y ≤ B := fun y ↦ by
      have hlag : orderOf y * (Subgroup.zpowers y).index = n := by
        rw [← Nat.card_zpowers y, ← hcard]; exact (Subgroup.zpowers y).card_mul_index
      have hpos : 0 < (Subgroup.zpowers y).index := by
        rw [Subgroup.index_eq_card]; exact Nat.card_pos
      have hge3 : 3 ≤ (Subgroup.zpowers y).index := by
        have := hidx_ne1 y; have : (Subgroup.zpowers y).index ≠ 2 := fun h ↦ hex2 ⟨y, h⟩; omega
      nlinarith [orderOf_pos y]
    let C : Subgroup G := Subgroup.zpowers x
    have hC_idx : C.index = 3 := by
      have hlag : orderOf x * C.index = n := by
        rw [← Nat.card_zpowers x, ← hcard]; exact C.card_mul_index
      have h1 : C.index ≠ 1 := hidx_ne1 x; have h2 : C.index ≠ 2 := fun h ↦ hex2 ⟨x, h⟩
      have h4 : C.index < 4 := by nlinarith [orderOf_pos x]
      have hpos : 0 < C.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
      omega
    have hC_card : Nat.card C = B := by
      have : Nat.card C * 3 = 3 * B := calc
        Nat.card C * 3 = Nat.card C * C.index := by rw [hC_idx]
        _ = n := by rw [Subgroup.card_mul_index, hcard]
        _ = 3 * B := h3B.symm
      omega
    have hsplit_nat : Monoid.elementOrderSum G ≤ Nat.cyclicElementOrderSum B + 2 * B ^ 2 := by
      have hle' := elementOrderSum_le_add_of_subgroup C B fun g _ ↦ hord_le g
      rwa [IsCyclic.elementOrderSum_eq C, hC_card, hcard,
        (by omega : n - B = 2 * B), mul_assoc, ← sq] at hle'
    have hC_ratio : 7 * Nat.cyclicElementOrderSum B ≤ Nat.cyclicElementOrderSum n := by
      dsimp [B, n]
      rw [((by decide : (2 : ℕ).Coprime 3).pow a (b - 1)).cyclicElementOrderSum_mul,
        ((by decide : (2 : ℕ).Coprime 3).pow a b).cyclicElementOrderSum_mul,
        mul_left_comm 7 (Nat.cyclicElementOrderSum (2 ^ a))]
      refine Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 3 + 1))
      rw [← mul_assoc, mul_comm (3 + 1) 7, mul_assoc,
        Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow (b - 1),
        Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow b]
      have : 3 ^ (2 * b + 1) = 9 * 3 ^ (2 * (b - 1) + 1) := by
        rw [(by omega : 2 * b + 1 = 2 + (2 * (b - 1) + 1)), pow_add]; ring
      have := Nat.le_self_pow (by omega : 2 * (b - 1) + 1 ≠ 0) 3; omega
    have : (Monoid.elementOrderSum G : ℚ) ≤ (Nat.cyclicElementOrderSum B : ℚ) + 2 * (B : ℚ) ^ 2 :=
      by exact_mod_cast hsplit_nat
    have : (7 : ℚ) * (Nat.cyclicElementOrderSum B : ℚ) ≤ (Nat.cyclicElementOrderSum n : ℚ) :=
      by exact_mod_cast hC_ratio
    have : (3 : ℚ) * (B : ℚ) = (n : ℚ) := by exact_mod_cast h3B
    nlinarith

end TwoThreeSylow

/-! ### Arithmetic and Semidirect-Product Steps for the Inductive Proof -/

section InductiveHelpers

private lemma exists_complement_mulEquiv_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] :
    ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ (P : Subgroup G)) ∧
      (P : Subgroup G).IsComplement' H ∧ p.Coprime (Nat.card H) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
    rw [hk]; exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
  obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
  let eH : H ≃* G ⧸ (P : Subgroup G) :=
    MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup G)).comp H.subtype)
      (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl.symm)
  exact ⟨H, ⟨eH⟩, hcompl, by
    rw [Nat.card_congr eH.toEquiv, ← Subgroup.index_eq_card]
    exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index⟩

private lemma one_div_le_nonCyclicElementOrderBound_mul {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hne : ¬ (q = 2 ∧ p = 3)) :
    (1 : ℚ) / (p : ℚ) ≤ Nat.nonCyclicElementOrderBound q * ((q : ℚ) / ((p : ℚ) + 1)) := by
  rw [Nat.nonCyclicElementOrderBound_def, ← mul_div_mul_comm,
    div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by positivity)]
  have hid :
      (((q ^ 2 - 1 : ℚ) * q + 1) * (q + 1) * (q : ℚ)) * (p : ℚ) -
        1 * (((q : ℚ) ^ 5 + 1) * ((p : ℚ) + 1)) =
      (p : ℚ) * ((q : ℚ) ^ 3 + 1) * ((q : ℚ) - 1) - ((q : ℚ) ^ 5 + 1) := by ring
  suffices (q : ℚ) ^ 5 + 1 ≤ (p : ℚ) * ((q : ℚ) ^ 3 + 1) * ((q : ℚ) - 1) by linarith
  by_cases hq2 : q = 2
  · subst hq2
    have hp5 : (5 : ℚ) ≤ p := by
      have : p ≠ 3 := fun h ↦ hne ⟨rfl, h⟩
      have : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
      exact_mod_cast (by omega : 5 ≤ p)
    norm_num; linarith
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hp_ge : q + 2 ≤ p := by
      rcases hq.odd_of_ne_two hq2 with ⟨a, rfl⟩
      rcases hp.odd_of_ne_two (by omega) with ⟨b, rfl⟩; omega
    have hq3Q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    have hpQ : (q : ℚ) + 2 ≤ p := by exact_mod_cast hp_ge
    have hstep : ((q : ℚ) + 2) * ((q : ℚ) ^ 3 + 1) * ((q : ℚ) - 1) ≤
        (p : ℚ) * ((q : ℚ) ^ 3 + 1) * ((q : ℚ) - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpQ (by positivity)) (by linarith)
    have : ((q : ℚ) + 2) * ((q : ℚ) ^ 3 + 1) * ((q : ℚ) - 1) - ((q : ℚ) ^ 5 + 1) =
        (q : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 + ((q : ℚ) - 3) := by ring
    nlinarith [sq_nonneg ((q : ℚ) * ((q : ℚ) - 1))]

private lemma prime_pow_div_cyclicElementOrderSum_le {q p a : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (ha : 1 ≤ a) :
    ((p ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ a) : ℚ) ≤
      ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp_qpos : (0 : ℚ) < (p : ℚ) ^ 2 - (p : ℚ) + 1 := by nlinarith
  have hstep1 : ((p ^ a : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ a) : ℚ) ≤
      (p : ℚ) / ((p : ℚ) ^ 2 - (p : ℚ) + 1) := by
    rw [hp.cast_cyclicElementOrderSum_pow a, div_div_eq_mul_div,
      div_le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ (2 * a + 1) + 1) hp_qpos]
    push_cast; set u : ℚ := (p : ℚ) ^ (a - 1)
    have hpa : (p : ℚ) ^ a = (p : ℚ) * u := by
      dsimp [u]; rw [← pow_succ', (by omega : a - 1 + 1 = a)]
    have hp2a1 : (p : ℚ) ^ (2 * a + 1) = (p : ℚ) ^ 3 * u ^ 2 := by
      dsimp [u]; rw [← pow_mul, ← pow_add, (by omega : 3 + (a - 1) * 2 = 2 * a + 1)]
    have hu1 : (1 : ℚ) ≤ u := by dsimp [u]; exact_mod_cast Nat.one_le_pow (a - 1) p hp.pos
    have hp3 : (8 : ℚ) ≤ (p : ℚ) ^ 3 := by nlinarith
    rw [hpa, hp2a1]
    have : (p : ℚ) * ((p : ℚ) ^ 3 * u ^ 2 + 1) -
        (p : ℚ) * u * ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - (p : ℚ) + 1) =
        (p : ℚ) * (u - 1) * ((p : ℚ) ^ 3 * u - 1) := by ring
    linarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ p) (by linarith : 0 ≤ u - 1))
      (by nlinarith : 0 ≤ (p : ℚ) ^ 3 * u - 1)]
  have hstep2 :
      (p : ℚ) / ((p : ℚ) ^ 2 - (p : ℚ) + 1) ≤ ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    have hpQ : (q : ℚ) + 1 ≤ p := by exact_mod_cast (hqp : q + 1 ≤ p)
    rw [div_le_div_iff₀ hp_qpos (by positivity)]
    have : ((q : ℚ) + 1) * ((p : ℚ) ^ 2 - (p : ℚ) + 1) - (p : ℚ) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) =
        ((p : ℚ) - ((q : ℚ) + 1)) * ((p : ℚ) * ((q : ℚ) + 1) - 1) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ (p : ℚ) - ((q : ℚ) + 1))
      (by nlinarith : 0 ≤ (p : ℚ) * ((q : ℚ) + 1) - 1)]
  exact le_trans hstep1 hstep2

private lemma cyclic_subgroup_ratio_le_of_minFac_le {H : Type*} [Group H] [Finite H] [IsCyclic H]
    {K : Subgroup H} (hK : K < ⊤) {q : ℕ} (hq : 2 ≤ q)
    (hmin : ∀ s : ℕ, s.Prime → s ∣ Nat.card H → q ≤ s) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (Nat.card H) : ℚ) ≤
      1 / ((q : ℚ) ^ 2 - (q : ℚ) + 1) := by
  set n := Nat.card H; set m := Nat.card K
  have hn_pos : 0 < n := Nat.card_pos; have hm_pos : 0 < m := Nat.card_pos
  have hK_dvd : m ∣ n := Subgroup.card_subgroup_dvd_card K
  have hK_lt : m < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hK_dvd)
    fun heq ↦ hK.ne (Subgroup.eq_top_of_card_eq K heq)
  have hq_gt : 1 < n / m := (Nat.lt_div_iff_mul_lt' hK_dvd 1).mpr (by omega)
  let s := (n / m).minFac; have hs : s.Prime := Nat.minFac_prime hq_gt.ne'
  have hs_dvd_q : s ∣ n / m := Nat.minFac_dvd (n / m)
  have hq_le_s : q ≤ s := hmin s hs (dvd_trans hs_dvd_q (Nat.div_dvd_of_dvd hK_dvd))
  set a := n.factorization s; set b := m.factorization s
  have hb_lt_a : b < a := by
    have hfac : n.factorization s = m.factorization s + (n / m).factorization s := by
      conv_lhs => rw [← Nat.mul_div_cancel' hK_dvd]
      rw [Nat.factorization_mul hm_pos.ne' (by omega : n / m ≠ 0), add_apply]
    have := hs.factorization_pos_of_dvd (by omega) hs_dvd_q; omega
  have hsa_dvd : s ^ a ∣ n := Nat.ordProj_dvd n s; have hsb_dvd : s ^ b ∣ m := Nat.ordProj_dvd m s
  have hcop_ordProj : ∀ {k : ℕ}, k ≠ 0 → s.Coprime (k / s ^ k.factorization s) := fun {k} hk ↦
    hs.coprime_iff_not_dvd.mpr fun hdiv ↦ by
      have hpow : s ^ (k.factorization s + 1) ∣ k := by
        rw [pow_succ]; conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd k s)]
        exact Nat.mul_dvd_mul_left _ hdiv
      have := (hs.pow_dvd_iff_le_factorization hk).mp hpow; omega
  have hcop_n := hcop_ordProj hn_pos.ne'; have hcop_m := hcop_ordProj hm_pos.ne'
  have hrest_dvd : m / s ^ b ∣ n / s ^ a :=
    (hcop_m.pow_left a).symm.dvd_of_dvd_mul_left
      (by rw [Nat.mul_div_cancel' hsa_dvd]; exact dvd_trans (Nat.div_dvd_of_dvd hsb_dvd) hK_dvd)
  have hstep1 : (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum n : ℚ) ≤
      (Nat.cyclicElementOrderSum (s ^ (a - 1)) : ℚ) / (Nat.cyclicElementOrderSum (s ^ a) : ℚ) := by
    rw [IsCyclic.elementOrderSum_eq K]
    change (Nat.cyclicElementOrderSum m : ℚ) / (Nat.cyclicElementOrderSum n : ℚ) ≤ _
    rw [← Nat.mul_div_cancel' hsb_dvd, ← Nat.mul_div_cancel' hsa_dvd,
      (hcop_m.pow_left b).cyclicElementOrderSum_mul,
      (hcop_n.pow_left a).cyclicElementOrderSum_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    have h1 : (Nat.cyclicElementOrderSum (s ^ b) : ℚ) ≤
        (Nat.cyclicElementOrderSum (s ^ (a - 1)) : ℚ) := Nat.cast_le.mpr
      (Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow s (by omega)) (pow_pos hs.pos _))
    have h2 : (Nat.cyclicElementOrderSum (m / s ^ b) : ℚ) /
        (Nat.cyclicElementOrderSum (n / s ^ a) : ℚ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos
        (Nat.div_pos (Nat.le_of_dvd hn_pos hsa_dvd) (pow_pos hs.pos a))))).mpr
        (Nat.cast_le.mpr (Nat.cyclicElementOrderSum_mono_dvd hrest_dvd
          (Nat.div_pos (Nat.le_of_dvd hn_pos hsa_dvd) (pow_pos hs.pos a))))
    exact (mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq (mul_one _)
  have hs2 : (2 : ℚ) ≤ s := by exact_mod_cast hs.two_le
  have hstep2 : (Nat.cyclicElementOrderSum (s ^ (a - 1)) : ℚ) /
      (Nat.cyclicElementOrderSum (s ^ a) : ℚ) ≤ 1 / ((s : ℚ) ^ 2 - (s : ℚ) + 1) := by
    rw [hs.cast_cyclicElementOrderSum_pow (a - 1), hs.cast_cyclicElementOrderSum_pow a,
      div_div_div_cancel_right₀ (by positivity : ((s : ℚ) + 1) ≠ 0),
      div_le_div_iff₀ (by positivity : (0 : ℚ) < (s : ℚ) ^ (2 * a + 1) + 1) (by nlinarith)]
    set v : ℚ := (s : ℚ) ^ (2 * a - 2)
    have hpow1 : (s : ℚ) ^ (2 * (a - 1) + 1) = (s : ℚ) * v := by
      dsimp [v]; rw [← pow_succ', (by omega : 2 * (a - 1) + 1 = 2 * a - 2 + 1)]
    have hpow2 : (s : ℚ) ^ (2 * a + 1) = (s : ℚ) ^ 3 * v := by
      dsimp [v]; rw [← pow_add, (by omega : 3 + (2 * a - 2) = 2 * a + 1)]
    have hv1 : (1 : ℚ) ≤ v := by dsimp [v]; exact_mod_cast Nat.one_le_pow (2 * a - 2) s hs.pos
    rw [hpow1, hpow2]
    have : 1 * ((s : ℚ) ^ 3 * v + 1) - ((s : ℚ) * v + 1) * ((s : ℚ) ^ 2 - (s : ℚ) + 1) =
        (s : ℚ) * ((s : ℚ) - 1) * (v - 1) := by ring
    linarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ s) (by linarith : 0 ≤ (s : ℚ) - 1))
      (by linarith : 0 ≤ v - 1)]
  have hq2Q : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hqsQ : (q : ℚ) ≤ s := by exact_mod_cast hq_le_s
  exact le_trans hstep1 (le_trans hstep2
    (div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)))

private lemma normalizedElementOrderSum_lt_of_cyclic_sylow_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hnc : ¬ IsCyclic G) (hQ_cyc : IsCyclic (G ⧸ (P : Subgroup G)))
    (hqp : (Nat.card G).minFac < p) :
    Group.normalizedElementOrderSum G < Nat.nonCyclicElementOrderBound (Nat.card G).minFac := by
  have hp : p.Prime := Fact.out
  set q := (Nat.card G).minFac
  have hq : q.Prime := Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hnc).ne'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hP_bot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [hk, (by omega : k = 0), pow_zero])
    let e := (QuotientGroup.quotientMulEquivOfEq hP_bot).trans QuotientGroup.quotientBot
    exact hnc (isCyclic_of_surjective e e.surjective)
  obtain ⟨H, ⟨eH⟩, hcompl, hcopH⟩ := exists_complement_mulEquiv_quotient P
  have hH_cyc : IsCyclic H := isCyclic_of_surjective eH.symm eH.symm.surjective
  have hK_lt : (Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) < H := by
    refine lt_of_le_of_ne inf_le_right fun heq ↦ ?_
    have hP_cent : (P : Subgroup G) ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      let _ : CommGroup P := ‹IsCyclic P›.commGroup
      intro a ha b hb; exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
    have hcent_top : Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ :=
      top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le hP_cent (inf_eq_right.mp heq))
    have hP_le_Z : (P : Subgroup G) ≤ Subgroup.center G := fun a ha ↦
      Subgroup.mem_center_iff.mpr fun g ↦
        ((hcent_top ▸ Subgroup.mem_top g :
          g ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) a ha).symm
    let _ : CommGroup G := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (P : Subgroup G))
      (by rwa [QuotientGroup.ker_mk'])
    have hker_cyc : IsCyclic (QuotientGroup.mk' (P : Subgroup G)).ker := by
      rw [QuotientGroup.ker_mk']; exact ‹IsCyclic P›
    have hker_cop : (Nat.card (QuotientGroup.mk' (P : Subgroup G)).ker).Coprime
        (Nat.card (G ⧸ (P : Subgroup G))) := by
      rw [QuotientGroup.ker_mk', hk, ← Subgroup.index_eq_card]
      exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
    exact hnc (Group.isCyclic_of_coprime_card_ker (QuotientGroup.mk' (P : Subgroup G)) hker_cop
      (QuotientGroup.mk'_surjective (P : Subgroup G)))
  let K' : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H).subgroupOf H
  have hK'_lt : K' < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hK_lt.ne
    (le_antisymm inf_le_right fun h hh ↦ (htop ▸ Subgroup.mem_top (⟨h, hh⟩ : H) : _ ∈ K'))
  have hK_sum :
      (Monoid.elementOrderSum ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) : ℚ) =
        (Monoid.elementOrderSum K' : ℚ) := congrArg Nat.cast
    (Monoid.elementOrderSum_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : _ ≤ H)).symm)
  set α : ℚ := (Nat.card (P : Subgroup G) : ℚ) /
    (Nat.cyclicElementOrderSum (Nat.card (P : Subgroup G)) : ℚ)
  set β : ℚ := (Monoid.elementOrderSum ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) : ℚ) /
    (Nat.cyclicElementOrderSum (Nat.card H) : ℚ)
  set α₀ : ℚ := ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1)
  set β₀ : ℚ := 1 / ((q : ℚ) ^ 2 - (q : ℚ) + 1)
  have hbeta_le : β ≤ β₀ := by
    simpa only [β, β₀, hK_sum] using cyclic_subgroup_ratio_le_of_minFac_le hK'_lt hq.two_le
      fun s hs hsdvd ↦ Nat.minFac_le_of_dvd hs.two_le
        (dvd_trans hsdvd (Subgroup.card_subgroup_dvd_card H))
  have halpha_le : α ≤ α₀ := by
    dsimp [α, α₀]; rw [hk]; exact prime_pow_div_cyclicElementOrderSum_le hq hp hqp hk_pos
  have halpha_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))]
    exact Nat.cast_le.mpr
      (by rw [← IsCyclic.elementOrderSum_eq P]; exact Monoid.card_le_elementOrderSum P)
  have hq2Q : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hbeta0_le1 : β₀ ≤ 1 := by dsimp [β₀]; rw [div_le_one (by nlinarith)]; nlinarith
  have hsemi : Group.normalizedElementOrderSum G = α + (1 - α) * β := by
    have h := Group.normalizedElementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp
      P.isPGroup hcopH hcompl
    rwa [IsCyclic.normalizedElementOrderSum_eq_one H, mul_one] at h
  have hbound1 : α + (1 - α) * β ≤ α₀ + (1 - α₀) * β₀ := by
    have := mul_le_mul_of_nonneg_left hbeta_le (sub_nonneg.mpr halpha_le1)
    have : (α₀ + (1 - α₀) * β₀) - (α + (1 - α) * β₀) = (α₀ - α) * (1 - β₀) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr halpha_le) (sub_nonneg.mpr hbeta0_le1)]
  have hbound2 : α₀ + (1 - α₀) * β₀ < Nat.nonCyclicElementOrderBound q := by
    dsimp [α₀, β₀]; rw [Nat.nonCyclicElementOrderBound_def]
    have hd1 : (q : ℚ) ^ 2 + (q : ℚ) + 1 ≠ 0 := by positivity
    have hd2 : (q : ℚ) ^ 2 - (q : ℚ) + 1 ≠ 0 := by nlinarith
    have hd3 : (q : ℚ) ^ 4 + (q : ℚ) ^ 2 + 1 ≠ 0 := by positivity
    have hsimp : ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1) +
        (1 - ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1)) * (1 / ((q : ℚ) ^ 2 - (q : ℚ) + 1)) =
        ((q : ℚ) ^ 3 + (q : ℚ) ^ 2 + 1) / ((q : ℚ) ^ 4 + (q : ℚ) ^ 2 + 1) := by
      rw [one_sub_div hd1, div_mul_div_comm, mul_one, div_add_div _ _ hd1 (mul_ne_zero hd1 hd2),
        div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd1 hd2)) hd3]; ring
    rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (((q : ℚ) ^ 2 - 1) * (q : ℚ) + 1) * ((q : ℚ) + 1) * ((q : ℚ) ^ 4 + (q : ℚ) ^ 2 + 1) -
        ((q : ℚ) ^ 3 + (q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 5 + 1) = (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - 1) :=
      by ring
    linarith [mul_pos (by positivity : (0 : ℚ) < (q : ℚ) ^ 2)
      (by nlinarith : (0 : ℚ) < (q : ℚ) ^ 2 - 1)]
  rw [hsemi]; exact lt_of_le_of_lt hbound1 hbound2

private def mulEquivZModMul {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod a) × Multiplicative (ZMod b) ≃* Multiplicative (ZMod (a * b)) :=
  let eProd : Multiplicative (ZMod a × ZMod b) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) :=
    ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2), fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  eProd.symm.trans (ZMod.chineseRemainder hcop).toAddEquiv.toMultiplicative.symm

private lemma exists_isCyclic_normal_sylow_maxPrimeFac {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp_eq : (Nat.card G).maxPrimeFac = p) (hnc : ¬ IsCyclic G)
    (hqp : (Nat.card G).minFac < p)
    (hge : Nat.nonCyclicElementOrderBound (Nat.card G).minFac ≤
      Group.normalizedElementOrderSum G) :
    ∃ P : Sylow p G, IsCyclic P ∧ (P : Subgroup G).Normal := by
  have hn_gt1 := one_lt_natCard_of_not_isCyclic hnc
  set n := Nat.card G; set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn_gt1.ne'; have hp : p.Prime := Fact.out
  by_cases h23 : q = 2 ∧ p = 3
  · rcases h23 with ⟨hq2, hp3⟩
    have hn_ne : n ≠ 0 := by omega
    have hmin2 : n.minFac = 2 := hq2
    have hmax3 : n.maxPrimeFac = 3 := hp_eq.trans hp3
    have hpf_eq : n.primeFactors = {2, 3} := by
      ext r; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hrp, hrdvd, _⟩ ↦ ?_, fun hr ↦ ?_⟩
      · have := hmin2 ▸ Nat.minFac_le_of_dvd hrp.two_le hrdvd
        have := hmax3 ▸ Nat.le_maxPrimeFac hn_ne hrp hrdvd; omega
      · rcases hr with rfl | rfl
        · exact ⟨Nat.prime_two, hmin2 ▸ Nat.minFac_dvd n, hn_ne⟩
        · exact ⟨Nat.prime_three, hmax3 ▸ Nat.maxPrimeFac_dvd, hn_ne⟩
    have hn23 : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn_ne, hpf_eq]
      rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    have ha1 := Nat.prime_two.factorization_pos_of_dvd hn_ne (hmin2 ▸ Nat.minFac_dvd n)
    have hb1 := Nat.prime_three.factorization_pos_of_dvd hn_ne (hmax3 ▸ Nat.maxPrimeFac_dvd)
    have h37 : 37 / 63 ≤ Group.normalizedElementOrderSum G := by
      rw [hq2, Nat.nonCyclicElementOrderBound_two] at hge; linarith
    subst hp3
    exact Group.exists_isCyclic_normal_sylow_three_of_card_eq_two_pow_mul_three_pow
      ha1 hb1 hn23 hnc h37
  · have hbound : ((n : ℚ) / (p : ℚ)) * (Nat.card G : ℚ) < (Monoid.elementOrderSum G : ℚ) := by
      have h1 := hp_eq ▸ Nat.div_mul_sq_lt_cyclicElementOrderSum hn_gt1
      have h2 := one_div_le_nonCyclicElementOrderBound_mul hq hp hqp h23
      have h3 : Nat.nonCyclicElementOrderBound q * (Nat.cyclicElementOrderSum n : ℚ) ≤
          (Monoid.elementOrderSum G : ℚ) := by
        rw [Group.normalizedElementOrderSum_def] at hge
        exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (by omega)))).mp hge
      have hfq_pos : 0 < Nat.nonCyclicElementOrderBound q := by
        rw [Nat.nonCyclicElementOrderBound_def]
        have : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
        exact div_pos (mul_pos (by nlinarith) (by positivity)) (by positivity)
      have hmul : ((n : ℚ) / (p : ℚ)) * (n : ℚ) ≤
          Nat.nonCyclicElementOrderBound q * (((q : ℚ) / ((p : ℚ) + 1)) * (n : ℚ) ^ 2) := by
        rw [(by ring : ((n : ℚ) / p) * n = (1 / (p : ℚ)) * (n : ℚ) ^ 2), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      exact lt_of_le_of_lt hmul (lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hfq_pos) h3)
    obtain ⟨x, hx⟩ := Monoid.exists_orderOf_gt_of_lt_elementOrderSum hbound
    have hx_nat : n < p * orderOf x := by
      have h1 := (div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hx
      rw [mul_comm] at h1; exact_mod_cast h1
    have hC_idx : (Subgroup.zpowers x).index < p := by
      have hlag : orderOf x * (Subgroup.zpowers x).index = n := by
        rw [← Nat.card_zpowers x]; exact (Subgroup.zpowers x).card_mul_index
      nlinarith [orderOf_pos x]
    obtain ⟨P, -, hP_cyc, hP_norm⟩ :=
      Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt (p := p)
        (C := Subgroup.zpowers x) hC_idx
    exact ⟨P, hP_cyc, hP_norm⟩

private lemma lift_mulEquiv_of_central_sylow {G : Type*} [Group G] [Finite G]
    {q p m' : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hqp : q < p) (hP_cent : (P : Subgroup G) ≤ Subgroup.center G)
    (hm'_card : Nat.card (G ⧸ (P : Subgroup G)) = q ^ 2 * m')
    (hm'_cop : m'.Coprime q.factorial)
    (eQ : (G ⧸ (P : Subgroup G)) ≃*
      (Multiplicative (ZMod q) × Multiplicative (ZMod q)) × Multiplicative (ZMod m')) :
    ∃ m : ℕ, Nat.card G = q ^ 2 * m ∧ m.Coprime q.factorial ∧
      Nonempty (G ≃* (Multiplicative (ZMod q) × Multiplicative (ZMod q)) ×
        Multiplicative (ZMod m)) := by
  have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  obtain ⟨H, ⟨eH⟩, hcompl, -⟩ := exists_complement_mulEquiv_quotient P
  have hH_norm : H.Normal := ⟨fun h hh g ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := hcompl.surjective g
    have hx_comm : ∀ z : G, (x : G) * z = z * (x : G) :=
      fun z ↦ (Subgroup.mem_center_iff.mp (hP_cent x.property) z).symm
    have hconj : g * h * g⁻¹ = (y : G) * h * (y : G)⁻¹ := by
      calc g * h * g⁻¹
          = (x : G) * ((y : G) * h * (y : G)⁻¹) * (x : G)⁻¹ := by
            rw [hxy.symm, mul_inv_rev]; group
        _ = (y : G) * h * (y : G)⁻¹ := by rw [hx_comm, mul_inv_cancel_right]
    rw [hconj]; exact H.mul_mem (H.mul_mem y.property hh) (H.inv_mem y.property)⟩
  have hcop_P_fac : (Nat.card (P : Subgroup G)).Coprime q.factorial := by
    rw [hk]; exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      not_le.mpr hqp (hp.dvd_factorial.mp hdvd)).pow_left k
  have hcop_P_m' : (Nat.card (P : Subgroup G)).Coprime m' := by
    have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
      rw [hk]; exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
    exact hcop_idx.coprime_dvd_right
      (by rw [Subgroup.index_eq_card]; exact ⟨q ^ 2, by rw [hm'_card, mul_comm]⟩)
  let eG : G ≃* P × H := (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm
  let eP : P ≃* Multiplicative (ZMod (Nat.card (P : Subgroup G))) :=
    (zmodCyclicMulEquiv ‹IsCyclic P›).symm
  let eFinal := eG.trans ((eP.prodCongr (eH.trans eQ)).trans
    (MulEquiv.prodComm.trans (MulEquiv.prodAssoc.trans
      ((MulEquiv.refl _).prodCongr (MulEquiv.prodComm.trans (mulEquivZModMul hcop_P_m'))))))
  have hlag : Nat.card (P : Subgroup G) * Nat.card (G ⧸ (P : Subgroup G)) = Nat.card G := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  exact ⟨Nat.card (P : Subgroup G) * m', by rw [← hlag, hm'_card]; ring,
    hcop_P_fac.mul_left hm'_cop, ⟨eFinal⟩⟩

end InductiveHelpers

/-! ### Herzog--Longobardi--Maj Main Theorem and Corollaries -/

section MainTheorem

private theorem nonCyclic_bound_and_eq.{u} :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → ¬ IsCyclic G →
      Group.normalizedElementOrderSum G ≤ Nat.nonCyclicElementOrderBound n.minFac ∧
        (Group.normalizedElementOrderSum G = Nat.nonCyclicElementOrderBound n.minFac →
          ∃ m : ℕ, n = n.minFac ^ 2 * m ∧ Nat.Coprime m n.minFac.factorial ∧
            Nonempty (G ≃* (Multiplicative (ZMod n.minFac) ×
              Multiplicative (ZMod n.minFac)) × Multiplicative (ZMod m))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hnc
    have hn_gt1 : 1 < n := hcard ▸ one_lt_natCard_of_not_isCyclic hnc
    set q := n.minFac; set p := n.maxPrimeFac
    have hq : q.Prime := Nat.minFac_prime hn_gt1.ne'
    have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn_gt1
    have : Fact p.Prime := ⟨hp⟩
    rcases eq_or_lt_of_le (Nat.minFac_le_of_dvd hp.two_le Nat.maxPrimeFac_dvd) with hqp | hqp
    · have hpow : n = q ^ n.factorization q :=
        Nat.eq_minFac_pow_of_minFac_eq_maxPrimeFac hn_gt1 hqp
      set k := n.factorization q
      have hk2 : 2 ≤ k := by
        by_contra hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with hk0 | hk1
        · rw [hk0, pow_zero] at hpow; omega
        · rw [hk1, pow_one] at hpow; have : Fact q.Prime := ⟨hq⟩
          exact hnc (isCyclic_of_prime_card (hcard.trans hpow))
      rcases eq_or_lt_of_le hk2 with hk_eq | hk_gt
      · have hcard2 : Nat.card G = q ^ 2 := by rw [hcard, hpow, ← hk_eq]
        refine ⟨(normalizedElementOrderSum_eq_of_card_eq_prime_sq hq hcard2 hnc).le, fun _ ↦ ?_⟩
        obtain ⟨e⟩ := mulEquiv_zmod_prime_prod_of_card_eq_prime_sq hq hcard2 hnc
        let e1 : (Multiplicative (ZMod q) × Multiplicative (ZMod q)) ≃*
            (Multiplicative (ZMod q) × Multiplicative (ZMod q)) × Multiplicative (ZMod 1) :=
          ⟨⟨fun x ↦ (x, 1), Prod.fst, fun _ ↦ rfl,
            fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 y)⟩,
            fun _ _ ↦ Prod.ext rfl (one_mul 1).symm⟩
        exact ⟨1, by rw [hpow, ← hk_eq, mul_one], Nat.coprime_one_left _, ⟨e.trans e1⟩⟩
      · have hlt := normalizedElementOrderSum_lt_of_card_eq_prime_pow hq (by omega)
          (hcard.trans hpow) hnc
        exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
    · by_cases hlt : Group.normalizedElementOrderSum G < Nat.nonCyclicElementOrderBound q
      · exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
      · have hge : Nat.nonCyclicElementOrderBound q ≤ Group.normalizedElementOrderSum G :=
          not_lt.mp hlt
        obtain ⟨P, hP_cyc, hP_norm⟩ := exists_isCyclic_normal_sylow_maxPrimeFac (p := p)
          (by rw [hcard]) hnc (by rw [hcard]; exact hqp) (by rw [hcard]; exact hge)
        by_cases hQ_cyc : IsCyclic (G ⧸ (P : Subgroup G))
        · exfalso
          have hlt' := normalizedElementOrderSum_lt_of_cyclic_sylow_quotient P hnc hQ_cyc
            (by rw [hcard]; exact hqp)
          rw [hcard] at hlt'; linarith
        · set Q := G ⧸ (P : Subgroup G)
          have hP_gt1 : 1 < Nat.card (P : Subgroup G) := by
            rw [P.card_eq_multiplicity, hcard]
            have := hp.factorization_pos_of_dvd (by omega) Nat.maxPrimeFac_dvd
            exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
          have hlag : Nat.card (P : Subgroup G) * Nat.card Q = n := by
            rw [← Subgroup.index_eq_card, Subgroup.card_mul_index, hcard]
          have hQ_lt : Nat.card Q < n := by nlinarith [Nat.card_pos (α := Q)]
          obtain ⟨hQ_le, hQ_eq⟩ := ih (Nat.card Q) hQ_lt Q rfl hQ_cyc
          set q' := (Nat.card Q).minFac
          have hq' : q'.Prime := Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hQ_cyc).ne'
          have hq_le_q' : q ≤ q' := Nat.minFac_le_of_dvd hq'.two_le
            (dvd_trans (Nat.minFac_dvd _) ⟨Nat.card (P : Subgroup G), by rw [← hlag, mul_comm]⟩)
          have hfq'_le : Nat.nonCyclicElementOrderBound q' ≤ Nat.nonCyclicElementOrderBound q := by
            rcases eq_or_lt_of_le hq_le_q' with heq | hlt'
            · rw [heq]
            · exact (Nat.nonCyclicElementOrderBound_lt_nonCyclicElementOrderBound hq.two_le hlt').le
          have hsylow_le := Sylow.normalizedElementOrderSum_le_quotient P
          refine ⟨le_trans hsylow_le (le_trans hQ_le hfq'_le), fun _ ↦ ?_⟩
          have hq'_eq : q' = q := by
            by_contra hne
            linarith [Nat.nonCyclicElementOrderBound_lt_nonCyclicElementOrderBound hq.two_le
              (lt_of_le_of_ne hq_le_q' (Ne.symm hne))]
          have hP_cent : (P : Subgroup G) ≤ Subgroup.center G :=
            (Sylow.normalizedElementOrderSum_eq_quotient_iff_le_center P).mp
              (le_antisymm hsylow_le (by linarith))
          obtain ⟨m', hm'_card, hm'_cop, ⟨eQ⟩⟩ :=
            hQ_eq (le_antisymm hQ_le (by rw [hq'_eq]; linarith))
          rw [hq'_eq] at hm'_card hm'_cop eQ
          simpa [hcard] using lift_mulEquiv_of_central_sylow P hqp hP_cent hm'_card hm'_cop eQ

/-- **Herzog--Longobardi--Maj Exact Non-Cyclic Bound**: every non-cyclic finite group $G$ satisfies
$\psi'(G) \le f(\mathrm{minFac}(|G|))$. -/
theorem Group.normalizedElementOrderSum_le_nonCyclicElementOrderBound {G : Type*} [Group G]
    [Finite G] (hnc : ¬ IsCyclic G) :
    Group.normalizedElementOrderSum G ≤ Nat.nonCyclicElementOrderBound (Nat.card G).minFac :=
  (nonCyclic_bound_and_eq (Nat.card G) G rfl hnc).1

/-- Equality characterization in the Herzog--Longobardi--Maj bound: a non-cyclic finite group $G$
attains $\psi'(G) = f(q)$ ($q = \mathrm{minFac}(|G|)$) if and only if
$G \simeq^* (C_q \times C_q) \times C_m$ with $|G| = q^2 m$ and $\gcd(m, q!) = 1$. -/
theorem Group.normalizedElementOrderSum_eq_nonCyclicElementOrderBound_iff {G : Type*} [Group G]
    [Finite G] (hnc : ¬ IsCyclic G) :
    Group.normalizedElementOrderSum G = Nat.nonCyclicElementOrderBound (Nat.card G).minFac ↔
      ∃ m : ℕ, Nat.card G = (Nat.card G).minFac ^ 2 * m ∧
        Nat.Coprime m (Nat.card G).minFac.factorial ∧
        Nonempty (G ≃* (Multiplicative (ZMod (Nat.card G).minFac) ×
          Multiplicative (ZMod (Nat.card G).minFac)) × Multiplicative (ZMod m)) := by
  refine ⟨(nonCyclic_bound_and_eq (Nat.card G) G rfl hnc).2, ?_⟩
  rintro ⟨m, hcard, hcop_fac, ⟨e⟩⟩
  set q := (Nat.card G).minFac; have hn_gt1 := one_lt_natCard_of_not_isCyclic hnc
  have hq : q.Prime := Nat.minFac_prime hn_gt1.ne'
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero] at hcard; omega
  have : NeZero q := ⟨hq.ne_zero⟩; have : NeZero m := ⟨hm_ne⟩
  have hcop_q2_m : (q ^ 2).Coprime m :=
    (hcop_fac.coprime_dvd_right (Nat.dvd_factorial hq.pos le_rfl)).symm.pow_left 2
  have hcard1 : Nat.card (Multiplicative (ZMod q) × Multiplicative (ZMod q)) = q ^ 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card q, sq]
  have hcard2 : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card m]
  rw [Group.normalizedElementOrderSum_congr e,
    Group.normalizedElementOrderSum_prod_of_coprime (by rwa [hcard1, hcard2]),
    Group.normalizedElementOrderSum_zmod_prime_prod hq,
    Group.normalizedElementOrderSum_multiplicative_zmod m, mul_one]

/-- Every non-cyclic finite group $G$ satisfies $\psi'(G) \le 7 / 11$. -/
theorem Group.normalizedElementOrderSum_le_seven_div_eleven {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) : Group.normalizedElementOrderSum G ≤ 7 / 11 :=
  (Group.normalizedElementOrderSum_le_nonCyclicElementOrderBound hnc).trans
    (Nat.nonCyclicElementOrderBound_le_seven_div_eleven
      (Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hnc).ne').two_le)

/-- A finite group $G$ satisfies $\psi'(G) = 7 / 11$ if and only if
$G \simeq^* (C_2 \times C_2) \times C_m$ with $m$ odd and $|G| = 4 m$. -/
theorem Group.normalizedElementOrderSum_eq_seven_div_eleven_iff (G : Type*) [Group G] [Finite G] :
    Group.normalizedElementOrderSum G = 7 / 11 ↔
      ∃ m : ℕ, Odd m ∧ Nat.card G = 4 * m ∧
        Nonempty (G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m)) := by
  constructor
  · intro heq
    have hnc : ¬ IsCyclic G := fun _ ↦ by
      rw [IsCyclic.normalizedElementOrderSum_eq_one G] at heq; norm_num at heq
    have hmin2 : (Nat.card G).minFac = 2 := by
      have hge2 := (Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hnc).ne').two_le
      by_contra hne
      have hlt := Nat.nonCyclicElementOrderBound_lt_nonCyclicElementOrderBound le_rfl
        (lt_of_le_of_ne hge2 (Ne.symm hne))
      rw [Nat.nonCyclicElementOrderBound_two] at hlt
      linarith [Group.normalizedElementOrderSum_le_nonCyclicElementOrderBound hnc]
    have heq' : Group.normalizedElementOrderSum G =
        Nat.nonCyclicElementOrderBound (Nat.card G).minFac := by
      rw [heq, hmin2, Nat.nonCyclicElementOrderBound_two]
    obtain ⟨m, hcard, hcop, e⟩ :=
      (Group.normalizedElementOrderSum_eq_nonCyclicElementOrderBound_iff hnc).mp heq'
    rw [hmin2] at hcard hcop e
    have hodd : Odd m := Nat.odd_iff.mpr (by
      have hcop2 : m.Coprime 2 := by simpa [Nat.factorial] using hcop
      have hndvd : ¬ 2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm
      omega)
    exact ⟨m, hodd, by simpa using hcard, e⟩
  · rintro ⟨m, hodd, hcard, ⟨e⟩⟩
    have hnc : ¬ IsCyclic G := fun _ ↦ Group.not_isCyclic_zmod_prime_prod Nat.prime_two
      (isCyclic_of_surjective ((MonoidHom.fst _ _).comp e.toMonoidHom)
        (Prod.fst_surjective.comp e.surjective))
    have hmin2 : (Nat.card G).minFac = 2 :=
      minFac_eq_two_of_two_dvd (one_lt_natCard_of_not_isCyclic hnc) ⟨2 * m, by linarith⟩
    have hcop : Nat.Coprime m (Nat.card G).minFac.factorial := by
      rw [hmin2, (by decide : Nat.factorial 2 = 2)]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
        (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)).symm
    have heq := (Group.normalizedElementOrderSum_eq_nonCyclicElementOrderBound_iff hnc).mpr
      ⟨m, by rw [hmin2]; linarith, hcop, by rw [hmin2]; exact ⟨e⟩⟩
    rwa [hmin2, Nat.nonCyclicElementOrderBound_two] at heq

/-- Every non-cyclic finite group $G$ satisfies $\psi'(G) < 1 / (\mathrm{minFac}(|G|) - 1)$. -/
theorem Group.normalizedElementOrderSum_lt_one_div_minFac_sub_one {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) :
    Group.normalizedElementOrderSum G < 1 / (((Nat.card G).minFac : ℚ) - 1) :=
  (Group.normalizedElementOrderSum_le_nonCyclicElementOrderBound hnc).trans_lt
    (Nat.Prime.nonCyclicElementOrderBound_lt_one_div_sub_one
      (Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hnc).ne'))

/-- Every non-cyclic finite group $G$ with $\psi'(G) \ge 1 / 2$ has $\mathrm{minFac}(|G|) = 2$. -/
theorem Group.minFac_card_eq_two_of_not_isCyclic_of_one_half_le {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (hle : 1 / 2 ≤ Group.normalizedElementOrderSum G) :
    (Nat.card G).minFac = 2 := by
  have hge2 := (Nat.minFac_prime (one_lt_natCard_of_not_isCyclic hnc).ne').two_le
  have hlt := lt_of_le_of_lt hle (Group.normalizedElementOrderSum_lt_one_div_minFac_sub_one hnc)
  have hpos : (0 : ℚ) < ((Nat.card G).minFac : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Nat.card G).minFac := by exact_mod_cast hge2
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos] at hlt
  have hlt3 : (Nat.card G).minFac < 3 := by
    exact_mod_cast (by linarith : ((Nat.card G).minFac : ℚ) < 3)
  omega

/-- Every non-cyclic finite group $G$ with $\psi'(G) \ge 1 / 2$ has even order. -/
theorem Group.two_dvd_card_of_not_isCyclic_of_one_half_le {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (hle : 1 / 2 ≤ Group.normalizedElementOrderSum G) :
    2 ∣ Nat.card G := by
  rw [← Group.minFac_card_eq_two_of_not_isCyclic_of_one_half_le hnc hle]
  exact Nat.minFac_dvd (Nat.card G)

end MainTheorem

/-! ### Concrete `[Nontrivial]` Non-Cyclic Witnesses -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` non-cyclic witness attaining the universal bound $f(2) = 7 / 11$. -/
theorem Group.normalizedElementOrderSum_zmod_two_prod_eq_bound :
    Group.normalizedElementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 / 11 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  ⟨Group.normalizedElementOrderSum_kleinFour, Group.not_isCyclic_zmod_prime_prod Nat.prime_two⟩

/-- Concrete `[Nontrivial]` non-cyclic witness attaining $f(3) = 25 / 61$. -/
theorem Group.normalizedElementOrderSum_zmod_three_prod :
    Group.normalizedElementOrderSum (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 25 / 61 ∧
      ¬ IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :=
  ⟨by rw [Group.normalizedElementOrderSum_zmod_prime_prod Nat.prime_three,
        Nat.nonCyclicElementOrderBound_three],
    Group.not_isCyclic_zmod_prime_prod Nat.prime_three⟩

end ConcreteWitnesses
