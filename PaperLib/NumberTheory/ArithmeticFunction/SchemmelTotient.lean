module

public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Data.ZMod.Units

/-!
# Schemmel's $k$-Totient Function

This module develops **Schemmel's $k$-totient function** $S_k(n)$, counting residue classes
$a \in \mathbb{Z}/n\mathbb{Z}$ ($n \neq 0$) such that the $k$ consecutive shifted classes
$a, a + 1, \dots, a + k - 1$ are all units in $\mathbb{Z}/n\mathbb{Z}$ (with $S_k(0) = 0$).
Introduced by V.~Schemmel (1869), this family simultaneously generalizes Euler's totient ($k = 1$),
the unit-shift totient (`Nat.unitShiftTotient`, $k = 2$), and the count of coprime triples
$(a - 1, a, a + 1)$ modulo $n$ ($k = 3$).

## Main declarations

- `Nat.schemmelTotient`, `Nat.schemmelTotient_def`, `Nat.schemmelTotient_apply_ne_zero`:
  Schemmel's $k$-totient function $S_k(n)$ and its defining `Nat.card` formulas.
- `Nat.schemmelTotient_zero_right`, `Nat.schemmelTotient_one_right`,
  `Nat.schemmelTotient_zero_left`, `Nat.schemmelTotient_one_left`,
  `Nat.schemmelTotient_two_left`, `Nat.schemmelTotient_three_eq_natCard_units`: boundary values
  and specializations at $k = 0, 1, 2, 3$.
- `Nat.schemmelTotient_antitone_left`, `Nat.schemmelTotient_le_totient`,
  `Nat.schemmelTotient_le_self`, `Nat.schemmelTotient_lt_totient`: monotonicity in $k$ and
  comparisons with `Nat.totient`.
- `Nat.schemmelTotient_eq_card_filter_range`, `Nat.schemmelTotient_eq_card_filter_Icc`:
  computable finite-interval characterizations over `Finset.range n` and `Finset.Icc 1 n`.
- `Nat.schemmelTotient_mul`, `ArithmeticFunction.schemmelTotient`,
  `ArithmeticFunction.isMultiplicative_schemmelTotient`: coprime multiplicativity via
  `ZMod.chineseRemainder` and arithmetic-function packaging in `ArithmeticFunction ℕ`.
- `Nat.schemmelTotient_prime_pow`, `Nat.schemmelTotient_prime`,
  `Nat.schemmelTotient_eq_prod_factorization`, `Nat.schemmelTotient_mul_prod_primeFactors`,
  `Nat.schemmelTotient_mul_prod_primeFactors_sub_one`: prime-power formula $p^{r-1}(p - k)$ and
  factorization identities.
- `Nat.cast_schemmelTotient_eq_mul_prod`, `Nat.cast_schemmelTotient_div_totient`: Euler-product
  and totient-ratio identities over any characteristic-zero field $R$.
- `Nat.schemmelTotient_gcd_mul_schemmelTotient_mul`, `Nat.schemmelTotient_super_multiplicative`,
  `Nat.schemmelTotient_dvd_of_dvd`, `Nat.schemmelTotient_pow`: general multiplicative,
  divisibility, and power-scaling laws.
- `Nat.schemmelTotient_pos_iff`, `Nat.schemmelTotient_eq_zero_iff`,
  `Nat.schemmelTotient_three_pos_iff`, `Nat.schemmelTotient_three_eq_zero_iff`,
  `Nat.schemmelTotient_two_odd_iff`, `Nat.even_schemmelTotient_of_odd`: positivity, vanishing,
  parity criteria, and concrete witnesses at $k = 3$.

## References

* Sergiy Koshkin, Jaeho Lee, *Panmagic permutations and N-ary groups*, arXiv:2606.22221 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

section SchemmelTotient

/-- Schemmel's $k$-totient function $S_k(n)$, equal to $0$ at $n = 0$ and otherwise counting
residue classes $a \in \mathbb{Z}/n\mathbb{Z}$ such that $a + i$ is a unit in
$\mathbb{Z}/n\mathbb{Z}$ for every $i < k$. -/
noncomputable def schemmelTotient (k n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {a : ZMod n // ∀ i : Fin k, IsUnit (a + (i : ZMod n))}

/-- Unfolded `if`-and-`Nat.card` definition of `Nat.schemmelTotient`. -/
theorem schemmelTotient_def (k n : ℕ) :
    schemmelTotient k n =
      if n = 0 then 0 else Nat.card {a : ZMod n // ∀ i : Fin k, IsUnit (a + (i : ZMod n))} := by
  rfl

/-- Unfolded `Nat.card` expression for `Nat.schemmelTotient k n` when `n ≠ 0`. -/
theorem schemmelTotient_apply_ne_zero {k n : ℕ} (hn : n ≠ 0) :
    schemmelTotient k n = Nat.card {a : ZMod n // ∀ i : Fin k, IsUnit (a + (i : ZMod n))} := by
  rw [schemmelTotient_def, ite_eq_right hn]

/-- At modulus $0$, `schemmelTotient k 0 = 0` for every $k$. -/
@[simp]
theorem schemmelTotient_zero_right (k : ℕ) : schemmelTotient k 0 = 0 := by
  rw [schemmelTotient_def, ite_eq_left rfl]

/-- At modulus $1$, `ZMod 1` is subsingleton and `schemmelTotient k 1 = 1` for every $k$. -/
@[simp]
theorem schemmelTotient_one_right (k : ℕ) : schemmelTotient k 1 = 1 := by
  rw [schemmelTotient_apply_ne_zero one_ne_zero]
  exact Nat.card_of_subsingleton
    ⟨0, fun i ↦ by rw [Subsingleton.elim ((0 : ZMod 1) + (i : ZMod 1)) 1]; exact isUnit_one⟩

/-- At step count $k = 0$, every residue class satisfies the vacuous unit condition, so
`schemmelTotient 0 n = n`. -/
@[simp]
theorem schemmelTotient_zero_left (n : ℕ) : schemmelTotient 0 n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let _ : NeZero n := ⟨hn⟩
    rw [schemmelTotient_apply_ne_zero hn]
    have e : {a : ZMod n // ∀ i : Fin 0, IsUnit (a + (i : ZMod n))} ≃ ZMod n :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, fun i ↦ Fin.elim0 i⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]

/-- At $k = 1$, Schemmel's totient coincides with Euler's totient:
`schemmelTotient 1 n = n.totient`. -/
theorem schemmelTotient_one_left (n : ℕ) : schemmelTotient 1 n = n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let _ : NeZero n := ⟨hn⟩
    rw [schemmelTotient_apply_ne_zero hn, ← ZMod.card_units_eq_totient,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦
          let ha0 : IsUnit a := by simpa using ha 0
          ha0.unit
        invFun := fun u ↦ ⟨(u : ZMod n), fun i ↦ by
          rw [Fin.eq_zero i]
          simp [u.isUnit]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Units.ext rfl }

/-- At $k = 2$, Schemmel's totient coincides with the unit-shift totient:
`schemmelTotient 2 n = n.unitShiftTotient`. -/
theorem schemmelTotient_two_left (n : ℕ) : schemmelTotient 2 n = n.unitShiftTotient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [schemmelTotient_apply_ne_zero hn, unitShiftTotient_def]
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦
          let h1 : IsUnit (a + 1) := by simpa using ha 1
          ⟨h1.unit, by
            have h0 : IsUnit a := by simpa using ha 0
            simpa [h1.unit_spec] using h0⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨(u : ZMod n) - 1, fun i ↦ by
            match i with
            | ⟨0, _⟩ => simp [hu]
            | ⟨1, _⟩ => simp [u.isUnit]⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by simp [IsUnit.unit_spec])
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (Units.ext (by simp)) }

/-- At $k = 3$ and $n \neq 0$, `schemmelTotient 3 n` counts units
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$ such that both $a - 1$ and $a + 1$ are units in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem schemmelTotient_three_eq_natCard_units {n : ℕ} (hn : n ≠ 0) :
    schemmelTotient 3 n =
      Nat.card {a : (ZMod n)ˣ // IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1)} := by
  rw [schemmelTotient_apply_ne_zero hn]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        let h1 : IsUnit (x + 1) := by simpa using hx 1
        ⟨h1.unit, by
          have h0 : IsUnit x := by simpa using hx 0
          simpa [h1.unit_spec] using h0,
          by
          have h2 : IsUnit (x + 2) := by simpa using hx 2
          simpa [h1.unit_spec, add_assoc, one_add_one_eq_two] using h2⟩
      invFun := fun ⟨a, ha_sub, ha_add⟩ ↦
        ⟨(a : ZMod n) - 1, fun i ↦ by
          match i with
          | ⟨0, _⟩ => simp [ha_sub]
          | ⟨1, _⟩ => simp [a.isUnit]
          | ⟨2, _⟩ =>
            have h2 : ((a : ZMod n) - 1) + ((⟨2, by decide⟩ : Fin 3) : ZMod n) =
                (a : ZMod n) + 1 := by
              change (a : ZMod n) - 1 + ((2 : ℕ) : ZMod n) = (a : ZMod n) + 1
              rw [Nat.cast_ofNat]
              ring
            rw [h2]
            exact ha_add⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp [IsUnit.unit_spec])
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Units.ext (by simp)) }

/-- Antitonicity of `schemmelTotient` in the step count $k$: if `k₁ ≤ k₂`, then
`schemmelTotient k₂ n ≤ schemmelTotient k₁ n`. -/
theorem schemmelTotient_antitone_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    schemmelTotient k₂ n ≤ schemmelTotient k₁ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let _ : NeZero n := ⟨hn⟩
    rw [schemmelTotient_apply_ne_zero hn, schemmelTotient_apply_ne_zero hn]
    exact Nat.card_le_card_of_injective
      (fun a ↦ ⟨a.val, fun i ↦ a.property (Fin.castLE hk i)⟩)
      fun a₁ a₂ h ↦ Subtype.ext (by cases a₁; cases a₂; injection h)

/-- For $1 \le k$, Schemmel's totient is bounded above by Euler's totient:
`schemmelTotient k n ≤ n.totient`. -/
theorem schemmelTotient_le_totient {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    schemmelTotient k n ≤ n.totient :=
  (schemmelTotient_antitone_left hk n).trans_eq (schemmelTotient_one_left n)

/-- For all $k, n \in \mathbb{N}$, `schemmelTotient k n ≤ n`. -/
theorem schemmelTotient_le_self (k n : ℕ) : schemmelTotient k n ≤ n := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (schemmelTotient_le_totient (Nat.pos_of_ne_zero hk) n).trans (Nat.totient_le n)

/-- Computable `Finset.range` characterization of `schemmelTotient`: for all $k, n \in \mathbb{N}$,
`schemmelTotient k n = #{a ∈ Finset.range n | ∀ i : Fin k, Nat.Coprime (a + i) n}`. -/
theorem schemmelTotient_eq_card_filter_range (k n : ℕ) :
    schemmelTotient k n =
      ((Finset.range n).filter (fun a ↦ ∀ i : Fin k, Nat.Coprime (a + i) n)).card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let _ : NeZero n := ⟨hn⟩
    rw [schemmelTotient_apply_ne_zero hn, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val, by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨ZMod.val_lt a, fun i ↦ ?_⟩
          have hunit := ha i
          have hcast : ((a.val + (i : ℕ) : ℕ) : ZMod n) = a + (i : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          exact (ZMod.isUnit_iff_coprime (a.val + i) n).mp (hcast ▸ hunit)⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨(a : ZMod n), fun i ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at ha
          have hunit := (ZMod.isUnit_iff_coprime (a + i) n).mpr (ha.2 i)
          simpa [Nat.cast_add] using hunit⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (ZMod.natCast_zmod_val a)
        right_inv := fun ⟨a, ha⟩ ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at ha
          exact Subtype.ext (ZMod.val_natCast_of_lt ha.1) }

/-- Computable `Finset.Icc 1 n` characterization of `schemmelTotient`: for all
$k, n \in \mathbb{N}$,
`schemmelTotient k n = #{a ∈ Finset.Icc 1 n | ∀ i : Fin k, Nat.Coprime (a + i) n}`. -/
theorem schemmelTotient_eq_card_filter_Icc (k n : ℕ) :
    schemmelTotient k n =
      ((Finset.Icc 1 n).filter (fun a ↦ ∀ i : Fin k, Nat.Coprime (a + i) n)).card := by
  rw [schemmelTotient_eq_card_filter_range]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine Finset.card_bij (fun a _ ↦ if a = 0 then n else a) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨har, hcop⟩
      have halt : a < n := Finset.mem_range.mp har
      rw [Finset.mem_filter, Finset.mem_Icc]
      split_ifs with h0
      · subst h0
        refine ⟨⟨hn_pos, le_rfl⟩, fun i ↦ ?_⟩
        simpa [Nat.coprime_add_self_left] using hcop i
      · exact ⟨⟨Nat.pos_of_ne_zero h0, halt.le⟩, hcop⟩
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 : a₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      split_ifs at h with h10 h20
      · exact h10.trans h20.symm
      · omega
      · omega
      · exact h
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, hcop⟩
      rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, hbn⟩
      rcases eq_or_lt_of_le hbn with rfl | hblt
      · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_pos, fun i ↦ ?_⟩, ?_⟩
        · simpa [Nat.coprime_add_self_left] using hcop i
        · simp
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hblt, hcop⟩, ?_⟩
        rw [ite_eq_right (Nat.ne_of_gt hb1)]

/-- Coprime multiplicativity of `Nat.schemmelTotient`: if `m.Coprime n`, then
`schemmelTotient k (m * n) = schemmelTotient k m * schemmelTotient k n`. -/
theorem schemmelTotient_mul {k m n : ℕ} (h : m.Coprime n) :
    schemmelTotient k (m * n) = schemmelTotient k m * schemmelTotient k n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      rw [schemmelTotient_apply_ne_zero hmn, schemmelTotient_apply_ne_zero hm,
        schemmelTotient_apply_ne_zero hn, ← Nat.card_prod]
      let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
      have he_isUnit : ∀ z : ZMod (m * n), IsUnit (e z) ↔ IsUnit z := fun z ↦
        ⟨fun hz ↦ e.symm_apply_apply z ▸ e.symm.toRingHom.isUnit_map hz, e.toRingHom.isUnit_map⟩
      have he_shift : ∀ (a : ZMod (m * n)) (i : Fin k),
          e (a + (i : ZMod (m * n))) = ((e a).1 + (i : ZMod m), (e a).2 + (i : ZMod n)) :=
        fun a i ↦ by
          rw [map_add, map_natCast]
          rfl
      refine Nat.card_congr
        { toFun := fun ⟨a, ha⟩ ↦
            ⟨⟨(e a).1, fun i ↦ by
              have hmap : IsUnit (e (a + (i : ZMod (m * n)))) := (he_isUnit _).mpr (ha i)
              rw [he_shift, Prod.isUnit_iff] at hmap
              exact hmap.1⟩,
             ⟨(e a).2, fun i ↦ by
              have hmap : IsUnit (e (a + (i : ZMod (m * n)))) := (he_isUnit _).mpr (ha i)
              rw [he_shift, Prod.isUnit_iff] at hmap
              exact hmap.2⟩⟩
          invFun := fun ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩ ↦
            ⟨e.symm (a₁, a₂), fun i ↦ by
              rw [← he_isUnit, he_shift, e.apply_symm_apply, Prod.isUnit_iff]
              exact ⟨h₁ i, h₂ i⟩⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
          right_inv := fun ⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩ ↦ by ext <;> simp }

end SchemmelTotient

end Nat

namespace ArithmeticFunction

/-- Schemmel's $k$-totient function $S_k \in \mathcal{A}(\mathbb{N})$ given by
`Nat.schemmelTotient k`. -/
noncomputable def schemmelTotient (k : ℕ) : ArithmeticFunction ℕ where
  toFun := Nat.schemmelTotient k
  map_zero' := Nat.schemmelTotient_zero_right k

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.schemmelTotient`. -/
theorem schemmelTotient_def (k : ℕ) :
    schemmelTotient k = ⟨Nat.schemmelTotient k, Nat.schemmelTotient_zero_right k⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.schemmelTotient` at `n : ℕ`. -/
@[simp, grind =]
theorem schemmelTotient_apply (k n : ℕ) : schemmelTotient k n = Nat.schemmelTotient k n := by rfl

/-- `ArithmeticFunction.schemmelTotient k` is a multiplicative arithmetic function for every
`k : ℕ`. -/
@[arith_mult]
theorem isMultiplicative_schemmelTotient (k : ℕ) : (schemmelTotient k).IsMultiplicative :=
  ⟨Nat.schemmelTotient_one_right k, fun h ↦ Nat.schemmelTotient_mul h⟩

/-- At $k = 2$, `ArithmeticFunction.schemmelTotient 2` equals
`ArithmeticFunction.unitShiftTotient`. -/
theorem schemmelTotient_two : schemmelTotient 2 = unitShiftTotient := by
  ext n
  simp [Nat.schemmelTotient_two_left]

end ArithmeticFunction

namespace Nat

section PrimePowerAndProducts

/-- Closed-form prime-power evaluation of `Nat.schemmelTotient`: for a prime $p$ and $r > 0$,
`schemmelTotient k (p ^ r) = p ^ (r - 1) * (p - k)` (which equals $0$ when $p \le k$). -/
theorem schemmelTotient_prime_pow {k p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    schemmelTotient k (p ^ r) = p ^ (r - 1) * (p - k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let _ : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
  have hpr : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  let π : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)
  have hpi_cast : ∀ x : ZMod (p ^ r), π x = (x.val : ZMod p) := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hisUnit_iff : ∀ x : ZMod (p ^ r), IsUnit x ↔ π x ≠ 0 := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, hpi_cast, ne_eq, ZMod.natCast_eq_zero_iff]
  have hpi_shift : ∀ (x : ZMod (p ^ r)) (i : Fin k),
      π (x + (i : ZMod (p ^ r))) = π x + (i : ZMod p) := fun x i ↦ by
    rw [map_add, map_natCast]
  let S := {u : ZMod p // ∀ i : Fin k, u + (i : ZMod p) ≠ 0}
  have e1 : {x : ZMod (p ^ r) // ∀ i : Fin k, IsUnit (x + (i : ZMod (p ^ r)))} ≃
      {x : ZMod (p ^ r) // ∀ i : Fin k, π x + (i : ZMod p) ≠ 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ by
        rw [← hpi_shift]
        exact (hisUnit_iff _).mp (hx i)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ by
        rw [hisUnit_iff, hpi_shift]
        exact hx i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpi_lift : ∀ (u : ZMod p) (q : ZMod (p ^ (r - 1))),
      π ((u.val + p * q.val : ℕ) : ZMod (p ^ r)) = u := fun u q ↦ by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hlt_sum : ∀ (u : ZMod p) (q : ZMod (p ^ (r - 1))), u.val + p * q.val < p ^ r :=
    fun u q ↦ by
      have h1 : u.val < p := ZMod.val_lt u
      have h2 : q.val < p ^ (r - 1) := ZMod.val_lt q
      calc u.val + p * q.val < p + p * q.val := Nat.add_lt_add_right h1 _
      _ = p * (q.val + 1) := by ring
      _ ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p h2
      _ = p ^ r := hpr.symm
  have e2 : {x : ZMod (p ^ r) // ∀ i : Fin k, π x + (i : ZMod p) ≠ 0} ≃
      ZMod (p ^ (r - 1)) × S :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.val / p : ℕ) : ZMod (p ^ (r - 1))), ⟨π x, hx⟩⟩
      invFun := fun ⟨q, ⟨u, hu⟩⟩ ↦
        ⟨((u.val + p * q.val : ℕ) : ZMod (p ^ r)), fun i ↦ by
          rw [hpi_lift]
          exact hu i⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hlt_q : x.val / p < p ^ (r - 1) := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← hpr]
          exact ZMod.val_lt x
        have hu_val : (π x).val = x.val % p := by
          rw [hpi_cast, ZMod.val_natCast]
        rw [ZMod.val_natCast_of_lt hlt_q, hu_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q, ⟨u, _⟩⟩ ↦ by
        apply Prod.ext
        · dsimp only
          rw [ZMod.val_natCast_of_lt (hlt_sum u q), Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt (ZMod.val_lt u), zero_add, ZMod.natCast_zmod_val]
        · exact Subtype.ext (hpi_lift u q) }
  have hS : Nat.card S = p - k := by
    rcases lt_or_ge k p with hkp | hpk
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let f : Fin k → ZMod p := fun i ↦ -((i : ℕ) : ZMod p)
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ h
        have hcast : ((i₁ : ℕ) : ZMod p) = ((i₂ : ℕ) : ZMod p) := neg_inj.mp h
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (lt_trans i₁.isLt hkp),
          ZMod.val_natCast_of_lt (lt_trans i₂.isLt hkp)] at hval
        exact Fin.ext hval
      let bad : Finset (ZMod p) := Finset.univ.image f
      have hfilt : (Finset.univ.filter fun u : ZMod p ↦ ∀ i : Fin k, u + (i : ZMod p) ≠ 0) =
          Finset.univ \ bad := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image, not_exists, bad, f]
        constructor
        · intro hu i hfi
          exact hu i (by rw [← hfi, neg_add_cancel])
        · intro hu i hui
          exact hu i (eq_neg_of_add_eq_zero_left hui).symm
      rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
    · rw [Nat.sub_eq_zero_of_le hpk]
      have hempty : IsEmpty S := by
        refine ⟨fun ⟨u, hu⟩ ↦ ?_⟩
        let i : Fin k := ⟨(-u).val, lt_of_lt_of_le (ZMod.val_lt _) hpk⟩
        have hui := hu i
        have hzero : u + (i : ZMod p) = 0 := by
          change u + (((-u).val : ℕ) : ZMod p) = 0
          rw [ZMod.natCast_zmod_val, add_neg_cancel]
        exact hui hzero
      exact Nat.card_of_isEmpty
  rw [schemmelTotient_apply_ne_zero (pow_ne_zero r hp.ne_zero), Nat.card_congr (e1.trans e2),
    Nat.card_prod, Nat.card_zmod, hS]

/-- At any prime $p$, `schemmelTotient k p = p - k`. -/
theorem schemmelTotient_prime {k p : ℕ} (hp : p.Prime) : schemmelTotient k p = p - k := by
  simpa using schemmelTotient_prime_pow (k := k) hp one_pos

/-- Prime-power factorization formula for `Nat.schemmelTotient`: for $n \neq 0$,
$S_k(n) = \prod_{p \in \mathcal{P}(n)} p^{v_p(n) - 1}(p - k)$. -/
theorem schemmelTotient_eq_prod_factorization {k n : ℕ} (hn : n ≠ 0) :
    schemmelTotient k n = n.factorization.prod fun p r ↦ p ^ (r - 1) * (p - k) := by
  rw [← ArithmeticFunction.schemmelTotient_apply,
    (ArithmeticFunction.isMultiplicative_schemmelTotient k).multiplicative_factorization _ hn]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hr : 0 < n.factorization p := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  rw [ArithmeticFunction.schemmelTotient_apply,
    schemmelTotient_prime_pow (prime_of_mem_primeFactors hp) hr]

/-- Multiplicative prime-factor clearing identity:
$S_k(n) \prod_{p \in \mathcal{P}(n)} p = n \prod_{p \in \mathcal{P}(n)} (p - k)$. -/
theorem schemmelTotient_mul_prod_primeFactors (k n : ℕ) :
    schemmelTotient k n * ∏ p ∈ n.primeFactors, p = n * ∏ p ∈ n.primeFactors, (p - k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [schemmelTotient_eq_prod_factorization hn]
    nth_rw 3 [← prod_factorization_pow_eq_self hn]
    simp only [prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    rw [Finsupp.mem_support_iff, ← pos_iff_ne_zero] at hp
    rw [mul_comm, ← mul_assoc, ← pow_succ', Nat.sub_one, Nat.succ_pred_eq_of_pos hp]

/-- Cross-multiplication identity comparing `schemmelTotient` and `totient`:
$S_k(n) \prod_{p \in \mathcal{P}(n)} (p - 1) = \varphi(n) \prod_{p \in \mathcal{P}(n)} (p - k)$. -/
theorem schemmelTotient_mul_prod_primeFactors_sub_one (k n : ℕ) :
    schemmelTotient k n * ∏ p ∈ n.primeFactors, (p - 1) =
      n.totient * ∏ p ∈ n.primeFactors, (p - k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n * ∏ p ∈ n.primeFactors, p :=
      mul_pos (Nat.pos_of_ne_zero hn) (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc
      (n * ∏ p ∈ n.primeFactors, p) * (schemmelTotient k n * ∏ p ∈ n.primeFactors, (p - 1))
        = (schemmelTotient k n * ∏ p ∈ n.primeFactors, p) *
            (n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ = (n * ∏ p ∈ n.primeFactors, (p - k)) * (n.totient * ∏ p ∈ n.primeFactors, p) := by
          rw [schemmelTotient_mul_prod_primeFactors, totient_mul_prod_primeFactors]
      _ = (n * ∏ p ∈ n.primeFactors, p) * (n.totient * ∏ p ∈ n.primeFactors, (p - k)) := by ring

/-- Euler-product formula for `Nat.schemmelTotient` over any characteristic-zero field $R$:
$(S_k(n) : R)$ equals $n \prod_{p \in \mathcal{P}(n)} (1 - k / p)$ when $k \le p$ for every prime
divisor $p \in \mathcal{P}(n)$, and $0$ otherwise. -/
theorem cast_schemmelTotient_eq_mul_prod {R : Type*} [Field R] [CharZero R] (k n : ℕ) :
    (schemmelTotient k n : R) =
      if ∀ p ∈ n.primeFactors, k ≤ p then
        (n : R) * ∏ p ∈ n.primeFactors, (1 - (k : R) / (p : R))
      else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hle : ∀ p ∈ n.primeFactors, k ≤ p
    · rw [ite_eq_left hle]
      have hprod_ne : (∏ p ∈ n.primeFactors, (p : R)) ≠ 0 := by
        rw [← Nat.cast_prod, Nat.cast_ne_zero]
        exact (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp).ne'
      have hcast := congrArg (Nat.cast : ℕ → R) (schemmelTotient_mul_prod_primeFactors k n)
      push_cast at hcast
      have hpk : (∏ p ∈ n.primeFactors, ((p - k : ℕ) : R)) =
          ∏ p ∈ n.primeFactors, ((p : R) - (k : R)) :=
        Finset.prod_congr rfl fun p hp ↦ Nat.cast_sub (hle p hp)
      rw [hpk] at hcast
      have hdiv := eq_div_of_mul_eq hprod_ne hcast
      rw [hdiv, mul_div_assoc]
      congr 1
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
      rw [sub_div, div_self hp_ne]
    · rw [ite_eq_right hle]
      push Not at hle
      obtain ⟨p, hp, hlt⟩ := hle
      have hmul := schemmelTotient_mul_prod_primeFactors k n
      have hprod0 : ∏ q ∈ n.primeFactors, (q - k) = 0 :=
        Finset.prod_eq_zero hp (Nat.sub_eq_zero_of_le hlt.le)
      rw [hprod0, mul_zero] at hmul
      have hprod_pos : 0 < ∏ q ∈ n.primeFactors, q :=
        Finset.prod_pos fun q hq ↦ pos_of_mem_primeFactors hq
      have hzero : schemmelTotient k n = 0 :=
        (Nat.mul_eq_zero.mp hmul).resolve_right hprod_pos.ne'
      rw [hzero, Nat.cast_zero]

/-- Ratio formula comparing `Nat.schemmelTotient` and `Nat.totient` over any characteristic-zero
field $R$ for $n \neq 0$:
$(S_k(n) / \varphi(n) : R)$ equals $\prod_{p \in \mathcal{P}(n)} (p - k) / (p - 1)$ when
$k \le p$ for every $p \in \mathcal{P}(n)$, and $0$ otherwise. -/
theorem cast_schemmelTotient_div_totient {R : Type*} [Field R] [CharZero R] (k : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    (schemmelTotient k n : R) / (n.totient : R) =
      if ∀ p ∈ n.primeFactors, k ≤ p then
        ∏ p ∈ n.primeFactors, ((p : R) - (k : R)) / ((p : R) - 1)
      else 0 := by
  by_cases hle : ∀ p ∈ n.primeFactors, k ≤ p
  · rw [ite_eq_left hle]
    have htot_ne : (n.totient : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
    have hsub_ne : (∏ p ∈ n.primeFactors, ((p : R) - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      have hp_prime : p.Prime := prime_of_mem_primeFactors hp
      exact sub_ne_zero.mpr (by exact_mod_cast hp_prime.ne_one)
    have hcast :=
      congrArg (Nat.cast : ℕ → R) (schemmelTotient_mul_prod_primeFactors_sub_one k n)
    push_cast at hcast
    have hp1 : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : R)) =
        ∏ p ∈ n.primeFactors, ((p : R) - 1) :=
      Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.cast_sub (prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    have hpk : (∏ p ∈ n.primeFactors, ((p - k : ℕ) : R)) =
        ∏ p ∈ n.primeFactors, ((p : R) - (k : R)) :=
      Finset.prod_congr rfl fun p hp ↦ Nat.cast_sub (hle p hp)
    rw [hp1, hpk] at hcast
    rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hsub_ne]
    exact hcast.trans (mul_comm _ _)
  · rw [ite_eq_right hle]
    push Not at hle
    obtain ⟨p, hp, hlt⟩ := hle
    have hmul := schemmelTotient_mul_prod_primeFactors k n
    have hprod0 : ∏ q ∈ n.primeFactors, (q - k) = 0 :=
      Finset.prod_eq_zero hp (Nat.sub_eq_zero_of_le hlt.le)
    rw [hprod0, mul_zero] at hmul
    have hprod_pos : 0 < ∏ q ∈ n.primeFactors, q :=
      Finset.prod_pos fun q hq ↦ pos_of_mem_primeFactors hq
    have hzero : schemmelTotient k n = 0 :=
      (Nat.mul_eq_zero.mp hmul).resolve_right hprod_pos.ne'
    rw [hzero, Nat.cast_zero, zero_div]

end PrimePowerAndProducts

section GeneralMultiplicative

/-- General multiplicative identity with greatest common divisor: for all $k, m, n \in \mathbb{N}$,
`schemmelTotient k (m.gcd n) * schemmelTotient k (m * n) =`
`schemmelTotient k m * schemmelTotient k n * m.gcd n`. -/
theorem schemmelTotient_gcd_mul_schemmelTotient_mul (k m n : ℕ) :
    schemmelTotient k (m.gcd n) * schemmelTotient k (m * n) =
      schemmelTotient k m * schemmelTotient k n * m.gcd n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hP_pos : 0 < (∏ p ∈ (m.gcd n).primeFactors, p) * ∏ p ∈ (m * n).primeFactors, p :=
        mul_pos
          (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp)
          (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp)
      have hunion : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
        Nat.primeFactors_mul hm hn
      have hinter : (m.gcd n).primeFactors = m.primeFactors ∩ n.primeFactors :=
        Nat.primeFactors_gcd hm hn
      have hP_eq :
          (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) =
            (∏ p ∈ (m.gcd n).primeFactors, p) * ∏ p ∈ (m * n).primeFactors, p := by
        rw [hunion, hinter, mul_comm (∏ p ∈ m.primeFactors ∩ n.primeFactors, p)]
        exact (Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors)).symm
      have hPk_eq :
          (∏ p ∈ m.primeFactors, (p - k)) * (∏ p ∈ n.primeFactors, (p - k)) =
            (∏ p ∈ (m.gcd n).primeFactors, (p - k)) * ∏ p ∈ (m * n).primeFactors, (p - k) := by
        rw [hunion, hinter, mul_comm (∏ p ∈ m.primeFactors ∩ n.primeFactors, (p - k))]
        exact (Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors)
          (f := fun p ↦ p - k)).symm
      refine Nat.eq_of_mul_eq_mul_right hP_pos ?_
      calc
        (schemmelTotient k (m.gcd n) * schemmelTotient k (m * n)) *
            ((∏ p ∈ (m.gcd n).primeFactors, p) * ∏ p ∈ (m * n).primeFactors, p)
          = (schemmelTotient k (m.gcd n) * ∏ p ∈ (m.gcd n).primeFactors, p) *
              (schemmelTotient k (m * n) * ∏ p ∈ (m * n).primeFactors, p) := by ring
        _ = (m.gcd n * ∏ p ∈ (m.gcd n).primeFactors, (p - k)) *
              ((m * n) * ∏ p ∈ (m * n).primeFactors, (p - k)) := by
            rw [schemmelTotient_mul_prod_primeFactors, schemmelTotient_mul_prod_primeFactors]
        _ = (m * n * m.gcd n) *
              ((∏ p ∈ (m.gcd n).primeFactors, (p - k)) *
                ∏ p ∈ (m * n).primeFactors, (p - k)) := by ring
        _ = (m * n * m.gcd n) *
              ((∏ p ∈ m.primeFactors, (p - k)) * ∏ p ∈ n.primeFactors, (p - k)) := by
            rw [hPk_eq]
        _ = (m * ∏ p ∈ m.primeFactors, (p - k)) * (n * ∏ p ∈ n.primeFactors, (p - k)) *
              m.gcd n := by ring
        _ = (schemmelTotient k m * ∏ p ∈ m.primeFactors, p) *
              (schemmelTotient k n * ∏ p ∈ n.primeFactors, p) * m.gcd n := by
            rw [schemmelTotient_mul_prod_primeFactors, schemmelTotient_mul_prod_primeFactors]
        _ = (schemmelTotient k m * schemmelTotient k n * m.gcd n) *
              ((∏ p ∈ m.primeFactors, p) * ∏ p ∈ n.primeFactors, p) := by ring
        _ = (schemmelTotient k m * schemmelTotient k n * m.gcd n) *
              ((∏ p ∈ (m.gcd n).primeFactors, p) * ∏ p ∈ (m * n).primeFactors, p) := by
            rw [hP_eq]

/-- Supermultiplicativity of `Nat.schemmelTotient`: for all $k, m, n \in \mathbb{N}$,
`schemmelTotient k m * schemmelTotient k n ≤ schemmelTotient k (m * n)`. -/
theorem schemmelTotient_super_multiplicative (k m n : ℕ) :
    schemmelTotient k m * schemmelTotient k n ≤ schemmelTotient k (m * n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hg_pos : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)
      refine Nat.le_of_mul_le_mul_right ?_ hg_pos
      rw [← schemmelTotient_gcd_mul_schemmelTotient_mul, mul_comm (schemmelTotient k (m.gcd n))]
      exact Nat.mul_le_mul_left _ (schemmelTotient_le_self k (m.gcd n))

/-- Divisibility monotonicity of `Nat.schemmelTotient`: if `m ∣ n`, then
`schemmelTotient k m ∣ schemmelTotient k n`. -/
theorem schemmelTotient_dvd_of_dvd {k m n : ℕ} (h : m ∣ n) :
    schemmelTotient k m ∣ schemmelTotient k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn h
    rw [schemmelTotient_eq_prod_factorization hm, schemmelTotient_eq_prod_factorization hn]
    have hfac : m.factorization ≤ n.factorization := (Nat.factorization_le_iff_dvd hm hn).mpr h
    have hsub : m.factorization.support ⊆ n.factorization.support :=
      Finsupp.support_mono hfac
    change (∏ p ∈ m.factorization.support, p ^ (m.factorization p - 1) * (p - k)) ∣
      (∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - k))
    rw [← Finset.prod_sdiff hsub]
    refine dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_) _
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.sub_le_sub_right (hfac p) 1)) (p - k)

/-- Support-contained scaling identity: if $m \neq 0$, $n \neq 0$, and every prime factor of $m$
divides $n$, then `schemmelTotient k (m * n) = m * schemmelTotient k n`. -/
theorem schemmelTotient_mul_of_primeFactors_subset {k m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hsub : m.primeFactors ⊆ n.primeFactors) :
    schemmelTotient k (m * n) = m * schemmelTotient k n := by
  have hpf : (m * n).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul hm hn, Finset.union_eq_right.mpr hsub]
  have hP_pos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp
  refine Nat.eq_of_mul_eq_mul_right hP_pos ?_
  calc
    schemmelTotient k (m * n) * ∏ p ∈ n.primeFactors, p
      = schemmelTotient k (m * n) * ∏ p ∈ (m * n).primeFactors, p := by rw [hpf]
    _ = (m * n) * ∏ p ∈ (m * n).primeFactors, (p - k) :=
        schemmelTotient_mul_prod_primeFactors k (m * n)
    _ = m * (n * ∏ p ∈ n.primeFactors, (p - k)) := by rw [hpf, mul_assoc]
    _ = m * (schemmelTotient k n * ∏ p ∈ n.primeFactors, p) := by
        rw [schemmelTotient_mul_prod_primeFactors]
    _ = (m * schemmelTotient k n) * ∏ p ∈ n.primeFactors, p := by ring

/-- Prime-power scaling identity: for every $r > 0$,
`schemmelTotient k (n ^ r) = n ^ (r - 1) * schemmelTotient k n`. -/
theorem schemmelTotient_pow {k n r : ℕ} (hr : 0 < r) :
    schemmelTotient k (n ^ r) = n ^ (r - 1) * schemmelTotient k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hr.ne']
  · rcases eq_or_ne r 1 with rfl | hr1
    · simp
    · have hr_sub : 0 < r - 1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hr hr1.symm)
      have hpow : n ^ r = n ^ (r - 1) * n := by
        conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
      rw [hpow]
      refine schemmelTotient_mul_of_primeFactors_subset (pow_ne_zero (r - 1) hn) hn ?_
      rw [Nat.primeFactors_pow n hr_sub.ne']

/-- When a prime $p$ divides $n$, `schemmelTotient k (p * n) = p * schemmelTotient k n`. -/
theorem schemmelTotient_mul_of_prime_of_dvd {k p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n) :
    schemmelTotient k (p * n) = p * schemmelTotient k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine schemmelTotient_mul_of_primeFactors_subset hp.ne_zero hn ?_
    rw [hp.primeFactors, Finset.singleton_subset_iff]
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩

/-- When a prime $p$ does not divide $n$,
`schemmelTotient k (p * n) = (p - k) * schemmelTotient k n`. -/
theorem schemmelTotient_mul_of_prime_of_not_dvd {k p n : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ n) :
    schemmelTotient k (p * n) = (p - k) * schemmelTotient k n := by
  rw [schemmelTotient_mul (hp.coprime_iff_not_dvd.mpr hdvd), schemmelTotient_prime hp]

/-- For $2 \le k$ and $1 < n$, Schemmel's totient is strictly smaller than Euler's totient:
`schemmelTotient k n < n.totient`. -/
theorem schemmelTotient_lt_totient {k n : ℕ} (hk : 2 ≤ k) (hn : 1 < n) :
    schemmelTotient k n < n.totient := by
  have hn0 : n ≠ 0 := hn.ne_zero
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hp₀ : p₀ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hn0⟩
  have hprod_lt : ∏ p ∈ n.primeFactors, (p - k) < ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun p ↦ p - k) hp₀,
      ← Finset.mul_prod_erase n.primeFactors (fun p ↦ p - 1) hp₀]
    have hlt_p₀ : p₀ - k < p₀ - 1 := by
      have hp₀_two : 2 ≤ p₀ := hp₀_prime.two_le
      omega
    have hle_rest :
        ∏ p ∈ n.primeFactors.erase p₀, (p - k) ≤ ∏ p ∈ n.primeFactors.erase p₀, (p - 1) :=
      Finset.prod_le_prod fun p _ ↦ Nat.sub_le_sub_left (le_trans one_le_two hk) p
    have hpos_rest : 0 < ∏ p ∈ n.primeFactors.erase p₀, (p - 1) :=
      Finset.prod_pos fun p hp ↦
        Nat.sub_pos_of_lt (prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt
    calc
      (p₀ - k) * ∏ p ∈ n.primeFactors.erase p₀, (p - k)
        ≤ (p₀ - k) * ∏ p ∈ n.primeFactors.erase p₀, (p - 1) :=
          Nat.mul_le_mul_left _ hle_rest
      _ < (p₀ - 1) * ∏ p ∈ n.primeFactors.erase p₀, (p - 1) :=
          Nat.mul_lt_mul_of_pos_right hlt_p₀ hpos_rest
  have hmul_lt : schemmelTotient k n * ∏ p ∈ n.primeFactors, p <
      n.totient * ∏ p ∈ n.primeFactors, p := by
    rw [schemmelTotient_mul_prod_primeFactors, totient_mul_prod_primeFactors]
    exact Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.pos_of_ne_zero hn0)
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

end GeneralMultiplicative

section PositivityAndParity

/-- Strict positivity characterization of `Nat.schemmelTotient`:
`0 < schemmelTotient k n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, k < p`. -/
theorem schemmelTotient_pos_iff {k n : ℕ} :
    0 < schemmelTotient k n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, k < p := by
  constructor
  · intro hpos
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hpos
    refine ⟨hn, fun p hp ↦ ?_⟩
    by_contra hnot
    have hpk : p ≤ k := Nat.not_lt.mp hnot
    have hprod := schemmelTotient_eq_prod_factorization (k := k) hn
    have hsupp : p ∈ n.factorization.support := Nat.support_factorization n ▸ hp
    have hzero : n.factorization.prod (fun q r ↦ q ^ (r - 1) * (q - k)) = 0 := by
      refine Finset.prod_eq_zero hsupp ?_
      dsimp only
      rw [Nat.sub_eq_zero_of_le hpk, mul_zero]
    rw [hzero] at hprod
    omega
  · rintro ⟨hn, hgt⟩
    rw [schemmelTotient_eq_prod_factorization hn]
    refine Finset.prod_pos fun p hp ↦ ?_
    rw [Nat.support_factorization] at hp
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    exact mul_pos (pow_pos hp_prime.pos _) (Nat.sub_pos_of_lt (hgt p hp))

/-- Vanishing characterization of `Nat.schemmelTotient`:
`schemmelTotient k n = 0 ↔ n = 0 ∨ ∃ p ∈ n.primeFactors, p ≤ k`. -/
theorem schemmelTotient_eq_zero_iff {k n : ℕ} :
    schemmelTotient k n = 0 ↔ n = 0 ∨ ∃ p ∈ n.primeFactors, p ≤ k := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, schemmelTotient_pos_iff]
  push Not
  rfl

/-- Positivity characterization at $k = 3$:
`0 < schemmelTotient 3 n ↔ n ≠ 0 ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n`. -/
theorem schemmelTotient_three_pos_iff {n : ℕ} :
    0 < schemmelTotient 3 n ↔ n ≠ 0 ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  rw [schemmelTotient_pos_iff]
  refine and_congr_right fun hn ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h2, h3⟩ p hp ↦ ?_⟩
  · intro h2
    have hlt := h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    omega
  · intro h3
    have hlt := h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩)
    omega
  · have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun hp_eq ↦ h2 (hp_eq ▸ hp_dvd)
    have hp3 : p ≠ 3 := fun hp_eq ↦ h3 (hp_eq ▸ hp_dvd)
    have h2le : 2 ≤ p := hp_prime.two_le
    omega

/-- Vanishing characterization at $k = 3$:
`schemmelTotient 3 n = 0 ↔ n = 0 ∨ 2 ∣ n ∨ 3 ∣ n`. -/
theorem schemmelTotient_three_eq_zero_iff {n : ℕ} :
    schemmelTotient 3 n = 0 ↔ n = 0 ∨ 2 ∣ n ∨ 3 ∣ n := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, schemmelTotient_three_pos_iff]
  tauto

/-- Parity characterization at $k = 2$: `Odd (schemmelTotient 2 n) ↔ Odd n`. -/
theorem schemmelTotient_two_odd_iff {n : ℕ} : Odd (schemmelTotient 2 n) ↔ Odd n := by
  constructor
  · intro hodd
    rw [← unitShiftTotient_pos_iff, ← schemmelTotient_two_left]
    exact hodd.pos
  · intro hodd
    have hn : n ≠ 0 := hodd.pos.ne'
    rw [schemmelTotient_eq_prod_factorization hn]
    change Odd (∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 2))
    refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun p hp ↦ ?_
    rw [Nat.support_factorization] at hp
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have hp_sub : Odd (p - 2) := by
      obtain ⟨t, ht⟩ := hp_odd
      have hp_two : 2 ≤ p := hp_prime.two_le
      refine ⟨t - 1, ?_⟩
      omega
    exact (hp_odd.pow).mul hp_sub

/-- For every odd step count $k \ge 3$ and every $n \neq 1$, `schemmelTotient k n` is even. -/
theorem even_schemmelTotient_of_odd {k n : ℕ} (hk_odd : Odd k) (hk : 3 ≤ k) (hn : n ≠ 1) :
    Even (schemmelTotient k n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases h2 : 2 ∣ n
    · have hzero : schemmelTotient k n = 0 :=
        schemmelTotient_eq_zero_iff.mpr
          (Or.inr ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩, by omega⟩)
      rw [hzero]
      exact Even.zero
    · let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hn
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp_dvd)
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
      have hdvd_tot : p - k ∣ schemmelTotient k n := by
        rw [← schemmelTotient_prime (k := k) hp_prime]
        exact schemmelTotient_dvd_of_dvd hp_dvd
      have heven_sub : Even (p - k) := by
        rcases le_or_gt p k with hpk | hkp
        · rw [Nat.sub_eq_zero_of_le hpk]
          exact Even.zero
        · obtain ⟨a, ha⟩ := hp_odd
          obtain ⟨b, hb⟩ := hk_odd
          refine ⟨a - b, ?_⟩
          omega
      exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp heven_sub) hdvd_tot)

/-- Concrete positive witness at $k = 3$: `schemmelTotient 3 5 = 2`. -/
theorem schemmelTotient_three_five : schemmelTotient 3 5 = 2 := by
  rw [schemmelTotient_prime (by decide : Nat.Prime 5)]

/-- Concrete positive witness at $k = 3$: `schemmelTotient 3 7 = 4`. -/
theorem schemmelTotient_three_seven : schemmelTotient 3 7 = 4 := by
  rw [schemmelTotient_prime (by decide : Nat.Prime 7)]

/-- Concrete vanishing witness at $k = 3$: `schemmelTotient 3 6 = 0`. -/
theorem schemmelTotient_three_six : schemmelTotient 3 6 = 0 :=
  schemmelTotient_three_eq_zero_iff.mpr (by decide : 6 = 0 ∨ 2 ∣ 6 ∨ 3 ∣ 6)

/-- Concrete threshold vanishing witness at $p = k = 3$: `schemmelTotient 3 3 = 0`. -/
theorem schemmelTotient_three_three : schemmelTotient 3 3 = 0 := by
  rw [schemmelTotient_prime Nat.prime_three]

/-- Concrete prime-power witness at $k = 3$: `schemmelTotient 3 25 = 10`. -/
theorem schemmelTotient_three_twenty_five : schemmelTotient 3 25 = 10 := by
  have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
  rw [h25, schemmelTotient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)]
  norm_num

/-- Concrete composite witness at $k = 3$: `schemmelTotient 3 35 = 8`. -/
theorem schemmelTotient_three_thirty_five : schemmelTotient 3 35 = 8 := by
  have h35 : (35 : ℕ) = 5 * 7 := by norm_num
  rw [h35, schemmelTotient_mul (by decide : Nat.Coprime 5 7), schemmelTotient_three_five,
    schemmelTotient_three_seven]

end PositivityAndParity

end Nat
