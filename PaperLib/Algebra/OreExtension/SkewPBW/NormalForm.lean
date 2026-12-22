module

public import PaperLib.Algebra.OreExtension.SkewPBW.GradedLex
public import PaperLib.Algebra.OreExtension.SkewPBW.Transport

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Skew PBW Extensions: Normal Forms, Degree Bounds, and Converse Theorem

Explicit multi-index skew commutation formulas, total-degree subadditivity, Gallego–Lezama
normal-form existence, uniqueness, and converse theorem for skew Poincaré–Birkhoff–Witt
extensions `SkewPBWExtension R A n`, formalized under standard Lean axioms.

## Main declarations

- `SkewPBWExtension.skewDiffPoly`, `SkewPBWExtension.var_pow_mul_toRingHom`,
  `SkewPBWExtension.monomial_mul_toRingHom_eq`,
  `SkewPBWExtension.mul_monomial_mul_toRingHom_mul_monomial_eq`: explicit variable-power and
  monomial-scalar commutation formulas.
- `SkewPBWExtension.degree_var_mul_le`, `SkewPBWExtension.degree_monomial_mul_le`,
  `SkewPBWExtension.degree_mul_le`: total-degree bounds and subadditivity of `E.degree`.
- `SkewPBWExtension.existsUnique_monomial_mul_toRingHom`,
  `SkewPBWExtension.existsUnique_monomial_mul_monomial`,
  `SkewPBWExtension.monomialMulLeadCoeff`,
  `SkewPBWExtension.coeff_four_mul_of_le`: normal-form decompositions and leading coefficients
  of monomial products.
- `SkewPBWExtension.ofNormalForm`: Gallego–Lezama converse theorem constructing a
  `SkewPBWExtension R A n` from a free left-monomial basis and normal-form conditions.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SkewPBWExtension

section ReyesAndGallegoLezama

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

private theorem prod_map_eq_one_of_forall {ι : Type*} (l : List ι) (f : ι → A)
    (hf : ∀ i ∈ l, f i = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hf x (by simp), one_mul, ih (fun i hi ↦ hf i (by simp [hi]))]

/-- Single-variable skew difference polynomial
`∑ j : Fin m, var i ^ (m - 1 - j) * toRingHom (δᵢ (σᵢ^[j] s)) * var i ^ j`. -/
noncomputable def skewDiffPoly (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (s : R) : A :=
  ∑ j : Fin m,
    E.var i ^ (m - 1 - j.val) * E.toRingHom (E.delta i ((E.sigma i)^[j.val] s)) *
      E.var i ^ j.val

/-- Definitional unfolding of `SkewPBWExtension.skewDiffPoly`. -/
theorem skewDiffPoly_def (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (s : R) :
    E.skewDiffPoly i m s =
      ∑ j : Fin m,
        E.var i ^ (m - 1 - j.val) * E.toRingHom (E.delta i ((E.sigma i)^[j.val] s)) *
          E.var i ^ j.val := by
  rw [skewDiffPoly]

/-- At exponent `0`, `skewDiffPoly` is `0`. -/
@[simp]
theorem skewDiffPoly_zero (E : SkewPBWExtension R A n) (i : Fin n) (s : R) :
    E.skewDiffPoly i 0 s = 0 := by
  simp [skewDiffPoly]

/-- At exponent `1`, `skewDiffPoly` is `E.toRingHom (E.delta i s)`. -/
@[simp]
theorem skewDiffPoly_one (E : SkewPBWExtension R A n) (i : Fin n) (s : R) :
    E.skewDiffPoly i 1 s = E.toRingHom (E.delta i s) := by
  simp [skewDiffPoly]

/-- Inductive step for `E.skewDiffPoly i (m + 1) s`. -/
theorem skewDiffPoly_succ (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (s : R) :
    E.skewDiffPoly i (m + 1) s =
      E.var i ^ m * E.toRingHom (E.delta i s) + E.skewDiffPoly i m (E.sigma i s) * E.var i := by
  rw [skewDiffPoly, Fin.sum_univ_succ]
  congr 1
  · simp
  · rw [skewDiffPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : m + 1 - 1 - j.succ.val = m - 1 - j.val := by
      simp only [Fin.val_succ]
      omega
    rw [hsub, Fin.val_succ, Function.iterate_succ_apply, pow_succ]
    simp only [mul_assoc]

/-- Commutation formula for `E.var i ^ m` past a scalar `E.toRingHom s`. -/
theorem var_pow_mul_toRingHom (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (s : R) :
    E.var i ^ m * E.toRingHom s =
      E.skewDiffPoly i m s + E.toRingHom ((E.sigma i)^[m] s) * E.var i ^ m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, E.var_mul_toRingHom i s, mul_add, ← mul_assoc, ih (E.sigma i s),
      add_mul, mul_assoc (E.toRingHom _), skewDiffPoly_succ, Function.iterate_succ_apply]
    abel

private noncomputable def skewCommStep (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R)
    (m : ℕ) : A :=
  E.monomialPrefix α m * E.toRingHom (E.sigmaTail α m r) * E.monomialSuffix α m

private theorem skewCommStep_succ (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R)
    (k : Fin n) :
    E.skewCommStep α r (k.val + 1) =
      E.monomialPrefix α k.val * E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) *
        E.monomialSuffix α (k.val + 1) + E.skewCommStep α r k.val := by
  have hst : (E.sigma k)^[α k] (E.sigmaTail α (k.val + 1) r) = E.sigmaTail α k.val r := by
    rw [E.sigmaTail_succ, RingHom.comp_apply, RingHom.coe_pow]
  rw [skewCommStep, E.monomialPrefix_succ, mul_assoc (E.monomialPrefix α k.val),
    mul_assoc (E.monomialPrefix α k.val),
    E.var_pow_mul_toRingHom k (α k) (E.sigmaTail α (k.val + 1) r),
    hst, add_mul, mul_add, ← mul_assoc (E.monomialPrefix α k.val),
    mul_assoc (E.toRingHom (E.sigmaTail α k.val r)), ← E.monomialSuffix_eq_pow_mul α k,
    ← mul_assoc (E.monomialPrefix α k.val), ← skewCommStep]

/-- **Reyes (2015) Proposition 2.9(1)**: explicit expansion of `E.monomial α * E.toRingHom r`. -/
theorem monomial_mul_toRingHom_eq (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    E.monomial α * E.toRingHom r =
      (∑ k : Fin n, E.monomialPrefix α k.val *
        E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) *
          E.monomialSuffix α (k.val + 1)) +
        E.toRingHom (E.sigmaPow α r) * E.monomial α := by
  let term : Fin n → A := fun k ↦ E.monomialPrefix α k.val *
    E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) * E.monomialSuffix α (k.val + 1)
  have htel : ∀ m : ℕ, m ≤ n → E.skewCommStep α r m =
      (∑ k : Fin n, if k.val < m then term k else 0) + E.skewCommStep α r 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let km : Fin n := ⟨m, hm⟩
      have hk := E.skewCommStep_succ α r km
      change E.skewCommStep α r (m + 1) = term km + E.skewCommStep α r m at hk
      rw [hk, ih (Nat.le_of_succ_le hm)]
      have hkm_sum : term km = ∑ k : Fin n, if k = km then term k else 0 := by simp
      have hsum : (∑ k : Fin n, if k.val < m + 1 then term k else 0) =
          (∑ k : Fin n, if k.val < m then term k else 0) + term km := by
        rw [hkm_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkm : k = km
        · subst hkm; simp [km]
        · have hv : k.val ≠ m := fun h ↦ hkm (Fin.ext h)
          have hlt : (k.val < m + 1) ↔ (k.val < m) := by omega
          simp [hkm, hlt]
      rw [hsum]
      abel
  have hn := htel n le_rfl
  have h0 : E.skewCommStep α r 0 = E.toRingHom (E.sigmaPow α r) * E.monomial α := by
    rw [skewCommStep, monomialPrefix_zero, one_mul, sigmaTail_zero, monomialSuffix_zero]
  have hself : E.skewCommStep α r n = E.monomial α * E.toRingHom r := by
    have hsuf : E.monomialSuffix α n = 1 := E.monomialSuffix_of_le α le_rfl
    have hpre := E.monomialPrefix_mul_monomialSuffix α n
    rw [hsuf, mul_one] at hpre
    rw [skewCommStep, hpre, E.sigmaTail_of_le α le_rfl, RingHom.id_apply, hsuf, mul_one]
  rw [hself, h0] at hn
  simpa [term] using hn

/-- **Reyes (2015) Proposition 2.9(2)**: explicit expansion of
`E.toRingHom a * E.monomial α * E.toRingHom b * E.monomial β`. -/
theorem mul_monomial_mul_toRingHom_mul_monomial_eq (E : SkewPBWExtension R A n) (a : R)
    (α : Fin n → ℕ) (b : R) (β : Fin n → ℕ) :
    E.toRingHom a * E.monomial α * E.toRingHom b * E.monomial β =
      E.toRingHom (a * E.sigmaPow α b) * (E.monomial α * E.monomial β) +
        ∑ k : Fin n, E.toRingHom a * E.monomialPrefix α k.val *
          E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) b) *
          E.monomialSuffix α (k.val + 1) * E.monomial β := by
  rw [mul_assoc (E.toRingHom a), E.monomial_mul_toRingHom_eq α b, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul, add_comm]
  congr 1
  · simp only [map_mul, mul_assoc]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_assoc]

private theorem monomial_eq_var_mul_of_forall_lt_zero (E : SkewPBWExtension R A n)
    {i : Fin n} {β : Fin n → ℕ} (hβ : ∀ l : Fin n, l < i → β l = 0) :
    E.var i * E.monomial β = E.monomial (Pi.single i 1 + β) := by
  have hpre : ∀ γ : Fin n → ℕ, (∀ l : Fin n, l < i → γ l = 0) → E.monomialPrefix γ i.val = 1 :=
    fun γ hγ ↦ by
      rw [monomialPrefix_def]
      exact prod_map_eq_one_of_forall _ _ fun l hl ↦ by
        rw [List.mem_take_iff_getElem] at hl
        rcases hl with ⟨t, ht, rfl⟩
        simp [List.getElem_finRange, hγ _ (Fin.mk_lt_mk.mpr (lt_of_lt_of_le ht (min_le_left _ _)))]
  have hsuf :
      E.monomialSuffix (Pi.single i 1 + β) (i.val + 1) = E.monomialSuffix β (i.val + 1) := by
    rw [monomialSuffix_def, monomialSuffix_def]
    congr 1
    refine List.map_congr_left fun l hl ↦ ?_
    rw [List.mem_drop_iff_getElem] at hl
    rcases hl with ⟨t, ht, rfl⟩
    simp only [List.length_finRange] at ht
    have hne : (⟨i.val + 1 + t, by omega⟩ : Fin n) ≠ i :=
      Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))
    simp [List.getElem_finRange, Pi.add_apply, Pi.single_eq_of_ne hne]
  rw [E.monomial_eq_prefix_mul_pow_mul_suffix β i,
    E.monomial_eq_prefix_mul_pow_mul_suffix (Pi.single i 1 + β) i,
    hpre β hβ, hpre (Pi.single i 1 + β) (fun l hl ↦ by simp [hβ l hl, ne_of_lt hl]), hsuf,
    one_mul, one_mul, Pi.add_apply, Pi.single_eq_same, add_comm 1 (β i), pow_succ', mul_assoc]

private theorem degree_var_mul_monomial_of_bound (E : SkewPBWExtension R A n) {i : Fin n}
    {γ : Fin n → ℕ}
    (h : ∃ c p, E.var i * E.monomial γ = E.toRingHom c * E.monomial (Pi.single i 1 + γ) + p ∧
      (p = 0 ∨ E.degree p < totalDeg γ + 1)) :
    E.degree (E.var i * E.monomial γ) ≤ totalDeg γ + 1 := by
  rcases h with ⟨c, p, hv, hp⟩
  rw [hv]
  refine (E.degree_add_le _ _).trans (max_le ((E.degree_toRingHom_mul_le _ _).trans
    ((E.degree_monomial_le _).trans (by rw [totalDeg_add, totalDeg_single, add_comm]))) ?_)
  rcases hp with rfl | hp <;> [simp; exact hp.le]

private theorem exists_var_mul_monomial_aux (E : SkewPBWExtension R A n) :
    ∀ (α : Fin n → ℕ) (i : Fin n),
      ∃ (c : R) (p : A), ((∃ c' : R, c' * c = 1) ∧ (E.IsBijective → IsUnit c)) ∧
        E.var i * E.monomial α = E.toRingHom c * E.monomial (Pi.single i 1 + α) + p ∧
        (p = 0 ∨ E.degree p < totalDeg α + 1) := by
  intro α
  induction α using (wellFounded_grLexLT n).induction with
  | h α ih =>
    intro i
    by_cases hlt : ∀ l : Fin n, l < i → α l = 0
    · refine ⟨1, 0, ⟨⟨1, one_mul 1⟩, fun _ ↦ isUnit_one⟩, ?_, Or.inl rfl⟩
      rw [E.monomial_eq_var_mul_of_forall_lt_zero hlt]
      simp
    push Not at hlt
    let S : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ l < i ∧ α l ≠ 0)
    have hSne : S.Nonempty := by
      rcases hlt with ⟨l, hli, hal⟩
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hal⟩⟩
    let j : Fin n := S.min' hSne
    obtain ⟨hij, haj⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hjpos : 0 < α j := Nat.pos_of_ne_zero haj
    have hjmin : ∀ l : Fin n, l < j → α l = 0 := fun l hlj ↦ by
      by_contra hal
      exact (not_le_of_gt hlj) (Finset.min'_le S l
        (Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_trans hlj hij, hal⟩))
    let β : Fin n → ℕ := Function.update α j (α j - 1)
    have hα_eq : Pi.single j 1 + β = α := by
      ext l
      by_cases hlj : l = j
      · subst hlj
        simp only [β, Pi.add_apply, Pi.single_eq_same, Function.update_self]
        omega
      · simp [β, hlj]
    have hmono_α : E.monomial α = E.var j * E.monomial β := by
      rw [E.monomial_eq_var_mul_of_forall_lt_zero fun l hlj ↦
        by simp [β, ne_of_lt hlj, hjmin l hlj], hα_eq]
    have hdeg_α : totalDeg α = totalDeg β + 1 := by
      rw [← hα_eq, totalDeg_add, totalDeg_single, add_comm]
    have hgr_β : grLexLT β α := (grLexLT_iff β α).mpr (Or.inl (by omega))
    let α' : Fin n → ℕ := Pi.single i 1 + β
    have hdeg_α' : totalDeg α' = totalDeg α := by
      rw [totalDeg_add, totalDeg_single, add_comm, ← hdeg_α]
    have hgr_α' : grLexLT α' α := by
      refine (grLexLT_iff α' α).mpr (Or.inr ⟨hdeg_α', j, fun l hlj ↦
        by simp [α', β, ne_of_lt (lt_trans hlj hij), ne_of_lt hlj], ?_⟩)
      dsimp only [α']
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_lt hij)]
      simp only [β, Function.update_self, zero_add]
      omega
    rcases E.exists_comm_var_var_of_lt j i hij with ⟨r₀, r, hcomm⟩
    have hvij : E.var i * E.var j = E.toRingHom (E.commCoeff j i) * (E.var j * E.var i) +
        (E.toRingHom r₀ + ∑ k : Fin n, E.toRingHom (r k) * E.var k) := eq_add_of_sub_eq' hcomm
    rcases ih β hgr_β i with ⟨c₁, p₁, ⟨⟨c₁', hc₁'⟩, hu₁⟩, hv₁, hp₁⟩
    rcases ih α' hgr_α' j with ⟨c₂, p₂, ⟨⟨c₂', hc₂'⟩, hu₂⟩, hv₂, hp₂⟩
    rcases E.exists_left_inv_commCoeff j i hij with ⟨d', hd'⟩
    have hvp₁ : E.var j * p₁ = 0 ∨ E.degree (E.var j * p₁) ≤ totalDeg α := by
      rcases hp₁ with rfl | hp₁
      · exact Or.inl (mul_zero _)
      refine Or.inr ?_
      conv_lhs => rw [← E.sum_monomial_eq p₁]
      rw [Finsupp.sum, Finset.mul_sum]
      refine E.degree_finset_sum_le _ _ fun γ hγ ↦ ?_
      have hγ_lt : totalDeg γ ≤ totalDeg β :=
        Nat.lt_succ_iff.mp ((E.le_degree_of_mem_support hγ).trans_lt (by simpa [hdeg_α] using hp₁))
      rcases ih γ ((grLexLT_iff γ α).mpr (Or.inl (by omega))) j with ⟨cγ, pγ, _, hvγ, hpγ⟩
      rw [← mul_assoc, E.var_mul_toRingHom j (E.coeff p₁ γ), add_mul, mul_assoc]
      exact (E.degree_add_le _ _).trans (max_le
        ((E.degree_toRingHom_mul_le _ _).trans ((E.degree_var_mul_monomial_of_bound ⟨cγ, pγ, hvγ,
          hpγ⟩).trans (by omega)))
        ((E.degree_toRingHom_mul_le _ _).trans ((E.degree_monomial_le _).trans (by omega))))
    have hidx : Pi.single j 1 + α' = Pi.single i 1 + α := by
      simp only [α', add_left_comm (Pi.single j 1), hα_eq]
    let c : R := E.commCoeff j i * (E.sigma j c₁ * c₂)
    let p : A := E.toRingHom (E.commCoeff j i) * (E.toRingHom (E.sigma j c₁) * p₂ +
      E.toRingHom (E.delta j c₁) * E.monomial α' + E.var j * p₁) +
      (E.toRingHom r₀ * E.monomial β + ∑ k : Fin n, E.toRingHom (r k) * (E.var k * E.monomial β))
    refine ⟨c, p, ⟨⟨c₂' * E.sigma j c₁' * d', ?_⟩, fun hE ↦
      (((isBijective_iff E).mp hE).2 j i hij).mul (((hu₁ hE).map (E.sigma j)).mul (hu₂ hE))⟩,
      ?_, ?_⟩
    · dsimp only [c]
      simp only [mul_assoc]
      rw [← mul_assoc d', hd', one_mul, ← mul_assoc (E.sigma j c₁'), ← map_mul, hc₁', map_one,
        one_mul, hc₂']
    · rw [hmono_α, ← mul_assoc (E.var i), hvij, add_mul, add_mul, Finset.sum_mul]
      simp only [mul_assoc]
      rw [hv₁]
      have hvj : E.var j * (E.toRingHom c₁ * E.monomial α' + p₁) =
          E.toRingHom (E.sigma j c₁ * c₂) * E.monomial (Pi.single i 1 + α) +
            (E.toRingHom (E.sigma j c₁) * p₂ + E.toRingHom (E.delta j c₁) * E.monomial α' +
              E.var j * p₁) := by
        rw [mul_add, ← mul_assoc, E.var_mul_toRingHom j c₁, add_mul, mul_assoc, hv₂, hidx,
          mul_add, ← mul_assoc, ← map_mul]
        abel
      rw [hvj, mul_add, ← mul_assoc, ← map_mul]
      simp only [c, p, add_assoc]
    · by_cases hp0 : p = 0
      · exact Or.inl hp0
      refine Or.inr ?_
      dsimp only [p]
      have h1 : E.degree (E.toRingHom (E.sigma j c₁) * p₂) < totalDeg α + 1 := by
        rcases hp₂ with rfl | hp₂
        · simp [hdeg_α]
        · exact (E.degree_toRingHom_mul_le _ _).trans_lt (by simpa [hdeg_α'] using hp₂)
      have h2 : E.degree (E.toRingHom (E.delta j c₁) * E.monomial α') < totalDeg α + 1 :=
        (E.degree_toRingHom_mul_le _ _).trans_lt ((E.degree_monomial_le _).trans_lt
          (by rw [hdeg_α']; exact Nat.lt_succ_self _))
      have h3 : E.degree (E.var j * p₁) < totalDeg α + 1 := by
        rcases hvp₁ with hvp₁ | hvp₁
        · rw [hvp₁, degree_zero]
          omega
        · exact hvp₁.trans_lt (by omega)
      have h4 : E.degree (E.toRingHom r₀ * E.monomial β) < totalDeg α + 1 :=
        (E.degree_toRingHom_mul_le _ _).trans_lt ((E.degree_monomial_le _).trans_lt (by omega))
      have h5 : E.degree (∑ k : Fin n, E.toRingHom (r k) * (E.var k * E.monomial β)) <
          totalDeg α + 1 := by
        refine (E.degree_finset_sum_le _ _ fun k _ ↦ ?_).trans_lt (by omega : totalDeg β + 1 < _)
        rcases ih β hgr_β k with ⟨ck, pk, _, hvk, hpk⟩
        exact (E.degree_toRingHom_mul_le _ _).trans
          (E.degree_var_mul_monomial_of_bound ⟨ck, pk, hvk, hpk⟩)
      exact (E.degree_add_le _ _).trans_lt (max_lt ((E.degree_toRingHom_mul_le _ _).trans_lt
        ((E.degree_add_le _ _).trans_lt (max_lt ((E.degree_add_le _ _).trans_lt (max_lt h1 h2))
          h3)))
        ((E.degree_add_le _ _).trans_lt (max_lt h4 h5)))

/-- Multiplying on the left by `E.var i` increases total degree by at most `1`. -/
theorem degree_var_mul_le (E : SkewPBWExtension R A n) (i : Fin n) (f : A) :
    E.degree (E.var i * f) ≤ E.degree f + 1 := by
  conv_lhs => rw [← E.sum_monomial_eq f]
  rw [Finsupp.sum, Finset.mul_sum]
  refine E.degree_finset_sum_le _ _ fun α hα ↦ ?_
  rcases E.exists_var_mul_monomial_aux α i with ⟨c, p, _, hv, hp⟩
  rw [← mul_assoc, E.var_mul_toRingHom i (E.coeff f α), add_mul, mul_assoc]
  exact (E.degree_add_le _ _).trans (max_le
    ((E.degree_toRingHom_mul_le _ _).trans
      ((E.degree_var_mul_monomial_of_bound ⟨c, p, hv, hp⟩).trans
        (Nat.add_le_add_right (E.le_degree_of_mem_support hα) 1)))
    ((E.degree_toRingHom_mul_le _ _).trans ((E.degree_monomial_le _).trans
      ((E.le_degree_of_mem_support hα).trans (Nat.le_succ _)))))

/-- Multiplying on the left by `E.var i ^ m` increases total degree by at most `m`. -/
theorem degree_var_pow_mul_le (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (f : A) :
    E.degree (E.var i ^ m * f) ≤ m + E.degree f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (E.degree_var_mul_le i _).trans (by omega)

private theorem degree_list_prod_mul_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ)
    (l : List (Fin n)) (f : A) :
    E.degree ((l.map fun i ↦ E.var i ^ α i).prod * f) ≤ (l.map α).sum + E.degree f := by
  induction l with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    exact (E.degree_var_pow_mul_le i (α i) _).trans (by omega)

/-- Multiplying on the left by `E.monomial α` increases total degree by at most `totalDeg α`. -/
theorem degree_monomial_mul_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (f : A) :
    E.degree (E.monomial α * f) ≤ totalDeg α + E.degree f := by
  rw [monomial_eq_finRange_prod]
  exact (E.degree_list_prod_mul_le α (List.finRange n) f).trans_eq
    (by rw [totalDeg_def, Fin.sum_univ_def])

private theorem degree_mul_list_prod_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ)
    (l : List (Fin n)) (g : A) :
    E.degree (g * (l.map fun i ↦ E.var i ^ α i).prod) ≤ E.degree g + (l.map α).sum := by
  induction l generalizing g with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc]
    refine (ih (g * E.var i ^ α i)).trans ?_
    have hgi : E.degree (g * E.var i ^ α i) ≤ E.degree g + α i := by
      conv_lhs => rw [← E.sum_monomial_eq g]
      rw [Finsupp.sum, Finset.sum_mul]
      refine E.degree_finset_sum_le _ _ fun γ hγ ↦ ?_
      rw [mul_assoc, ← E.monomial_single i (α i)]
      refine (E.degree_toRingHom_mul_le _ _).trans ((E.degree_monomial_mul_le γ _).trans ?_)
      have h1 := E.degree_monomial_le (Pi.single i (α i))
      rw [totalDeg_single] at h1
      exact Nat.add_le_add (E.le_degree_of_mem_support hγ) h1
    omega

/-- Total degree of `E.skewDiffPoly i m s` is strictly less than `m` (or `0` when `m = 0`). -/
theorem degree_skewDiffPoly_lt (E : SkewPBWExtension R A n) (i : Fin n) (m : ℕ) (s : R) :
    E.skewDiffPoly i m s = 0 ∨ E.degree (E.skewDiffPoly i m s) < m := by
  rw [skewDiffPoly]
  refine E.degree_finset_sum_lt Finset.univ _ fun j _ ↦ ?_
  by_cases hterm :
      E.var i ^ (m - 1 - j.val) * E.toRingHom (E.delta i ((E.sigma i)^[j.val] s)) *
        E.var i ^ j.val = 0
  · exact Or.inl hterm
  refine Or.inr ?_
  rw [mul_assoc, ← E.monomial_single i j.val]
  have hdeg : E.degree (E.var i ^ (m - 1 - j.val) *
      (E.toRingHom (E.delta i ((E.sigma i)^[j.val] s)) * E.monomial (Pi.single i j.val))) ≤
      (m - 1 - j.val) + j.val := by
    refine (E.degree_var_pow_mul_le i (m - 1 - j.val) _).trans ?_
    have h1 := (E.degree_toRingHom_mul_le (E.delta i ((E.sigma i)^[j.val] s))
      (E.monomial (Pi.single i j.val))).trans (E.degree_monomial_le (Pi.single i j.val))
    rw [totalDeg_single] at h1
    omega
  have hjlt : j.val < m := j.isLt
  omega

omit [Ring R] [Ring A] in
private theorem sum_take_add_add_sum_drop (α : Fin n → ℕ) (k : Fin n) :
    (((List.finRange n).take k.val).map α).sum + α k +
      (((List.finRange n).drop (k.val + 1)).map α).sum = totalDeg α := by
  have hsplit : List.finRange n =
      (List.finRange n).take k.val ++ k :: (List.finRange n).drop (k.val + 1) := by
    have hk : k.val < (List.finRange n).length := by simp
    conv_lhs => rw [← List.take_append_drop k.val (List.finRange n), List.drop_eq_getElem_cons hk]
    simp
  have hmap : ((List.finRange n).map α).sum = totalDeg α := by
    rw [totalDeg_def, Fin.sum_univ_def]
  conv_rhs => rw [← hmap, hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, add_assoc]

/-- The remainder `E.monomial α * E.toRingHom r - E.toRingHom (E.sigmaPow α r) * E.monomial α` is
`0` or has total degree `< totalDeg α`. -/
theorem degree_monomial_mul_toRingHom_sub_lt (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    let p := E.monomial α * E.toRingHom r - E.toRingHom (E.sigmaPow α r) * E.monomial α
    p = 0 ∨ E.degree p < totalDeg α := by
  dsimp only
  rw [E.monomial_mul_toRingHom_eq α r, add_sub_cancel_right]
  refine E.degree_finset_sum_lt Finset.univ _ fun k _ ↦ ?_
  by_cases hak : α k = 0
  · simp [hak]
  rcases E.degree_skewDiffPoly_lt k (α k) (E.sigmaTail α (k.val + 1) r) with h0 | hlt
  · simp [h0]
  by_cases hterm : E.monomialPrefix α k.val * E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) *
      E.monomialSuffix α (k.val + 1) = 0
  · exact Or.inl hterm
  refine Or.inr ?_
  have hdeg_pre : ∀ (m : ℕ) (g : A),
      E.degree (E.monomialPrefix α m * g) ≤
        (((List.finRange n).take m).map α).sum + E.degree g := by
    intro m g
    rw [monomialPrefix_def]
    exact E.degree_list_prod_mul_le α ((List.finRange n).take m) g
  have hdeg_suf : ∀ (m : ℕ) (g : A),
      E.degree (g * E.monomialSuffix α m) ≤
        E.degree g + (((List.finRange n).drop m).map α).sum := by
    intro m g
    rw [monomialSuffix_def]
    exact E.degree_mul_list_prod_le α ((List.finRange n).drop m) g
  have h1 :
      E.degree (E.monomialPrefix α k.val * E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r) *
        E.monomialSuffix α (k.val + 1)) ≤ (((List.finRange n).take k.val).map α).sum +
        E.degree (E.skewDiffPoly k (α k) (E.sigmaTail α (k.val + 1) r)) +
        (((List.finRange n).drop (k.val + 1)).map α).sum :=
    (hdeg_suf (k.val + 1) _).trans (Nat.add_le_add_right (hdeg_pre k.val _) _)
  have hsum := sum_take_add_add_sum_drop α k
  omega

private theorem unique_normalForm_of_lt {c₁ c₂ : R} {p₁ p₂ : A} {γ : Fin n → ℕ}
    (E : SkewPBWExtension R A n)
    (heq : E.toRingHom c₁ * E.monomial γ + p₁ = E.toRingHom c₂ * E.monomial γ + p₂)
    (hp₁ : p₁ = 0 ∨ E.degree p₁ < totalDeg γ) (hp₂ : p₂ = 0 ∨ E.degree p₂ < totalDeg γ) :
    c₁ = c₂ ∧ p₁ = p₂ := by
  have h0 : ∀ p : A, (p = 0 ∨ E.degree p < totalDeg γ) → E.coeff p γ = 0 := by
    rintro p (rfl | hdeg) <;> [simp; exact E.coeff_eq_zero_of_degree_lt hdeg]
  have hc : c₁ = c₂ := by simpa [h0 p₁ hp₁, h0 p₂ hp₂] using congr_arg (fun x ↦ E.coeff x γ) heq
  refine ⟨hc, ?_⟩
  rw [hc] at heq
  exact add_left_cancel heq

/-- **Gallego–Lezama (2011) Theorem 7(1)**: unique normal form for `E.monomial α * E.toRingHom r`.
-/
theorem existsUnique_monomial_mul_toRingHom (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    ∃! cp : R × A, E.monomial α * E.toRingHom r = E.toRingHom cp.1 * E.monomial α + cp.2 ∧
      (cp.2 = 0 ∨ E.degree cp.2 < totalDeg α) := by
  let p₀ := E.monomial α * E.toRingHom r - E.toRingHom (E.sigmaPow α r) * E.monomial α
  have heq₀ : E.monomial α * E.toRingHom r = E.toRingHom (E.sigmaPow α r) * E.monomial α + p₀ := by
    dsimp only [p₀]
    abel
  have hp₀ := E.degree_monomial_mul_toRingHom_sub_lt α r
  refine ⟨⟨E.sigmaPow α r, p₀⟩, ⟨heq₀, hp₀⟩, ?_⟩
  rintro ⟨c, p⟩ ⟨heq, hp⟩
  obtain ⟨rfl, rfl⟩ := unique_normalForm_of_lt E (heq.symm.trans heq₀) hp hp₀
  rfl

private theorem exists_monomial_mul_monomial_aux (E : SkewPBWExtension R A n) :
    ∀ (α β : Fin n → ℕ),
      ∃ (c : R) (p : A), ((∃ c' : R, c' * c = 1) ∧ (E.IsBijective → IsUnit c)) ∧
        E.monomial α * E.monomial β = E.toRingHom c * E.monomial (α + β) + p ∧
        (p = 0 ∨ E.degree p < totalDeg (α + β)) := by
  intro α
  induction α using (wellFounded_grLexLT n).induction with
  | h α ih =>
    intro β
    by_cases hα0 : α = 0
    · subst hα0
      refine ⟨1, 0, ⟨⟨1, one_mul 1⟩, fun _ ↦ isUnit_one⟩, by simp, Or.inl rfl⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hα0
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i : Fin n := S.min' hSne
    have hai : α i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    let α' : Fin n → ℕ := Function.update α i (α i - 1)
    have hα_eq : Pi.single i 1 + α' = α := by
      ext l
      by_cases hli : l = i
      · subst hli
        simp only [α', Pi.add_apply, Pi.single_eq_same, Function.update_self]
        omega
      · simp [α', hli]
    have hmono_α : E.monomial α = E.var i * E.monomial α' := by
      rw [E.monomial_eq_var_mul_of_forall_lt_zero fun l hli ↦ by
        have hlnot : l ∉ S := fun hlS ↦ (not_le_of_gt hli) (Finset.min'_le S l hlS)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hlnot
        simp [α', ne_of_lt hli, hlnot], hα_eq]
    have hdeg_α : totalDeg α = totalDeg α' + 1 := by
      rw [← hα_eq, totalDeg_add, totalDeg_single, add_comm]
    rcases ih α' ((grLexLT_iff α' α).mpr (Or.inl (by omega))) β with
      ⟨c₁, p₁, ⟨⟨c₁', hc₁'⟩, hu₁⟩, hm₁, hp₁⟩
    rcases E.exists_var_mul_monomial_aux (α' + β) i with
      ⟨c₂, p₂, ⟨⟨c₂', hc₂'⟩, hu₂⟩, hv₂, hp₂⟩
    have hidx : Pi.single i 1 + (α' + β) = α + β := by rw [← add_assoc, hα_eq]
    let p : A :=
      E.toRingHom (E.sigma i c₁) * p₂ + E.toRingHom (E.delta i c₁) * E.monomial (α' + β) +
        E.var i * p₁
    refine ⟨E.sigma i c₁ * c₂, p,
      ⟨⟨c₂' * E.sigma i c₁', ?_⟩, fun hE ↦ ((hu₁ hE).map (E.sigma i)).mul (hu₂ hE)⟩, ?_, ?_⟩
    · rw [← mul_assoc, mul_assoc c₂', ← map_mul, hc₁', map_one, mul_one, hc₂']
    · rw [hmono_α, mul_assoc, hm₁, mul_add, ← mul_assoc, E.var_mul_toRingHom i c₁, add_mul,
        mul_assoc, hv₂, hidx, mul_add, ← mul_assoc, ← map_mul]
      dsimp only [p]
      abel
    · by_cases hrem : p = 0
      · exact Or.inl hrem
      refine Or.inr ?_
      dsimp only [p]
      have hdeg_sum : totalDeg (α + β) = totalDeg (α' + β) + 1 := by
        rw [totalDeg_add, totalDeg_add, hdeg_α]
        omega
      refine (E.degree_add_le _ _).trans_lt (max_lt ((E.degree_add_le _ _).trans_lt (max_lt ?_ ?_))
        ?_)
      · rcases hp₂ with rfl | hp₂
        · simp [hdeg_sum]
        · exact (E.degree_toRingHom_mul_le _ _).trans_lt (by simpa [hdeg_sum] using hp₂)
      · exact (E.degree_toRingHom_mul_le _ _).trans_lt ((E.degree_monomial_le _).trans_lt
          (by omega))
      · rcases hp₁ with rfl | hp₁
        · simp [hdeg_sum]
        · exact (E.degree_var_mul_le i p₁).trans_lt (by omega)

/-- **Gallego–Lezama (2011) Theorem 7(2)**: unique normal form for `E.monomial α * E.monomial β`.
-/
theorem existsUnique_monomial_mul_monomial (E : SkewPBWExtension R A n) (α β : Fin n → ℕ) :
    ∃! cp : R × A, E.monomial α * E.monomial β = E.toRingHom cp.1 * E.monomial (α + β) + cp.2 ∧
      (cp.2 = 0 ∨ E.degree cp.2 < totalDeg (α + β)) := by
  rcases E.exists_monomial_mul_monomial_aux α β with ⟨c, p, _, heq, hp⟩
  refine ⟨⟨c, p⟩, ⟨heq, hp⟩, ?_⟩
  rintro ⟨c', p'⟩ ⟨heq', hp'⟩
  obtain ⟨rfl, rfl⟩ := unique_normalForm_of_lt E (heq'.symm.trans heq) hp' hp
  rfl

/-- Leading coefficient `c_{α, β} : R` of `E.monomial α * E.monomial β` at `α + β`. -/
noncomputable def monomialMulLeadCoeff (E : SkewPBWExtension R A n)
    (α β : Fin n → ℕ) : R :=
  E.coeff (E.monomial α * E.monomial β) (α + β)

/-- Definitional unfolding of `SkewPBWExtension.monomialMulLeadCoeff`. -/
theorem monomialMulLeadCoeff_def (E : SkewPBWExtension R A n) (α β : Fin n → ℕ) :
    E.monomialMulLeadCoeff α β = E.coeff (E.monomial α * E.monomial β) (α + β) := by
  rw [monomialMulLeadCoeff]

private theorem monomialMulLeadCoeff_eq (E : SkewPBWExtension R A n) {α β : Fin n → ℕ}
    {c : R} {p : A} (heq : E.monomial α * E.monomial β = E.toRingHom c * E.monomial (α + β) + p)
    (hp : p = 0 ∨ E.degree p < totalDeg (α + β)) : E.monomialMulLeadCoeff α β = c := by
  have hcp : E.coeff p (α + β) = 0 := by
    rcases hp with rfl | hdeg <;> [simp; exact E.coeff_eq_zero_of_degree_lt hdeg]
  rw [monomialMulLeadCoeff, heq]
  simp [hcp]

/-- Normal-form decomposition of `E.monomial α * E.monomial β`. -/
theorem monomial_mul_monomial_eq_leadCoeff_add (E : SkewPBWExtension R A n) (α β : Fin n → ℕ) :
    ∃ p : A, E.monomial α * E.monomial β =
      E.toRingHom (E.monomialMulLeadCoeff α β) * E.monomial (α + β) + p ∧
      (p = 0 ∨ E.degree p < totalDeg (α + β)) := by
  rcases E.exists_monomial_mul_monomial_aux α β with ⟨c, p, _, heq, hp⟩
  rw [E.monomialMulLeadCoeff_eq heq hp]
  exact ⟨p, heq, hp⟩

/-- Every `E.monomialMulLeadCoeff α β` is left-invertible in `R`. -/
theorem exists_left_inv_monomialMulLeadCoeff (E : SkewPBWExtension R A n)
    (α β : Fin n → ℕ) :
    ∃ c' : R, c' * E.monomialMulLeadCoeff α β = 1 := by
  rcases E.exists_monomial_mul_monomial_aux α β with ⟨c, p, ⟨hinv, _⟩, heq, hp⟩
  rwa [E.monomialMulLeadCoeff_eq heq hp]

/-- Over a nontrivial ring `R`, `E.monomialMulLeadCoeff α β` is nonzero. -/
theorem monomialMulLeadCoeff_ne_zero (E : SkewPBWExtension R A n) [Nontrivial R]
    (α β : Fin n → ℕ) : E.monomialMulLeadCoeff α β ≠ 0 := by
  intro h0
  rcases E.exists_left_inv_monomialMulLeadCoeff α β with ⟨c', hc'⟩
  rw [h0, mul_zero] at hc'
  exact zero_ne_one hc'

/-- In a bijective SPBW extension, every `E.monomialMulLeadCoeff α β` is a unit. -/
theorem IsBijective.isUnit_monomialMulLeadCoeff {E : SkewPBWExtension R A n}
    (hE : E.IsBijective) (α β : Fin n → ℕ) : IsUnit (E.monomialMulLeadCoeff α β) := by
  rcases E.exists_monomial_mul_monomial_aux α β with ⟨c, p, ⟨_, hu⟩, heq, hp⟩
  rw [E.monomialMulLeadCoeff_eq heq hp]
  exact hu hE

/-- Leading coefficient of `E.monomial 0 * E.monomial β` is `1`. -/
@[simp]
theorem monomialMulLeadCoeff_zero_left (E : SkewPBWExtension R A n) (β : Fin n → ℕ) :
    E.monomialMulLeadCoeff 0 β = 1 := by
  simp [monomialMulLeadCoeff]

/-- Leading coefficient of `E.monomial α * E.monomial 0` is `1`. -/
@[simp]
theorem monomialMulLeadCoeff_zero_right (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.monomialMulLeadCoeff α 0 = 1 := by
  simp [monomialMulLeadCoeff]

/-- For `i < j`, `E.monomialMulLeadCoeff (Pi.single j 1) (Pi.single i 1)` equals
`E.commCoeff i j`. -/
theorem monomialMulLeadCoeff_pair_of_lt (E : SkewPBWExtension R A n)
    {i j : Fin n} (_hij : i < j) :
    E.monomialMulLeadCoeff (Pi.single j 1) (Pi.single i 1) = E.commCoeff i j := by
  rw [monomialMulLeadCoeff, monomial_single_one, monomial_single_one,
    add_comm (Pi.single j 1) (Pi.single i 1), commCoeff_def]

/-- Total degree is subadditive under multiplication in `A`. -/
theorem degree_mul_le (E : SkewPBWExtension R A n) (f g : A) :
    E.degree (f * g) ≤ E.degree f + E.degree g := by
  conv_lhs => rw [← E.sum_monomial_eq f, ← E.sum_monomial_eq g]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine E.degree_finset_sum_le _ _ fun α hα ↦ ?_
  rw [Finset.mul_sum]
  refine E.degree_finset_sum_le _ _ fun β hβ ↦ ?_
  calc
    E.degree (E.toRingHom (E.coeff f α) * E.monomial α *
        (E.toRingHom (E.coeff g β) * E.monomial β))
        ≤ E.degree (E.monomial α * (E.toRingHom (E.coeff g β) * E.monomial β)) := by
          rw [mul_assoc]
          exact E.degree_toRingHom_mul_le _ _
    _ ≤ totalDeg α + E.degree (E.toRingHom (E.coeff g β) * E.monomial β) :=
      E.degree_monomial_mul_le α _
    _ ≤ totalDeg α + totalDeg β :=
      Nat.add_le_add_left ((E.degree_toRingHom_mul_le _ _).trans (E.degree_monomial_le β)) _
    _ ≤ E.degree f + E.degree g :=
      Nat.add_le_add (E.le_degree_of_mem_support hα) (E.le_degree_of_mem_support hβ)

/-- Coefficient of a four-fold product `E.toRingHom a * E.monomial α' * E.toRingHom b *
E.monomial β'` at an exponent `γ` of total degree at least `totalDeg (α' + β')`. -/
theorem coeff_four_mul_of_le (E : SkewPBWExtension R A n) (a b : R) {α' β' γ : Fin n → ℕ}
    (hle : totalDeg (α' + β') ≤ totalDeg γ) :
    E.coeff (E.toRingHom a * E.monomial α' * E.toRingHom b * E.monomial β') γ =
      if α' + β' = γ then
        a * E.sigmaPow α' b * E.monomialMulLeadCoeff α' β'
      else 0 := by
  rcases E.monomial_mul_monomial_eq_leadCoeff_add α' β' with ⟨p_m, hm_eq, hm_deg⟩
  rw [E.mul_monomial_mul_toRingHom_mul_monomial_eq a α' b β', hm_eq, mul_add]
  have hlead : E.toRingHom (a * E.sigmaPow α' b) *
      (E.toRingHom (E.monomialMulLeadCoeff α' β') * E.monomial (α' + β')) =
      E.toRingHom (a * E.sigmaPow α' b * E.monomialMulLeadCoeff α' β') *
        E.monomial (α' + β') := by
    rw [← mul_assoc, ← map_mul]
  rw [hlead]
  have hp_m0 : E.coeff (E.toRingHom (a * E.sigmaPow α' b) * p_m) γ = 0 := by
    rcases hm_deg with rfl | hm_deg
    · simp
    · exact E.coeff_eq_zero_of_degree_lt
        ((E.degree_toRingHom_mul_le _ _).trans_lt (lt_of_lt_of_le hm_deg hle))
  have hsum0 : E.coeff (∑ k : Fin n, E.toRingHom a * E.monomialPrefix α' k.val *
      E.skewDiffPoly k (α' k) (E.sigmaTail α' (k.val + 1) b) *
      E.monomialSuffix α' (k.val + 1) * E.monomial β') γ = 0 := by
    have hrem_deg := E.degree_monomial_mul_toRingHom_sub_lt α' b
    dsimp only at hrem_deg
    rw [E.monomial_mul_toRingHom_eq α' b, add_sub_cancel_right] at hrem_deg
    let s := ∑ k : Fin n, E.monomialPrefix α' k.val *
      E.skewDiffPoly k (α' k) (E.sigmaTail α' (k.val + 1) b) * E.monomialSuffix α' (k.val + 1)
    have hsum_eq : (∑ k : Fin n, E.toRingHom a * E.monomialPrefix α' k.val *
        E.skewDiffPoly k (α' k) (E.sigmaTail α' (k.val + 1) b) *
        E.monomialSuffix α' (k.val + 1) * E.monomial β') = E.toRingHom a * s * E.monomial β' := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_assoc]
    rw [hsum_eq]
    rcases hrem_deg with hs0 | hsdeg
    · simp [s, hs0]
    refine E.coeff_eq_zero_of_degree_lt ?_
    calc
      E.degree (E.toRingHom a * s * E.monomial β')
          ≤ E.degree (E.toRingHom a * s) + E.degree (E.monomial β') := E.degree_mul_le _ _
      _ ≤ E.degree s + totalDeg β' :=
        Nat.add_le_add (E.degree_toRingHom_mul_le _ _) (E.degree_monomial_le β')
      _ < totalDeg α' + totalDeg β' := Nat.add_lt_add_right hsdeg _
      _ ≤ totalDeg γ := by rw [← totalDeg_add]; exact hle
  rw [coeff_add, coeff_add, add_apply, add_apply, hp_m0, hsum0, add_zero, add_zero,
    coeff_toRingHom_mul_monomial]
  split_ifs with h
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

omit [Ring R] in
private theorem list_prod_single_aux :
    ∀ {m : ℕ} (v : Fin m → A) (k : Fin m),
      (List.ofFn fun i : Fin m ↦ v i ^ (Pi.single k 1 : Fin m → ℕ) i).prod = v k
  | 0, _, k => k.elim0
  | m + 1, v, k => by
    rw [List.ofFn_succ, List.prod_cons]
    cases k using Fin.cases with
    | zero =>
      have h1 : (List.ofFn fun i : Fin m ↦
          v i.succ ^ (Pi.single 0 1 : Fin (m + 1) → ℕ) i.succ).prod = 1 := by
        rw [List.ofFn_eq_map]
        exact prod_map_eq_one_of_forall _ _ fun i _ ↦ by simp
      rw [h1, mul_one]
      simp
    | succ j =>
      have hsub : (fun i : Fin m ↦ v i.succ ^ (Pi.single j.succ 1 : Fin (m + 1) → ℕ) i.succ) =
          (fun i : Fin m ↦ v i.succ ^ (Pi.single j 1 : Fin m → ℕ) i) := by
        ext i
        by_cases hij : i = j <;> simp [hij, Fin.succ_inj]
      rw [hsub, list_prod_single_aux (fun i ↦ v i.succ) j]
      simp

omit [Ring R] in
private theorem list_prod_pair_aux :
    ∀ {m : ℕ} (v : Fin m → A) {a b : Fin m}, a < b →
      (List.ofFn fun i : Fin m ↦
        v i ^ (Pi.single a 1 + Pi.single b 1 : Fin m → ℕ) i).prod = v a * v b
  | 0, _, a, _, _ => a.elim0
  | m + 1, v, a, b, hab => by
    rw [List.ofFn_succ, List.prod_cons]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j =>
        have hsub : (fun i : Fin m ↦
            v i.succ ^ (Pi.single 0 1 + Pi.single j.succ 1 : Fin (m + 1) → ℕ) i.succ) =
            (fun i : Fin m ↦ v i.succ ^ (Pi.single j 1 : Fin m → ℕ) i) := by
          ext i
          by_cases hij : i = j <;> simp [hij, Fin.succ_inj]
        rw [hsub, list_prod_single_aux (fun i ↦ v i.succ) j]
        simp
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.succ_pos i).not_gt
      | succ j =>
        have hsub : (fun l : Fin m ↦
            v l.succ ^ (Pi.single i.succ 1 + Pi.single j.succ 1 : Fin (m + 1) → ℕ) l.succ) =
            (fun l : Fin m ↦ v l.succ ^ (Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) l) := by
          ext l
          simp only [Pi.add_apply, Pi.single_apply, Fin.succ_inj]
        rw [hsub, list_prod_pair_aux (fun l ↦ v l.succ) (Fin.succ_lt_succ_iff.mp hab)]
        simp

private theorem eq_affine_of_support_totalDeg_lt_two (ι' : R →+* A) (v : Fin n → A) (p : A)
    (hp : p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
      p = cs.sum (fun γ s ↦ ι' s * (List.ofFn fun i : Fin n ↦ v i ^ γ i).prod) ∧
      ∀ γ ∈ cs.support, totalDeg γ < 2) :
    ∃ (r₀ : R) (r : Fin n → R), p = ι' r₀ + ∑ k : Fin n, ι' (r k) * v k := by
  rcases hp with rfl | ⟨cs, hcs, hdeg⟩
  · exact ⟨0, fun _ ↦ 0, by simp⟩
  let F : (Fin n → ℕ) → R → A := fun γ s ↦ ι' s * (List.ofFn fun i : Fin n ↦ v i ^ γ i).prod
  let S : Finset (Fin n → ℕ) := insert 0 (Finset.univ.image fun k : Fin n ↦ Pi.single k 1)
  have hsub : cs.support ⊆ S := by
    intro γ hγ
    have hlt2 : totalDeg γ < 2 := hdeg γ hγ
    by_cases h0 : totalDeg γ = 0
    · rw [totalDeg_eq_zero_iff] at h0
      subst h0
      exact Finset.mem_insert_self 0 _
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ h0 (totalDeg_eq_zero_iff.mpr h))
    have h1 : totalDeg γ = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) (Nat.pos_of_ne_zero h0)
    have hkpos : 0 < γ k := Nat.pos_of_ne_zero hk
    have hγk : γ = Pi.single k 1 := by
      ext l
      by_cases hlk : l = k
      · subst hlk
        have hle : γ l ≤ totalDeg γ := by
          rw [totalDeg_def]
          exact Finset.single_le_sum (fun m _ ↦ Nat.zero_le (γ m)) (Finset.mem_univ l)
        rw [h1] at hle
        simp only [Pi.single_eq_same]
        omega
      · have hle2 : γ k + γ l ≤ totalDeg γ := by
          rw [totalDeg_def]
          have h := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({k, l} : Finset (Fin n))) (fun m _ _ ↦ Nat.zero_le (γ m))
          rw [Finset.sum_pair (Ne.symm hlk)] at h
          exact h
        rw [h1] at hle2
        simp only [Pi.single_eq_of_ne hlk]
        omega
    rw [hγk]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  have h0not : (0 : Fin n → ℕ) ∉ Finset.univ.image (fun k : Fin n ↦ Pi.single k 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    have h01 := congr_fun hk k
    simp at h01
  refine ⟨cs 0, fun k ↦ cs (Pi.single k 1), ?_⟩
  rw [hcs, Finsupp.sum_of_support_subset cs hsub F (fun γ ↦ by simp [F]), Finset.sum_insert h0not,
    Finset.sum_image (fun a _ b _ hab ↦
      Pi.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) hab)]
  congr 1
  · simp [F]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [F, list_prod_single_aux v k]

private theorem normalForm_pair_comm (ι : R →+* A) (var : Fin n → A)
    (hmul : ∀ α β : Fin n → ℕ,
      ∃ c : R, (∃ c' : R, c' * c = 1) ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod *
            (List.ofFn fun i : Fin n ↦ var i ^ β i).prod =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ (α + β) i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg (α + β)))
    {a b : Fin n} (hab : a < b) :
    ∃ d : R, (∃ d' : R, d' * d = 1) ∧ ∃ (r₀ : R) (r : Fin n → R),
      var b * var a = ι d * (var a * var b) + (ι r₀ + ∑ k : Fin n, ι (r k) * var k) := by
  rcases hmul (Pi.single b 1) (Pi.single a 1) with ⟨d, hd, p, heq, hp⟩
  rw [list_prod_single_aux var b, list_prod_single_aux var a,
    add_comm (Pi.single b 1) (Pi.single a 1), list_prod_pair_aux var hab] at heq
  rcases eq_affine_of_support_totalDeg_lt_two ι var p (by
    rcases hp with rfl | ⟨cs, hcs, hdeg⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨cs, hcs, fun γ hγ ↦ by
        have := hdeg γ hγ
        simp at this
        omega⟩) with ⟨r₀, r, rfl⟩
  exact ⟨d, hd, r₀, r, heq⟩

/-- **Gallego–Lezama (2011) Theorem 7 Converse**: normal-form scalar and monomial multiplication
conditions together with a free left `R`-basis of ordered monomials induce a canonical
`SkewPBWExtension R A n`. -/
noncomputable def ofNormalForm (ι : R →+* A) (hι : Function.Injective ι) [Nontrivial R]
    (var : Fin n → A)
    (hbasis : ∀ f : A, ∃! c : (Fin n → ℕ) →₀ R,
      f = c.sum (fun α r ↦ ι r * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod))
    (hscalar : ∀ (α : Fin n → ℕ) (r : R), r ≠ 0 →
      ∃ c : R, c ≠ 0 ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod * ι r =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg α))
    (hmul : ∀ α β : Fin n → ℕ,
      ∃ c : R, (∃ c' : R, c' * c = 1) ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod *
            (List.ofFn fun i : Fin n ↦ var i ^ β i).prod =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ (α + β) i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg (α + β))) :
    SkewPBWExtension R A n where
  toRingHom := ι
  injective_toRingHom := hι
  var := var
  existsUnique_finsupp_sum := hbasis
  comm_var_scalar i r hr := by
    rcases hscalar (Pi.single i 1) r hr with ⟨c, hc, p, hcomm, hp⟩
    rw [list_prod_single_aux var i] at hcomm
    have hp_b : ∃ b : R, p = ι b := by
      rcases hp with rfl | ⟨cs, hcs, hdeg⟩
      · exact ⟨0, by simp⟩
      have hsub : cs.support ⊆ {0} := fun γ hγ ↦ by
        have hlt1 : totalDeg γ < 1 := by simpa using hdeg γ hγ
        exact Finset.mem_singleton.mpr (totalDeg_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt1))
      refine ⟨cs 0, ?_⟩
      rw [hcs, Finsupp.sum_of_support_subset cs hsub
        (fun γ s ↦ ι s * (List.ofFn fun j : Fin n ↦ var j ^ γ j).prod) (fun _ ↦ by simp)]
      simp
    rcases hp_b with ⟨b, rfl⟩
    exact ⟨c, hc, b, sub_eq_of_eq_add' hcomm⟩
  comm_var_var i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases normalForm_pair_comm ι var hmul hij with ⟨d, ⟨d', hd'⟩, r₀, r, heq⟩
      have hd : d ≠ 0 := fun hd0 ↦ by rw [hd0, mul_zero] at hd'; exact zero_ne_one hd'
      exact ⟨d, hd, r₀, r, sub_eq_of_eq_add' heq⟩
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · rcases normalForm_pair_comm ι var hmul hji with ⟨d', ⟨d, hd⟩, s₀, s, heq⟩
      have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hd; exact zero_ne_one hd
      refine ⟨d, hd0, -(d * s₀), fun k ↦ -(d * s k), ?_⟩
      have hmuld : ι d * (var i * var j) =
          var j * var i + (ι (d * s₀) + ∑ k : Fin n, ι (d * s k) * var k) := by
        rw [heq, mul_add, ← mul_assoc, ← map_mul, hd, map_one, one_mul]
        simp only [mul_add, ← mul_assoc, ← map_mul, Finset.mul_sum]
      dsimp only
      rw [sub_eq_iff_eq_add']
      calc
        var j * var i = ι d * (var i * var j) - (ι (d * s₀) + ∑ k : Fin n, ι (d * s k) * var k) :=
          eq_sub_of_add_eq hmuld.symm
        _ = (ι (-(d * s₀)) + ∑ k : Fin n, ι (-(d * s k)) * var k) + ι d * (var i * var j) := by
          rw [sub_eq_neg_add]
          simp only [neg_add, map_neg, neg_mul, Finset.sum_neg_distrib]
        _ = _ := add_comm _ _

/-- The scalar homomorphism of `ofNormalForm` is `ι`. -/
@[simp]
theorem ofNormalForm_toRingHom (ι : R →+* A) (hι : Function.Injective ι) [Nontrivial R]
    (var : Fin n → A)
    (hbasis : ∀ f : A, ∃! c : (Fin n → ℕ) →₀ R,
      f = c.sum (fun α r ↦ ι r * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod))
    (hscalar : ∀ (α : Fin n → ℕ) (r : R), r ≠ 0 →
      ∃ c : R, c ≠ 0 ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod * ι r =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg α))
    (hmul : ∀ α β : Fin n → ℕ,
      ∃ c : R, (∃ c' : R, c' * c = 1) ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod *
            (List.ofFn fun i : Fin n ↦ var i ^ β i).prod =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ (α + β) i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg (α + β))) :
    (ofNormalForm ι hι var hbasis hscalar hmul).toRingHom = ι := by
  rw [ofNormalForm]

/-- The `i`-th indeterminate of `ofNormalForm` is `var i`. -/
@[simp]
theorem ofNormalForm_var (ι : R →+* A) (hι : Function.Injective ι) [Nontrivial R]
    (var : Fin n → A)
    (hbasis : ∀ f : A, ∃! c : (Fin n → ℕ) →₀ R,
      f = c.sum (fun α r ↦ ι r * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod))
    (hscalar : ∀ (α : Fin n → ℕ) (r : R), r ≠ 0 →
      ∃ c : R, c ≠ 0 ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod * ι r =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ α i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg α))
    (hmul : ∀ α β : Fin n → ℕ,
      ∃ c : R, (∃ c' : R, c' * c = 1) ∧ ∃ p : A,
        (List.ofFn fun i : Fin n ↦ var i ^ α i).prod *
            (List.ofFn fun i : Fin n ↦ var i ^ β i).prod =
          ι c * (List.ofFn fun i : Fin n ↦ var i ^ (α + β) i).prod + p ∧
        (p = 0 ∨ ∃ cs : (Fin n → ℕ) →₀ R,
          p = cs.sum (fun γ s ↦ ι s * (List.ofFn fun i : Fin n ↦ var i ^ γ i).prod) ∧
          ∀ γ ∈ cs.support, totalDeg γ < totalDeg (α + β)))
    (i : Fin n) :
    (ofNormalForm ι hι var hbasis hscalar hmul).var i = var i := by
  rw [ofNormalForm]

end ReyesAndGallegoLezama

end SkewPBWExtension
