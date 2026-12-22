module

public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import PaperLib.NumberTheory.LFunctions.DirichletTwistedBounds

import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Twisted Second Moment Asymptotic for Primitive Dirichlet $L$-Functions

Unconditional asymptotic formula for the twisted second moment of `χ.LFunction (1 / 2)` over
primitive (`DirichletCharacter.primitiveFinset ℂ q`) Dirichlet characters modulo a prime `q`,
twisted by short Dirichlet polynomials of length `L ≤ q ^ (1 / 10)`.

## Main declarations

* `DirichletCharacter.exists_twisted_second_moment_asymptotic`: unconditional asymptotic
  `∑_{χ ∈ primitiveFinset ℂ q} |L(1/2, χ)|^2 |∑_{m ≤ L} a_m χ(m)|^2`
  `= φ(q) ∑_{m₁, m₂ ≤ L} (gcd(m₁, m₂) / √(m₁ m₂)) a_{m₁} conj(a_{m₂})`
  `    * (log (q * gcd(m₁, m₂)^2 / (m₁ m₂)) + cMain) + O(q ^ (19 / 20) ∑ |a_m|^2)`.
* `DirichletCharacter.primitiveFinset_three_nonempty`,
  `DirichletCharacter.exists_twisted_second_moment_witness_three`: explicit instances at modulus
  `q = 3` and polynomial length `L = 1`.

## References

* Peng Gao, *Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*,
  arXiv:2412.02080 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory AnalyticNumberTheory
open scoped ComplexConjugate Topology

namespace DirichletCharacter

private lemma norm_char_mul_inv_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℕ) :
    ‖χ (a : ZMod q) * χ⁻¹ (b : ZMod q)‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _) |>.trans (χ⁻¹.norm_le_one _)

private lemma summable_T_of_bound {C₃ q : ℝ} (hC₃ : 0 ≤ C₃) (hq : 0 < q) (T : ℕ × ℕ → ℂ)
    (hT_bd : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      ‖T p‖ ≤ C₃ * q ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ))))
    (hT_zero : ∀ p : ℕ × ℕ, ¬ (1 ≤ p.1 ∧ 1 ≤ p.2) → T p = 0) :
    Summable (fun p : ℕ × ℕ ↦ ‖T p‖) := by
  have hdom : Summable (fun p : ℕ × ℕ ↦
      C₃ * q ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ)))) :=
    (summable_prod_nat_rpow (p := 3) (by norm_num)).mul_left _
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
  · exact hT_bd p hp.1 hp.2
  · rw [hT_zero p hp, norm_zero]
    exact mul_nonneg (mul_nonneg hC₃ (Real.rpow_nonneg hq.le _))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma summable_T_filter {T : ℕ × ℕ → ℂ} (hT : Summable (fun p : ℕ × ℕ ↦ ‖T p‖))
    (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    Summable (fun p : ℕ × ℕ ↦ if Q p then T p else 0) :=
  (hT.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    fun p ↦ by split_ifs <;> simp [norm_nonneg]).of_norm

private noncomputable def nonprincipalParityFinset (q : ℕ) (even : Bool) :
    Finset (DirichletCharacter ℂ q) :=
  let _ : DecidablePred (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1 ∧ (even = true ↔ χ.Even)) :=
    Classical.decPred _
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1 ∧ (even = true ↔ χ.Even))

private lemma mem_nonprincipalParityFinset {q : ℕ} {even : Bool} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalParityFinset q even ↔ χ ≠ 1 ∧ (even = true ↔ χ.Even) := by
  classical simp [nonprincipalParityFinset]

private lemma G_cop_pointwise_eq {q m₁ m₂ : ℕ} (hq3 : 3 ≤ q) (hq : q.Prime) (even : Bool)
    (hm₁_ndvd : ¬ q ∣ m₁) (T : ℕ × ℕ → ℂ)
    (hT_zero : ∀ p : ℕ × ℕ, ¬ (1 ≤ p.1 ∧ 1 ≤ p.2) → T p = 0)
    (p : ℕ × ℕ) :
    (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 then
      T p * (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ((q.totient : ℝ) / 2 : ℂ) *
          ((if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) +
            (if even then (1 : ℂ) else -1) *
              (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0)) -
          (if even then (1 : ℂ) else 0)
      else 0)
    else 0) =
      ((q.totient : ℝ) / 2 : ℂ) *
        ((if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) -
          (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) +
          (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) +
          (if even then (1 : ℂ) else -1) *
            (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0)) -
        (if even then (1 : ℂ) else 0) *
          (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then T p else 0) := by
  by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
  · by_cases hcop : ¬ q ∣ p.1 ∧ ¬ q ∣ p.2
    · have hnot_div : ¬ (q ∣ p.1 ∨ q ∣ p.2) := by tauto
      have hmod_p : (((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ)) ↔
          (m₁ * p.1 = m₂ * p.2) ∨
          (((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
            ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ))) := by
        have h1 : (((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ)) ↔
            ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) := by
          rw [one_mul, ← ZMod.intCast_eq_intCast_iff]; push_cast; rfl
        have h2 : m₁ * p.1 = m₂ * p.2 ↔ (m₁ : ℤ) * (p.1 : ℤ) = (m₂ : ℤ) * (p.2 : ℤ) := by
          exact_mod_cast Iff.rfl
        rw [h1, h2]
        tauto
      have hmod_m : (((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ)) ↔
          (((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
            ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ))) := by
        have h1 : (((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ)) ↔
            ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) := by
          rw [neg_one_mul, ← ZMod.intCast_eq_intCast_iff]; push_cast; rfl
        rw [h1]
        refine ⟨fun hm ↦ ⟨hm, fun heq ↦ ?_⟩, fun h ↦ h.1⟩
        have hz : ((2 * (m₁ * p.1) : ℤ) : ZMod q) = 0 := by
          have hmod := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hm
          push_cast at hmod ⊢
          have heq' : ((m₁ : ZMod q) * (p.1 : ZMod q)) = (m₂ : ZMod q) * (p.2 : ZMod q) := by
            exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) heq
          linear_combination hmod + heq'
        have hd2 : q ∣ 2 * (m₁ * p.1) := by
          have hz' : ((2 * (m₁ * p.1) : ℕ) : ZMod q) = 0 := by simpa using hz
          exact (ZMod.natCast_eq_zero_iff _ q).mp hz'
        rcases hq.dvd_mul.mp hd2 with hq2 | hqm
        · have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2; omega
        · rcases hq.dvd_mul.mp hqm with hqm1 | hqp1
          · exact hm₁_ndvd hqm1
          · exact hcop.1 hqp1
      have h_sub : ((if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) -
          (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) +
          (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0)) =
          T p * (if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) := by
        have h_d2 : (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2
            then T p else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_div h.1)
        rw [h_d2, sub_zero]
        by_cases h_eq : m₁ * p.1 = m₂ * p.2
        · have hmp : ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) := by rw [h_eq]
          have h_d1 : (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) = T p :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hp.1, hp.2, h_eq⟩)
          have h_d3 : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (h.2.2.2.2.2 (by exact_mod_cast h_eq))
          rw [h_d1, h_d3, add_zero, ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hmp)), mul_one]
        · have hne : (m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ) := by exact_mod_cast h_eq
          have h_d1 : (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (h_eq h.2.2)
          rw [h_d1, zero_add]
          by_cases hmp : ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ)
          · have hp1 := (hmod_p.mp hmp).resolve_left h_eq |>.1
            have h_d3 : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = T p :=
              ite_eq_left_iff.mpr fun nh ↦ False.elim (nh ⟨hcop.1, hcop.2, hp.1, hp.2, hp1, hne⟩)
            rw [h_d3, ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hmp)), mul_one]
          · have hp1 : ¬ ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) :=
              fun h ↦ hmp (hmod_p.mpr (Or.inr ⟨h, hne⟩))
            have h_d3 : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ False.elim (hp1 h.2.2.2.2.1)
            rw [h_d3, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmp h)), mul_zero]
      have h_m : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) =
          T p * (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0) := by
        by_cases hmm : ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ)
        · obtain ⟨hm1, hne⟩ := hmod_m.mp hmm
          rw [ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh ⟨hcop.1, hcop.2, hp.1, hp.2, hm1, hne⟩)),
            ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hmm)), mul_one]
        · have hnot : ¬ (((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
              ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ))) :=
            fun h ↦ hmm (hmod_m.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h.2.2.2.2)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hmm h)), mul_zero]
      have h_ev : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then T p else 0) = T p :=
        ite_eq_left_iff.mpr fun nh ↦ False.elim (nh ⟨hcop.1, hcop.2, hp.1, hp.2⟩)
      rw [h_sub, h_m, h_ev,
        ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hcop)),
        ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hp))]
      ring
    · have hqdiv : q ∣ p.1 ∨ q ∣ p.2 := by tauto
      have h_d12 : (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) -
          (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) =
          0 := by
        by_cases h_d : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2
        · rw [ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh h_d)),
            ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh ⟨hqdiv, h_d⟩)), sub_self]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_d h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h_d h.2)), sub_self]
      have h_d3 : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hcop ⟨h.1, h.2.1⟩)
      have h_m : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hcop ⟨h.1, h.2.1⟩)
      have h_ev : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then T p else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hcop ⟨h.1, h.2.1⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcop h)), h_d12, h_d3, h_m, h_ev]
      ring
  · have hT0 := hT_zero p hp
    have h_l : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 then T p *
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          ((q.totient : ℝ) / 2 : ℂ) *
            ((if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) +
              (if even then (1 : ℂ) else -1) *
                (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0)) -
            (if even then (1 : ℂ) else 0)
        else 0) else 0) = 0 := by
      split_ifs <;> simp [hT0]
    have h_d1 : (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.1, h.2.1⟩)
    have h_d2 : (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2
        then T p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.2.1, h.2.2.1⟩)
    have h_d3 : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.2.2.1, h.2.2.2.1⟩)
    have h_m : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.2.2.1, h.2.2.2.1⟩)
    have h_ev : (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then T p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hp ⟨h.2.2.1, h.2.2.2⟩)
    rw [h_l, h_d1, h_d2, h_d3, h_m, h_ev]
    ring

private lemma tsum_offdiag_T_branch_le {q L : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    (hL : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ)) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {even : Bool} {C₁ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hW1 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₁ * y ^ (-1 / 2 : ℝ))
    (hW3 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₃ * y ^ (-3 : ℝ))
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 L) (hm₂ : m₂ ∈ Finset.Icc 1 L)
    (T : ℕ × ℕ → ℂ)
    (hT_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      T p = secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ))
    (hT_summable : Summable (fun p : ℕ × ℕ ↦ ‖T p‖)) :
    ‖∑' p : ℕ × ℕ,
      (if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0)‖ ≤
      (164 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ + 12000 * C₁) * (q : ℝ) ^ (-3 / 20 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  let f_loc : ℕ × ℕ → ℂ := fun p ↦
    if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
        ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0
  have hS : Summable (fun p : ℕ × ℕ ↦ ‖f_loc p‖) := (summable_T_filter hT_summable _).norm
  have hterm_le : ∀ p : ℕ × ℕ, ‖f_loc p‖ ≤
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
      else 0 := fun p ↦ by
    dsimp [f_loc]
    split_ifs with h1 h2
    · rw [hT_eq p h1.2.2.1 h1.2.2.2.1, norm_div]
      have hmul_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos h1.2.2.1 h1.2.2.2.1
      have hden : ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ =
          ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmul_pos]
        simp [Nat.cast_mul]
      rw [hden, div_eq_mul_inv, mul_comm,
        ← Real.rpow_neg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    · exact False.elim (h2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩)
    · rw [norm_zero]; positivity
    · rw [norm_zero]
  have hS_rhs : Summable (fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
      else 0) := by
    have hdom : Summable (fun p : ℕ × ℕ ↦
        C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ)))) :=
      (summable_prod_nat_rpow (p := 3) (by norm_num)).mul_left _
    refine hdom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ ?_
    split_ifs with hp
    · have h12 : ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
        have h11 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
        have h12' : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2.1
        nlinarith
      have hmul_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ) := by
        have hmp : 0 < p.1 * p.2 := Nat.mul_pos hp.1 hp.2.1
        exact div_pos (Nat.cast_pos.mpr hmp) hq_pos
      have hW := hW3 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) hmul_pos
      have hdiv : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) =
          (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ)) := by
        have hp_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
        rw [Nat.cast_mul, Real.div_rpow hp_nn hq_pos.le, Real.rpow_neg hq_pos.le,
          Real.rpow_neg hp_nn, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _),
          div_eq_mul_inv, inv_inv]
        ring
      calc ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
          ≤ 1 * (C₃ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ)) :=
            mul_le_mul h12 hW (norm_nonneg _) zero_le_one
        _ = C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ)) := by
            rw [hdiv]; ring
    · positivity
  refine (norm_tsum_le_tsum_norm hS).trans ?_
  refine (hS.tsum_le_tsum hterm_le hS_rhs).trans ?_
  exact norm_offdiag_branch_le hq3 hL hsgn hC₁ hC₃ hW1 hW3 hm₁ hm₂

private lemma exists_twisted_second_moment_parity_asymptotic (even : Bool) :
    ∃ (cEven : ℂ) (C : ℝ), 0 < C ∧ ∀ (q L : ℕ) [Fact q.Prime],
      3 ≤ q → (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) → ∀ a : ℕ → ℂ,
      ‖(∑ χ ∈ nonprincipalParityFinset q even,
          ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
        ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((1 / 2 : ℂ) *
              ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))‖ ≤
        C * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by
  classical
  obtain ⟨C_m, hC_m, hmellin⟩ := exists_tsum_secondMomentWeight_div_eq even
  generalize deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ) = cEven
    at hmellin
  obtain ⟨C₁, hC₁, hW1_raw⟩ := exists_norm_secondMomentWeight_le (B := 1 / 2) (by norm_num)
  obtain ⟨C₃, hC₃, hW3_raw⟩ := exists_norm_secondMomentWeight_le (B := 3) (by norm_num)
  have hW1 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₁ * y ^ (-1 / 2 : ℝ) :=
    fun y hy ↦ by simpa [neg_div] using hW1_raw even y hy
  have hW3 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₃ * y ^ (-3 : ℝ) :=
    fun y hy ↦ hW3_raw even y hy
  let Z3 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)
  have hZ3_nn : 0 ≤ Z3 := tsum_nonneg fun _ ↦ by positivity
  let C_off : ℝ := 164 * (1 + Z3) * C₃ + 12000 * C₁
  let C_T : ℝ := 120 * (1 + Z3) * C₃ + 800 * C₁
  let C_tot : ℝ := C_m + 2 * C_off + 2 * C_T + 6 * C₃ * Z3 ^ 2 + 1
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨cEven, C_tot, hC_tot, fun q L _ hq3 hL a ↦ ?_⟩
  have hprime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hm_ndvd : ∀ m ∈ Finset.Icc 1 L, ¬ q ∣ m := fun m hm hd ↦ by
    have hm_mem := Finset.mem_Icc.mp hm
    have hle : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm_mem.1 hd
    have hm_le : (m : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
      (by exact_mod_cast hm_mem.2 : (m : ℝ) ≤ L).trans hL
    have hq_lt : (q : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q))
        (by norm_num : (1 / 10 : ℝ) < 1)
    linarith
  let P : DirichletCharacter ℂ q → Prop := fun χ ↦ χ ≠ 1 ∧ (even = true ↔ χ.Even)
  let Sχ : Finset (DirichletCharacter ℂ q) := nonprincipalParityFinset q even
  have hχ_mem : ∀ {χ : DirichletCharacter ℂ q}, χ ∈ Sχ ↔ P χ := fun {χ} ↦
    mem_nonprincipalParityFinset
  have hχ_prim : ∀ χ ∈ Sχ, χ.IsPrimitive := fun χ hχ ↦
    isPrimitive_of_ne_one_of_prime hprime (hχ_mem.mp hχ).1
  have hχ_par : ∀ χ ∈ Sχ, (even = true ↔ χ.Even) := fun χ hχ ↦ (hχ_mem.mp hχ).2
  let T : ℕ × ℕ → ℂ := fun p ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)
    else 0
  have hT_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      T p = secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ) := fun p hp1 hp2 ↦ by
    simp [T, hp1, hp2]
  have hT_bd : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      ‖T p‖ ≤ C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ))) :=
    fun p hp1 hp2 ↦ by
      simp only [T, hp1, hp2, and_self, ↓reduceIte, norm_div]
      have hp1_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp1
      have hp2_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2
      have hden_ge1 : 1 ≤ ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
        simp only [div_ofNat_re, one_re]
        exact Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hp1 hp2) (by norm_num)
      have hW := hW3 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) (by positivity)
      have hdiv : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) =
          (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ))) := by
        rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
          Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity),
          Real.mul_rpow hp1_pos.le hp2_pos.le, mul_inv,
          ← Real.rpow_neg hp1_pos.le, ← Real.rpow_neg hp2_pos.le, div_eq_mul_inv, inv_inv]
        ring
      calc ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ /
              ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
          ≤ ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
        _ ≤ C₃ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) := by simpa using hW
        _ = C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ))) := by
            rw [hdiv]; ring
  have hT_summable : Summable (fun p : ℕ × ℕ ↦ ‖T p‖) :=
    summable_T_of_bound hC₃.le hq_pos T hT_bd fun p hp ↦ by simp [T, hp]
  let G : ℕ → ℕ → ℕ × ℕ → ℂ := fun m₁ m₂ p ↦
    a m₁ * star (a m₂) * T p * ∑ χ ∈ Sχ, χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)
  have hLHS_eq :
      (∑ χ ∈ Sχ, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
          ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) =
        2 * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L, ∑' p : ℕ × ℕ, G m₁ m₂ p := by
    have hχ_term : ∀ χ ∈ Sχ,
        ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ) =
          2 * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
            ∑' p : ℕ × ℕ, a m₁ * star (a m₂) * T p * (χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)) := by
      intro χ hχ
      have hafe := norm_LFunction_half_sq_eq_tsum_secondMomentWeight (hχ_prim χ hχ)
        (hχ_mem.mp hχ).1 (hχ_par χ hχ)
      have hsq : ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ) =
          ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
            a m₁ * star (a m₂) * (χ m₁ * χ⁻¹ m₂) := by
        have hconj : ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ) =
            (∑ m ∈ Finset.Icc 1 L, a m * χ m) *
              (starRingEnd ℂ) (∑ m ∈ Finset.Icc 1 L, a m * χ m) := by
          push_cast
          exact (Complex.mul_conj' (∑ m ∈ Finset.Icc 1 L, a m * χ m)).symm
        rw [hconj, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
        have hχinv : (starRingEnd ℂ) (χ m₂) = χ⁻¹ m₂ := by
          simpa [RCLike.star_def] using MulChar.star_apply' χ (m₂ : ZMod q)
        rw [map_mul, hχinv, star_def]
        ring
      rw [hafe, hsq, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun p ↦ ?_
      by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
      · simp only [T, hp, and_self, ↓reduceIte]
        rw [Nat.cast_mul, map_mul, Nat.cast_mul, map_mul]
        ring
      · simp [T, hp]
    rw [Finset.sum_congr rfl hχ_term, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hts_sum :
        (∑ χ ∈ Sχ, ∑' p : ℕ × ℕ, a m₁ * star (a m₂) * T p * (χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2))) =
          ∑' p : ℕ × ℕ, ∑ χ ∈ Sχ, a m₁ * star (a m₂) * T p * (χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)) :=
      (Summable.tsum_finsetSum (s := Sχ) fun χ _ ↦ by
        have hbd : ∀ p : ℕ × ℕ,
            ‖a m₁ * star (a m₂) * T p * (χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2))‖ ≤
              (‖a m₁‖ * ‖a m₂‖) * ‖T p‖ := fun p ↦ by
          rw [norm_mul, norm_mul, norm_mul, norm_star]
          have h1 : ‖χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)‖ ≤ 1 := by
            simpa [Nat.cast_mul] using norm_char_mul_inv_le_one χ (m₁ * p.1) (m₂ * p.2)
          calc ‖a m₁‖ * ‖a m₂‖ * ‖T p‖ * ‖χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)‖
              ≤ (‖a m₁‖ * ‖a m₂‖ * ‖T p‖) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (‖a m₁‖ * ‖a m₂‖) * ‖T p‖ := by ring
        exact (hT_summable.mul_left (‖a m₁‖ * ‖a m₂‖)).of_norm_bounded hbd).symm
    rw [hts_sum]
    refine tsum_congr fun p ↦ ?_
    dsimp [G]
    rw [← Finset.mul_sum]
  let E : ℕ → ℕ → ℂ := fun m₁ m₂ ↦
    (2 : ℂ) * ∑' p : ℕ × ℕ, G m₁ m₂ p -
      ((q.totient : ℝ) : ℂ) *
        (a m₁ * star (a m₂) *
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
          ((1 / 2 : ℂ) *
            ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven)))
  have hE_bound : ∀ m₁ ∈ Finset.Icc 1 L, ∀ m₂ ∈ Finset.Icc 1 L,
      ‖E m₁ m₂‖ ≤ (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (‖a m₁‖ * ‖a m₂‖) := by
    intro m₁ hm₁ m₂ hm₂
    have hm₁_mem := Finset.mem_Icc.mp hm₁
    have hm₂_mem := Finset.mem_Icc.mp hm₂
    have hm₁_ndvd : ¬ q ∣ m₁ := hm_ndvd m₁ hm₁
    have hm₂_ndvd : ¬ q ∣ m₂ := hm_ndvd m₂ hm₂
    let C_orth : ℕ × ℕ → ℂ := fun p ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ((q.totient : ℝ) / 2 : ℂ) *
          ((if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) +
            (if even then (1 : ℂ) else -1) *
              (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0)) -
          (if even then (1 : ℂ) else 0)
      else 0
    let G_cop : ℕ × ℕ → ℂ := fun p ↦
      if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 then T p * C_orth p else 0
    let G_div : ℕ × ℕ → ℂ := fun p ↦
      if q ∣ p.1 ∨ q ∣ p.2 then
        T p * ∑ χ ∈ Sχ, χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)
      else 0
    have hG_eq : ∀ p : ℕ × ℕ,
        G m₁ m₂ p = a m₁ * star (a m₂) * (G_cop p + G_div p) := fun p ↦ by
      dsimp [G, G_cop, G_div, C_orth]
      by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
      · by_cases hq_div : q ∣ p.1 ∨ q ∣ p.2
        · have hnot : ¬ (¬ q ∣ p.1 ∧ ¬ q ∣ p.2) := by tauto
          simp only [hq_div, ↓reduceIte, hnot, zero_add]
          ring
        · have hcop : ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 := by tauto
          have h1 : ¬ q ∣ m₁ * p.1 := fun h ↦ (hprime.dvd_mul.mp h).elim hm₁_ndvd hcop.1
          have h2 : ¬ q ∣ m₂ * p.2 := fun h ↦ (hprime.dvd_mul.mp h).elim hm₂_ndvd hcop.2
          have hor := sum_filter_even_mul_inv (q := q) hq3 even (P := P) (fun _ ↦ Iff.rfl) h1 h2
          have hsum_eq : (∑ χ ∈ Sχ, χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)) =
              ∑ χ ∈ Finset.univ.filter P, χ ↑(m₁ * p.1) * χ⁻¹ ↑(m₂ * p.2) := by
            have hS : Sχ = Finset.univ.filter P := by
              ext χ; simp [Sχ, P, mem_nonprincipalParityFinset]
            rw [hS]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            simp only [Nat.cast_mul]
          rw [hsum_eq, hor, ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hcop)),
            ite_eq_left_iff.mpr (fun nh ↦ False.elim (nh hp)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hq_div h)), add_zero]
          push_cast
          ring
      · have hT0 : T p = 0 := by simp [T, hp]
        simp [hT0]
    have hC_orth_bd : ∀ p : ℕ × ℕ, ‖C_orth p‖ ≤ (q.totient : ℝ) + 1 := fun p ↦ by
      dsimp [C_orth]
      by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
      · simp only [hp, and_self, ↓reduceIte]
        have h1c : ‖((q.totient : ℝ) / 2 : ℂ) *
            ((if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) +
              (if even then (1 : ℂ) else -1) *
                (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0))‖ ≤
            (q.totient : ℝ) := by
          rw [norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_two, Real.norm_natCast]
          have h2c : ‖(if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0) +
              (if even then (1 : ℂ) else -1) *
                (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0)‖ ≤ 2 := by
            refine (norm_add_le _ _).trans ?_
            have ha : ‖if ((m₁ * p.1 : ℕ) : ZMod q) = (m₂ * p.2 : ℕ) then (1 : ℂ) else 0‖ ≤ 1 := by
              split_ifs <;> norm_num
            have hb : ‖(if even then (1 : ℂ) else -1) *
                (if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0)‖ ≤ 1 := by
              rw [norm_mul]
              have he : ‖if even then (1 : ℂ) else -1‖ = 1 := by cases even <;> norm_num
              have hc :
                  ‖if ((m₁ * p.1 : ℕ) : ZMod q) = -(m₂ * p.2 : ℕ) then (1 : ℂ) else 0‖ ≤ 1 := by
                split_ifs <;> norm_num
              rw [he, one_mul]
              exact hc
            linarith
          calc (q.totient : ℝ) / 2 * ‖_‖
              ≤ (q.totient : ℝ) / 2 * 2 := by gcongr
            _ = (q.totient : ℝ) := by ring
        have hev : ‖if even then (1 : ℂ) else 0‖ ≤ 1 := by cases even <;> norm_num
        exact (norm_sub_le _ _).trans (add_le_add h1c hev)
      · simp only [hp, ↓reduceIte, norm_zero]; positivity
    have hS_cop : Summable G_cop := by
      have hbd : ∀ p : ℕ × ℕ, ‖G_cop p‖ ≤ ((q.totient : ℝ) + 1) * ‖T p‖ := fun p ↦ by
        dsimp [G_cop]
        split_ifs
        · rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC_orth_bd p) (norm_nonneg _)
        · rw [norm_zero]; positivity
      exact (hT_summable.mul_left ((q.totient : ℝ) + 1)).of_norm_bounded hbd
    have hS_div : Summable G_div := by
      have hbd : ∀ p : ℕ × ℕ, ‖G_div p‖ ≤ (Sχ.card : ℝ) * ‖T p‖ := fun p ↦ by
        dsimp [G_div]
        split_ifs
        · rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans ?_
          calc ∑ χ ∈ Sχ, ‖χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)‖
              ≤ ∑ _χ ∈ Sχ, (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
                simpa [Nat.cast_mul] using norm_char_mul_inv_le_one χ (m₁ * p.1) (m₂ * p.2)
            _ = (Sχ.card : ℝ) := by simp
        · rw [norm_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      exact (hT_summable.mul_left (Sχ.card : ℝ)).of_norm_bounded hbd
    have hG_tsum : ∑' p : ℕ × ℕ, G m₁ m₂ p =
        a m₁ * star (a m₂) * (∑' p : ℕ × ℕ, G_cop p + ∑' p : ℕ × ℕ, G_div p) := by
      simp_rw [hG_eq]
      rw [tsum_mul_left, hS_cop.tsum_add hS_div]
    have hsum_qdiv_T :
        (∑' p : ℕ × ℕ, if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) ≤
          2 * C₃ * Z3 ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ) := by
      have h := tsum_qdiv_T_le (even := even) (q := q) (by omega) hC₃ hW3
      have hrew : (fun p : ℕ × ℕ ↦
          if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) =
          fun p : ℕ × ℕ ↦
            if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
              ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
                ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
            else 0 := by
        ext p; by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2 <;> simp [T, hp]
      rw [hrew]
      exact h
    have hdiv_norm : ‖∑' p : ℕ × ℕ, G_div p‖ ≤ (2 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (17 / 20 : ℝ) := by
      have hterm_div : ∀ p : ℕ × ℕ, ‖G_div p‖ ≤
          (q : ℝ) * (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) := fun p ↦ by
        dsimp [G_div]
        by_cases hq_d : q ∣ p.1 ∨ q ∣ p.2
        · by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
          · simp only [hq_d, hp, and_self, ↓reduceIte, norm_mul]
            have hsumχ : ‖∑ χ ∈ Sχ, χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)‖ ≤ (q : ℝ) := by
              have hc : Sχ.card ≤ q := by
                calc Sχ.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
                  _ = Nat.card (DirichletCharacter ℂ q) := (Nat.card_eq_fintype_card).symm
                  _ = q.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
                  _ ≤ q := Nat.totient_le q
              refine (norm_sum_le _ _).trans ?_
              calc ∑ χ ∈ Sχ, ‖χ (m₁ * p.1) * χ⁻¹ (m₂ * p.2)‖
                  ≤ ∑ _χ ∈ Sχ, (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
                    simpa [Nat.cast_mul] using norm_char_mul_inv_le_one χ (m₁ * p.1) (m₂ * p.2)
                _ = (Sχ.card : ℝ) := by simp
                _ ≤ (q : ℝ) := by exact_mod_cast hc
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hsumχ (norm_nonneg _)
          · have hT0 : T p = 0 := by simp [T, hp]
            simp [hq_d, hp, hT0]
        · simp [hq_d]
      have hS_rhs : Summable (fun p : ℕ × ℕ ↦
          (q : ℝ) * (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0)) :=
        (hT_summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> simp [norm_nonneg]).mul_left _
      have hqexp : (q : ℝ) * (q : ℝ) ^ (-1 / 2 : ℝ) ≤ (q : ℝ) ^ (17 / 20 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      refine (norm_tsum_le_tsum_norm hS_div.norm).trans ?_
      calc ∑' p : ℕ × ℕ, ‖G_div p‖
          ≤ ∑' p : ℕ × ℕ,
              (q : ℝ) * (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) :=
            hS_div.norm.tsum_le_tsum hterm_div hS_rhs
        _ = (q : ℝ) * ∑' p : ℕ × ℕ,
              (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) := tsum_mul_left
        _ ≤ (q : ℝ) * (2 * C₃ * Z3 ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = (2 * C₃ * Z3 ^ 2) * ((q : ℝ) * (q : ℝ) ^ (-1 / 2 : ℝ)) := by ring
        _ ≤ (2 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (17 / 20 : ℝ) := by gcongr
    let T_diag_full : ℕ × ℕ → ℂ := fun p ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0
    let T_diag_div : ℕ × ℕ → ℂ := fun p ↦
      if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then T p else 0
    let T_off_p : ℕ × ℕ → ℂ := fun p ↦
      if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≡ (1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0
    let T_off_m : ℕ × ℕ → ℂ := fun p ↦
      if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≡ (-1 : ℤ) * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then T p else 0
    let T_ev : ℕ × ℕ → ℂ := fun p ↦
      if ¬ q ∣ p.1 ∧ ¬ q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then T p else 0
    have hS_diag_full : Summable T_diag_full := summable_T_filter hT_summable _
    have hS_diag_div : Summable T_diag_div := summable_T_filter hT_summable _
    have hS_off_p : Summable T_off_p := summable_T_filter hT_summable _
    have hS_off_m : Summable T_off_m := summable_T_filter hT_summable _
    have hS_ev : Summable T_ev := summable_T_filter hT_summable _
    have hG_cop_eq : ∀ p : ℕ × ℕ,
        G_cop p = ((q.totient : ℝ) / 2 : ℂ) * (T_diag_full p - T_diag_div p + T_off_p p +
          (if even then (1 : ℂ) else -1) * T_off_m p) -
          (if even then (1 : ℂ) else 0) * T_ev p := fun p ↦
      G_cop_pointwise_eq hq3 hprime even hm₁_ndvd T (fun p hp ↦ by simp [T, hp]) p
    have hcop_tsum :
        ∑' p : ℕ × ℕ, G_cop p =
          ((q.totient : ℝ) / 2 : ℂ) *
            (∑' p : ℕ × ℕ, T_diag_full p - ∑' p : ℕ × ℕ, T_diag_div p +
              ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
            (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p := by
      simp_rw [hG_cop_eq]
      have hS_rhs1 : Summable (fun p : ℕ × ℕ ↦ ((q.totient : ℝ) / 2 : ℂ) *
          (T_diag_full p - T_diag_div p + T_off_p p +
            (if even then (1 : ℂ) else -1) * T_off_m p)) :=
        (((hS_diag_full.sub hS_diag_div).add hS_off_p).add (hS_off_m.mul_left _)).mul_left _
      have hS_rhs2 : Summable (fun p : ℕ × ℕ ↦ (if even then (1 : ℂ) else 0) * T_ev p) :=
        hS_ev.mul_left _
      rw [hS_rhs1.tsum_sub hS_rhs2, tsum_mul_left, tsum_mul_left,
        ((hS_diag_full.sub hS_diag_div).add hS_off_p).tsum_add (hS_off_m.mul_left _),
        (hS_diag_full.sub hS_diag_div).tsum_add hS_off_p,
        hS_diag_full.tsum_sub hS_diag_div, tsum_mul_left]
    let A : ℝ := (m₁ : ℝ) * (m₂ : ℝ) / ((q : ℝ) * (Nat.gcd m₁ m₂ : ℝ) ^ 2)
    have hm1_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁_mem.1
    have hm2_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂_mem.1
    have hg_pos : (0 : ℝ) < (Nat.gcd m₁ m₂ : ℝ) :=
      Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left m₂ hm₁_mem.1)
    have hA_pos : 0 < A := by positivity
    have hA_le : A ≤ 1 := by
      have hm1_le : (m₁ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
        (by exact_mod_cast hm₁_mem.2 : (m₁ : ℝ) ≤ L).trans hL
      have hm2_le : (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
        (by exact_mod_cast hm₂_mem.2 : (m₂ : ℝ) ≤ L).trans hL
      have hg1 : (1 : ℝ) ≤ (Nat.gcd m₁ m₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_left m₂ hm₁_mem.1)
      have hq_15 : (q : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 5 : ℝ) ≤ 1)
      have hm12_le : (m₁ : ℝ) * (m₂ : ℝ) ≤ (q : ℝ) := by
        calc (m₁ : ℝ) * (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) := by gcongr
          _ = (q : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hq_pos]; norm_num
          _ ≤ (q : ℝ) := hq_15
      have hsq_g : (1 : ℝ) ≤ (Nat.gcd m₁ m₂ : ℝ) ^ 2 := one_le_pow₀ hg1
      have hden : (q : ℝ) ≤ (q : ℝ) * (Nat.gcd m₁ m₂ : ℝ) ^ 2 :=
        le_mul_of_one_le_right hq_pos.le hsq_g
      exact (div_le_one (by positivity)).mpr (hm12_le.trans hden)
    have hdiag_main :
        ‖∑' p : ℕ × ℕ, T_diag_full p -
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((1 / 2 : ℂ) *
              ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))‖ ≤
          C_m * (q : ℝ) ^ (-3 / 20 : ℝ) := by
      have hdiag_id : ∑' p : ℕ × ℕ, T_diag_full p =
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ∑' d : ℕ, if 1 ≤ d then secondMomentWeight even (A * (d : ℝ) ^ 2) / (d : ℂ) else 0 := by
        have hrew : (fun p : ℕ × ℕ ↦
            if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then
              secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
                ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)
            else 0) = T_diag_full := by
          ext p; dsimp [T_diag_full, T]
          by_cases hp12 : 1 ≤ p.1 ∧ 1 ≤ p.2
          · by_cases heq : m₁ * p.1 = m₂ * p.2
            · simp [hp12, heq]
            · simp [hp12, heq]
          · have hnot : ¬ (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2) :=
              fun h ↦ hp12 ⟨h.1, h.2.1⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        rw [← hrew]
        exact diag_tsum_eq hm₁_mem.1 hm₂_mem.1
      have hlog_inv : -Real.log A =
          Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) / ((m₁ : ℝ) * (m₂ : ℝ))) := by
        dsimp [A]
        rw [← Real.log_inv, inv_div]
      have hhm := hmellin hA_pos hA_le
      have hcoef : ‖((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine (div_le_one (Real.sqrt_pos.mpr (mul_pos hm1_pos hm2_pos))).mpr ?_
        have hg_le1 : (Nat.gcd m₁ m₂ : ℝ) ≤ (m₁ : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hm₁_mem.1 (Nat.gcd_dvd_left m₁ m₂)
        have hg_le2 : (Nat.gcd m₁ m₂ : ℝ) ≤ (m₂ : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hm₂_mem.1 (Nat.gcd_dvd_right m₁ m₂)
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      have hA_q : A ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (-3 / 20 : ℝ) := by
        have hm1_le : (m₁ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
          (by exact_mod_cast hm₁_mem.2 : (m₁ : ℝ) ≤ L).trans hL
        have hm2_le : (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
          (by exact_mod_cast hm₂_mem.2 : (m₂ : ℝ) ≤ L).trans hL
        have hg1 : (1 : ℝ) ≤ (Nat.gcd m₁ m₂ : ℝ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_left m₂ hm₁_mem.1
        have hA_le_q : A ≤ (q : ℝ) ^ (-4 / 5 : ℝ) := by
          dsimp [A]
          have hnum : (m₁ : ℝ) * (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 5 : ℝ) := by
            calc (m₁ : ℝ) * (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) := by gcongr
              _ = (q : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hq_pos]; norm_num
          have hsq_g : (1 : ℝ) ≤ (Nat.gcd m₁ m₂ : ℝ) ^ 2 := by nlinarith
          have hden : (q : ℝ) ≤ (q : ℝ) * (Nat.gcd m₁ m₂ : ℝ) ^ 2 :=
            le_mul_of_one_le_right hq_pos.le hsq_g
          calc (m₁ : ℝ) * (m₂ : ℝ) / ((q : ℝ) * (Nat.gcd m₁ m₂ : ℝ) ^ 2)
              ≤ (q : ℝ) ^ (1 / 5 : ℝ) / (q : ℝ) := div_le_div₀ (by positivity) hnum hq_pos hden
            _ = (q : ℝ) ^ (-4 / 5 : ℝ) := by
                rw [← Real.rpow_sub_one hq_pos.ne']; congr 1; norm_num
        calc A ^ (1 / 4 : ℝ) ≤ ((q : ℝ) ^ (-4 / 5 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hA_pos.le hA_le_q (by norm_num)
          _ = (q : ℝ) ^ (-1 / 5 : ℝ) := by rw [← Real.rpow_mul hq_pos.le]; norm_num
          _ ≤ (q : ℝ) ^ (-3 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      rw [hdiag_id, ← hlog_inv, ← mul_sub, norm_mul, Complex.ofReal_neg]
      calc ‖((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ)‖ *
              ‖(∑' d : ℕ, if 1 ≤ d then
                    secondMomentWeight even (A * (d : ℝ) ^ 2) / (d : ℂ) else 0) -
                1 / 2 * (-(Real.log A : ℂ) + cEven)‖
          ≤ 1 * (C_m * A ^ (1 / 4 : ℝ)) := mul_le_mul hcoef hhm (norm_nonneg _) (by positivity)
        _ ≤ C_m * (q : ℝ) ^ (-3 / 20 : ℝ) := by linarith [mul_le_mul_of_nonneg_left hA_q hC_m.le]
    have hdiag_div_norm :
        ‖∑' p : ℕ × ℕ, T_diag_div p‖ ≤ (2 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (-3 / 20 : ℝ) := by
      have hterm_d : ∀ p : ℕ × ℕ, ‖T_diag_div p‖ ≤
          if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0 := fun p ↦ by
        dsimp [T_diag_div]
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 ⟨h1.1, h1.2.1, h1.2.2.1⟩)
        · rw [norm_zero]; positivity
        · rw [norm_zero]
      have hS_rhs : Summable (fun p : ℕ × ℕ ↦
          if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0) :=
        hT_summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> simp [norm_nonneg]
      have hqexp : (q : ℝ) ^ (-1 / 2 : ℝ) ≤ (q : ℝ) ^ (-3 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      refine (norm_tsum_le_tsum_norm hS_diag_div.norm).trans ?_
      calc ∑' p : ℕ × ℕ, ‖T_diag_div p‖
          ≤ ∑' p : ℕ × ℕ, if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ‖T p‖ else 0 :=
            hS_diag_div.norm.tsum_le_tsum hterm_d hS_rhs
        _ ≤ 2 * C₃ * Z3 ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ) := hsum_qdiv_T
        _ ≤ 2 * C₃ * Z3 ^ 2 * (q : ℝ) ^ (-3 / 20 : ℝ) := by gcongr
    have hoff_p_norm : ‖∑' p : ℕ × ℕ, T_off_p p‖ ≤ C_off * (q : ℝ) ^ (-3 / 20 : ℝ) :=
      tsum_offdiag_T_branch_le hq3 hL (Or.inl rfl) hC₁ hC₃ hW1 hW3 hm₁ hm₂ T hT_eq hT_summable
    have hoff_m_norm : ‖∑' p : ℕ × ℕ, T_off_m p‖ ≤ C_off * (q : ℝ) ^ (-3 / 20 : ℝ) :=
      tsum_offdiag_T_branch_le hq3 hL (Or.inr rfl) hC₁ hC₃ hW1 hW3 hm₁ hm₂ T hT_eq hT_summable
    have hTev_norm : ‖∑' p : ℕ × ℕ, T_ev p‖ ≤ C_T * (q : ℝ) ^ (17 / 20 : ℝ) := by
      have hterm_le : ∀ p : ℕ × ℕ, ‖T_ev p‖ ≤
          if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
              ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
          else 0 := fun p ↦ by
        dsimp [T_ev]
        split_ifs with h1 h2
        · simp [T, h1.2.2]
        · exact False.elim (h2 h1.2.2)
        · rw [norm_zero]; positivity
        · rw [norm_zero]
      have hS_rhs : Summable (fun p : ℕ × ℕ ↦
          if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
              ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
          else 0) :=
        hT_summable.congr fun p ↦ by dsimp [T]; split_ifs <;> simp
      refine (norm_tsum_le_tsum_norm hS_ev.norm).trans ?_
      refine (hS_ev.norm.tsum_le_tsum hterm_le hS_rhs).trans ?_
      exact tsum_norm_secondMomentWeight_div_sqrt_le hq3 hC₁ hC₃ hW1 hW3
    have hE_eq :
        E m₁ m₂ = a m₁ * star (a m₂) *
          (((q.totient : ℝ) : ℂ) *
            ((∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
            2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p +
            2 * ∑' p : ℕ × ℕ, G_div p) := by
      dsimp [E]
      rw [hG_tsum, hcop_tsum, Complex.star_def]
      push_cast
      ring
    have hqtot_le : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hqpow_tot : (q : ℝ) * (q : ℝ) ^ (-3 / 20 : ℝ) = (q : ℝ) ^ (17 / 20 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]
      congr 1; norm_num
    have hinner_norm :
        ‖((q.totient : ℝ) : ℂ) *
            ((∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
            2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p +
            2 * ∑' p : ℕ × ℕ, G_div p‖ ≤
          C_tot * (q : ℝ) ^ (17 / 20 : ℝ) := by
      have h1 : ‖(∑' p : ℕ × ℕ, T_diag_full p -
              ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                ((1 / 2 : ℂ) *
                  ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                    ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
            ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
            (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p‖ ≤
          (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (-3 / 20 : ℝ) := by
        have hsgn_norm : ‖(if even then (1 : ℂ) else -1)‖ = 1 := by cases even <;> norm_num
        have hstep1 :
            ‖(∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p‖ ≤
              C_m * (q : ℝ) ^ (-3 / 20 : ℝ) + (2 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (-3 / 20 : ℝ) :=
          (norm_sub_le _ _).trans (add_le_add hdiag_main hdiag_div_norm)
        have hstep2 :
            ‖(∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p‖ ≤
              (C_m + 2 * C₃ * Z3 ^ 2 + C_off) * (q : ℝ) ^ (-3 / 20 : ℝ) := by
          refine (norm_add_le _ _).trans ?_
          linarith [hstep1, hoff_p_norm]
        have hstep3 :
            ‖(if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p‖ ≤
              C_off * (q : ℝ) ^ (-3 / 20 : ℝ) := by
          rw [norm_mul, hsgn_norm, one_mul]
          exact hoff_m_norm
        refine (norm_add_le _ _).trans ?_
        linarith [hstep2, hstep3]
      have h2 : ‖((q.totient : ℝ) : ℂ) *
            ((∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p)‖ ≤
          (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (17 / 20 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        calc (q.totient : ℝ) * ‖(∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p‖
            ≤ (q : ℝ) * ((C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (-3 / 20 : ℝ)) :=
              mul_le_mul hqtot_le h1 (norm_nonneg _) (by positivity)
          _ = (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * ((q : ℝ) * (q : ℝ) ^ (-3 / 20 : ℝ)) := by ring
          _ = (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (17 / 20 : ℝ) := by rw [hqpow_tot]
      have h3 : ‖2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p‖ ≤
          (2 * C_T) * (q : ℝ) ^ (17 / 20 : ℝ) := by
        have hev : ‖if even then (1 : ℂ) else 0‖ ≤ 1 := by cases even <;> norm_num
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖if even then (1 : ℂ) else 0‖ * ‖∑' p : ℕ × ℕ, T_ev p‖
            ≤ 2 * 1 * (C_T * (q : ℝ) ^ (17 / 20 : ℝ)) := by gcongr
          _ = (2 * C_T) * (q : ℝ) ^ (17 / 20 : ℝ) := by ring
      have h4 : ‖2 * ∑' p : ℕ × ℕ, G_div p‖ ≤ (4 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (17 / 20 : ℝ) := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith
      calc ‖((q.totient : ℝ) : ℂ) *
              ((∑' p : ℕ × ℕ, T_diag_full p -
                  ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                    ((1 / 2 : ℂ) *
                      ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                        ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
                ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
                (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
              2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p +
              2 * ∑' p : ℕ × ℕ, G_div p‖
          ≤ ‖((q.totient : ℝ) : ℂ) *
              ((∑' p : ℕ × ℕ, T_diag_full p -
                  ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                    ((1 / 2 : ℂ) *
                      ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                        ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
                ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
                (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
              2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p‖ +
              ‖2 * ∑' p : ℕ × ℕ, G_div p‖ := norm_add_le _ _
        _ ≤ ‖((q.totient : ℝ) : ℂ) *
              ((∑' p : ℕ × ℕ, T_diag_full p -
                  ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                    ((1 / 2 : ℂ) *
                      ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                        ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
                ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
                (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p)‖ +
              ‖2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p‖ +
              ‖2 * ∑' p : ℕ × ℕ, G_div p‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (17 / 20 : ℝ) +
              (2 * C_T) * (q : ℝ) ^ (17 / 20 : ℝ) +
              (4 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (17 / 20 : ℝ) := add_le_add (add_le_add h2 h3) h4
        _ ≤ C_tot * (q : ℝ) ^ (17 / 20 : ℝ) := by
            have hcoef_le :
                C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off + 2 * C_T + 4 * C₃ * Z3 ^ 2 ≤ C_tot := by
              dsimp [C_tot]; linarith
            calc (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off) * (q : ℝ) ^ (17 / 20 : ℝ) +
                  (2 * C_T) * (q : ℝ) ^ (17 / 20 : ℝ) +
                  (4 * C₃ * Z3 ^ 2) * (q : ℝ) ^ (17 / 20 : ℝ)
                = (C_m + 2 * C₃ * Z3 ^ 2 + 2 * C_off + 2 * C_T + 4 * C₃ * Z3 ^ 2) *
                    (q : ℝ) ^ (17 / 20 : ℝ) := by ring
              _ ≤ C_tot * (q : ℝ) ^ (17 / 20 : ℝ) :=
                  mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    rw [hE_eq, norm_mul, norm_mul, norm_star]
    calc (‖a m₁‖ * ‖a m₂‖) * ‖((q.totient : ℝ) : ℂ) *
            ((∑' p : ℕ × ℕ, T_diag_full p -
                ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
                  ((1 / 2 : ℂ) *
                    ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                      ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) -
              ∑' p : ℕ × ℕ, T_diag_div p + ∑' p : ℕ × ℕ, T_off_p p +
              (if even then (1 : ℂ) else -1) * ∑' p : ℕ × ℕ, T_off_m p) -
            2 * (if even then (1 : ℂ) else 0) * ∑' p : ℕ × ℕ, T_ev p +
            2 * ∑' p : ℕ × ℕ, G_div p‖
        ≤ (‖a m₁‖ * ‖a m₂‖) * (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner_norm (by positivity)
      _ = (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (‖a m₁‖ * ‖a m₂‖) := by ring
  have hdiff_eq :
      (∑ χ ∈ Sχ, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
          ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
        ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((1 / 2 : ℂ) *
              ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven)) =
        ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L, E m₁ m₂ := by
    rw [hLHS_eq, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ m₁ ∈ Finset.Icc 1 L,
        (∑ m₂ ∈ Finset.Icc 1 L, 2 * ∑' p : ℕ × ℕ, G m₁ m₂ p) -
          ∑ m₂ ∈ Finset.Icc 1 L,
            ((q.totient : ℝ) : ℂ) * (a m₁ * star (a m₂) *
              ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
              ((1 / 2 : ℂ) *
                ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                  ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cEven))) =
          ∑ m₂ ∈ Finset.Icc 1 L, E m₁ m₂ := fun m₁ _ ↦ by
      rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    simpa [Finset.mul_sum] using h1 m₁ hm₁
  have hcs : (∑ m ∈ Finset.Icc 1 L, ‖a m‖) ^ 2 ≤ (L : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by
    let S_m := Finset.Icc 1 L
    have h1 : (∑ m ∈ S_m, 1 * ‖a m‖) ^ 2 ≤ (∑ _m ∈ S_m, (1 : ℝ) ^ 2) * ∑ m ∈ S_m, ‖a m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S_m (fun _ ↦ 1) (fun m ↦ ‖a m‖)
    have hcard : S_m.card ≤ L := by simp [S_m, Nat.card_Icc]
    have hcard_r : (S_m.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
    have h1' : (∑ m ∈ S_m, ‖a m‖) ^ 2 ≤ (S_m.card : ℝ) * ∑ m ∈ S_m, ‖a m‖ ^ 2 := by
      simpa using h1
    exact h1'.trans (mul_le_mul_of_nonneg_right hcard_r (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hq_exp : (q : ℝ) ^ (17 / 20 : ℝ) * (L : ℝ) ≤ (q : ℝ) ^ (19 / 20 : ℝ) := by
    calc (q : ℝ) ^ (17 / 20 : ℝ) * (L : ℝ)
        ≤ (q : ℝ) ^ (17 / 20 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) := by gcongr
      _ = (q : ℝ) ^ (19 / 20 : ℝ) := by rw [← Real.rpow_add hq_pos]; congr 1; norm_num
  have hsum_prod_eq :
      (∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (‖a m₁‖ * ‖a m₂‖)) =
        (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (∑ m ∈ Finset.Icc 1 L, ‖a m‖) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [hdiff_eq]
  calc ‖∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L, E m₁ m₂‖
      ≤ ∑ m₁ ∈ Finset.Icc 1 L, ‖∑ m₂ ∈ Finset.Icc 1 L, E m₁ m₂‖ := norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L, ‖E m₁ m₂‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (‖a m₁‖ * ‖a m₂‖) :=
        Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦ hE_bound m₁ hm₁ m₂ hm₂
    _ = (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * (∑ m ∈ Finset.Icc 1 L, ‖a m‖) ^ 2 := hsum_prod_eq
    _ ≤ (C_tot * (q : ℝ) ^ (17 / 20 : ℝ)) * ((L : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = C_tot * ((q : ℝ) ^ (17 / 20 : ℝ) * (L : ℝ)) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by ring
    _ ≤ C_tot * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_exp hC_tot.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unconditional twisted second moment asymptotic under standard Lean axioms for
`χ.LFunction (1 / 2)` over primitive Dirichlet characters modulo a prime `q`, twisted by short
Dirichlet polynomials `∑_{m=1}^L a_m χ(m)` of length `L ≤ q ^ (1 / 10)`. -/
theorem exists_twisted_second_moment_asymptotic :
    ∃ (cMain : ℂ) (C : ℝ), 0 < C ∧ ∀ (q L : ℕ) [Fact q.Prime],
      3 ≤ q → (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) → ∀ a : ℕ → ℂ,
      ‖(∑ χ ∈ primitiveFinset ℂ q,
          ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
        ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + cMain)‖ ≤
        C * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by
  classical
  obtain ⟨cT, CT, hCT, hT⟩ := exists_twisted_second_moment_parity_asymptotic true
  obtain ⟨cF, CF, hCF, hF⟩ := exists_twisted_second_moment_parity_asymptotic false
  refine ⟨(cT + cF) / 2, CT + CF, add_pos hCT hCF, fun q L _ hq3 hL a ↦ ?_⟩
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  let S_all : Finset (DirichletCharacter ℂ q) := primitiveFinset ℂ q
  let S_T : Finset (DirichletCharacter ℂ q) := nonprincipalParityFinset q true
  let S_F : Finset (DirichletCharacter ℂ q) := nonprincipalParityFinset q false
  have hpart :
      (∑ χ ∈ S_all, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) =
        (∑ χ ∈ S_T, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) +
          (∑ χ ∈ S_F, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) := by
    have hdisj : Disjoint S_T S_F := by
      rw [Finset.disjoint_left]
      intro χ h1 h2
      rw [mem_nonprincipalParityFinset] at h1 h2
      simp only [true_iff, Bool.false_eq_true, false_iff] at h1 h2
      exact h2.2 h1.2
    have hunion : S_T ∪ S_F = S_all := by
      ext χ
      simp only [S_T, S_F, S_all, Finset.mem_union, mem_nonprincipalParityFinset,
        mem_primitiveFinset_iff, true_iff, Bool.false_eq_true, false_iff]
      constructor
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact isPrimitive_of_ne_one_of_prime hq hne
      · intro hprim
        have hne : χ ≠ 1 := by
          intro h1
          have hc1 : χ.conductor = 1 := eq_one_iff_conductor_eq_one.mp h1
          have hcq : χ.conductor = q := hprim
          omega
        by_cases he : χ.Even
        · exact Or.inl ⟨hne, he⟩
        · exact Or.inr ⟨hne, he⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hmain_split :
      ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + (cT + cF) / 2) =
        ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
            a m₁ * star (a m₂) *
              ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
              ((1 / 2 : ℂ) *
                ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                  ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cT)) +
          ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
            a m₁ * star (a m₂) *
              ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
              ((1 / 2 : ℂ) *
                ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
                  ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cF)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
  change ‖(∑ χ ∈ S_all, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
        ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) - _‖ ≤ _
  rw [hpart, hmain_split, add_sub_add_comm]
  have htri := norm_add_le
    ((∑ χ ∈ S_T, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
          ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
      ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
        a m₁ * star (a m₂) *
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
          ((1 / 2 : ℂ) *
            ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cT)))
    ((∑ χ ∈ S_F, ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
          ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
      ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
        a m₁ * star (a m₂) *
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
          ((1 / 2 : ℂ) *
            ((((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) : ℂ)) + cF)))
  calc _ ≤ _ := htri
    _ ≤ CT * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 +
          CF * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 :=
        add_le_add (hT q L hq3 hL a) (hF q L hq3 hL a)
    _ = (CT + CF) * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by ring

/-- Nonemptiness of `primitiveFinset ℂ 3` at the smallest odd prime modulus `q = 3`. -/
theorem primitiveFinset_three_nonempty : (primitiveFinset ℂ 3).Nonempty := by
  have h3 : Nat.Prime 3 := by decide
  have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3]
    decide
  obtain ⟨χ₁, χ₂, hne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (DirichletCharacter ℂ 3))
  by_cases h1 : χ₁ = 1
  · exact ⟨χ₂, mem_primitiveFinset_iff.mpr (isPrimitive_of_ne_one_of_prime h3 (h1 ▸ hne.symm))⟩
  · exact ⟨χ₁, mem_primitiveFinset_iff.mpr (isPrimitive_of_ne_one_of_prime h3 h1)⟩

/-- Concrete prime-modulus specialization of `exists_twisted_second_moment_asymptotic` at
`q = 3` and Dirichlet-polynomial length `L = 1`. -/
theorem exists_twisted_second_moment_witness_three :
    ∃ (cMain : ℂ) (C : ℝ), 0 < C ∧ ∀ a : ℕ → ℂ,
      ‖(∑ χ ∈ primitiveFinset ℂ 3,
          ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 1, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
        (((3 : ℕ).totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 1, ∑ m₂ ∈ Finset.Icc 1 1,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((Real.log ((3 : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + cMain)‖ ≤
        C * (3 : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 1, ‖a m‖ ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨cMain, C, hC, hasymp⟩ := exists_twisted_second_moment_asymptotic
  refine ⟨cMain, C, hC, fun a ↦ ?_⟩
  have hL : ((1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (1 / 10 : ℝ) := by
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  simpa using hasymp 3 1 le_rfl hL a

end DirichletCharacter
