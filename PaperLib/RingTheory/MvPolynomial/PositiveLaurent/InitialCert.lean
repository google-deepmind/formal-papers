module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.SatCert
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.AffineMotzkin

import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite Rational Gröbner-Fan Certificate for the `e₀`-Direction Obstruction

This module proves that for a finitely generated `(k + 1)`-variable Laurent submodule
`M = laurentSpanOfList (G_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i))` of
`(ℝ[x₀^{±1}, …, x_k^{±1}])^n`, the universal `e₀`-obstruction

`∀ s : Fin n → ℝ, ¬ ∃ h ∈ evalX0OneSubmodule (shiftedInitialSubmodule (dirE0 k) s M),`
`  IsPosLaurentTuple h`

is equivalent to the existence of an explicit finite rational certificate `IsE0BadCert`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder Matrix

attribute [local instance] MvPolynomial.weightedGradedAlgebra

namespace PaperLib

/-! ### 5. The Complete `e₀`-Badness Certificate: Soundness and Completeness -/

section E0BadCert

/-- Keep only the terms of `b` whose weight difference from `d_b` vanishes according to `code` on
`H` (or which equal `d_b`). -/
noncomputable def facePoly (k n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (d_b : Fin (k + 1 + n) →₀ ℕ) (b : MvPolynomial (Fin (k + 1 + n)) ℚ) :
    MvPolynomial (Fin (k + 1 + n)) ℚ :=
  b.support.sum fun β ↦
    @ite _ (β = d_b ∨ ∃ j : Fin H.length,
        H.get j = diffHyperplane k n d_b β ∧ signCode code j.val = 1)
      (Classical.propDecidable _) (MvPolynomial.monomial β (b.coeff β)) 0

theorem coeff_facePoly (k n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (d_b : Fin (k + 1 + n) →₀ ℕ) (b : MvPolynomial (Fin (k + 1 + n)) ℚ)
    (β : Fin (k + 1 + n) →₀ ℕ) :
    (facePoly k n H code d_b b).coeff β =
      @ite _ (β = d_b ∨ ∃ j : Fin H.length,
          H.get j = diffHyperplane k n d_b β ∧ signCode code j.val = 1)
        (Classical.propDecidable _) (b.coeff β) 0 := by
  classical
  simp only [facePoly, MvPolynomial.coeff_sum]
  by_cases hβ : β ∈ b.support
  · rw [Finset.sum_eq_single β]
    · split_ifs <;> simp
    · intro γ _ hne
      split_ifs <;> simp [hne.symm]
    · intro hnot; exact (hnot hβ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hβ, ite_self]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hne : β ≠ γ := fun h ↦ hβ (h ▸ hγ)
    split_ifs <;> simp [hne]

@[simp]
theorem facePoly_zero (k n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (d_b : Fin (k + 1 + n) →₀ ℕ) :
    facePoly k n H code d_b 0 = 0 := by
  simp [facePoly]

/-- The `k`-variable rational generators extracted from a Gröbner-fan cell `(W, B)` at sign vector
`code`. -/
noncomputable def cellSubGens (k n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (W : Fin (k + 1 + n) → ℕ) (B : List (MvPolynomial (Fin (k + 1 + n)) ℚ)) :
    List (Fin n → MvPolynomial (Fin k) ℚ) :=
  let m_W := MonomialOrder.lex.weightRefinement W
  (B.filter fun b ↦ @decide (∀ β ∈ b.support, zDegFin k n β = 1)
    (Classical.propDecidable _)).map fun b i ↦
    evalX0OnePoly (fromZLinearFin (facePoly k n H code (m_W.degree b) b) i)

theorem cellSubGens_def (k n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (W : Fin (k + 1 + n) → ℕ) (B : List (MvPolynomial (Fin (k + 1 + n)) ℚ)) :
    cellSubGens k n H code W B =
      (B.filter fun b ↦ @decide (∀ β ∈ b.support, zDegFin k n β = 1)
        (Classical.propDecidable _)).map fun b i ↦
        evalX0OnePoly
          (fromZLinearFin (facePoly k n H code ((MonomialOrder.lex.weightRefinement W).degree b) b)
            i) := by
  rfl

/-- Complete finite rational certificate for the `e₀`-direction obstruction of `G_rat`,
parameterized by the recursive `k`-variable obstruction predicate `subBad`. -/
def IsE0BadCert (k n : ℕ) (G_rat : List (Fin n → MvPolynomial (Fin (k + 1)) ℚ))
    (subBad : List (Fin n → MvPolynomial (Fin k) ℚ) → Prop) : Prop :=
  ∃ (G_sat : List (MvPolynomial (Fin (k + 1 + n + 1)) ℚ))
    (S_sat : List (MvPolynomial (Fin (k + 1 + n)) ℚ))
    (fan : List ((Fin (k + 1 + n) → ℕ) × List (MvPolynomial (Fin (k + 1 + n)) ℚ)))
    (H : List ((Fin n → ℤ) × ℤ)),
    IsGBCert MonomialOrder.lex (e0SatElimGens G_rat) G_sat ∧
    (∀ p ∈ S_sat, MvPolynomial.rename Fin.succ p ∈ G_sat) ∧
    (∀ g ∈ G_sat, (∀ α ∈ g.support, α 0 = 0) → ∃ p ∈ S_sat, MvPolynomial.rename Fin.succ p = g) ∧
    (∀ cell ∈ fan,
      IsGBCert (MonomialOrder.lex.weightRefinement cell.1) S_sat cell.2 ∧
      ∀ b ∈ cell.2, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e) ∧
    ∀ code : ℕ, code < 3 ^ H.length →
      (∃ u y : List ℚ, ∃ y0 : ℚ, IsAffineMotzkinWitness n H code u y y0) ∨
      ∃ ℓ : Fin fan.length,
        let W := (fan.get ℓ).1
        let B := (fan.get ℓ).2
        let m_W := MonomialOrder.lex.weightRefinement W
        (∀ b ∈ B, ∀ β ∈ b.support, β ≠ m_W.degree b →
          ∃ j : Fin H.length, H.get j = diffHyperplane k n (m_W.degree b) β ∧
            signCode code j.val ≠ 2) ∧
        subBad (cellSubGens k n H code W B)

theorem isE0BadCert_def (k n : ℕ) (G_rat : List (Fin n → MvPolynomial (Fin (k + 1)) ℚ))
    (subBad : List (Fin n → MvPolynomial (Fin k) ℚ) → Prop) :
    IsE0BadCert k n G_rat subBad ↔
      ∃ (G_sat : List (MvPolynomial (Fin (k + 1 + n + 1)) ℚ))
        (S_sat : List (MvPolynomial (Fin (k + 1 + n)) ℚ))
        (fan : List ((Fin (k + 1 + n) → ℕ) × List (MvPolynomial (Fin (k + 1 + n)) ℚ)))
        (H : List ((Fin n → ℤ) × ℤ)),
        IsGBCert MonomialOrder.lex (e0SatElimGens G_rat) G_sat ∧
        (∀ p ∈ S_sat, MvPolynomial.rename Fin.succ p ∈ G_sat) ∧
        (∀ g ∈ G_sat, (∀ α ∈ g.support, α 0 = 0) →
          ∃ p ∈ S_sat, MvPolynomial.rename Fin.succ p = g) ∧
        (∀ cell ∈ fan,
          IsGBCert (MonomialOrder.lex.weightRefinement cell.1) S_sat cell.2 ∧
          ∀ b ∈ cell.2, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e) ∧
        ∀ code : ℕ, code < 3 ^ H.length →
          (∃ u y : List ℚ, ∃ y0 : ℚ, IsAffineMotzkinWitness n H code u y y0) ∨
          ∃ ℓ : Fin fan.length,
            let W := (fan.get ℓ).1
            let B := (fan.get ℓ).2
            let m_W := MonomialOrder.lex.weightRefinement W
            (∀ b ∈ B, ∀ β ∈ b.support, β ≠ m_W.degree b →
              ∃ j : Fin H.length, H.get j = diffHyperplane k n (m_W.degree b) β ∧
                signCode code j.val ≠ 2) ∧
            subBad (cellSubGens k n H code W B) := by
  exact Iff.rfl

private lemma isUpperSet_range_finSucc (m : ℕ) :
    IsUpperSet (Set.range (Fin.succ : Fin m → Fin (m + 1))) := by
  rintro a b hab ⟨i, rfl⟩
  have hpos : 0 < b.val := by
    have : i.succ.val ≤ b.val := hab
    simp at this; omega
  exact ⟨⟨b.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma coeff_rename_succ_eq_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin m) R) {α : Fin (m + 1) →₀ ℕ}
    (hα : α ∈ (MvPolynomial.rename Fin.succ p).support) : α 0 = 0 := by
  classical
  rw [MvPolynomial.mem_support_iff, p.as_sum, map_sum, MvPolynomial.coeff_sum] at hα
  obtain ⟨β, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · rw [heq]
    exact Finsupp.mapDomain_of_notMem_range β 0 fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj
  · exact (hne rfl).elim

/-- **Soundness of `IsE0BadCert`**: a valid finite rational certificate implies that for every
shift `s : Fin n → ℝ`, the `k`-variable `x₀ ↦ 1` reduction of `In_{e₀, s}(M)` contains no positive
Laurent tuple. -/
theorem e0_bad_of_isE0BadCert {k n : ℕ}
    (G_rat : List (Fin n → MvPolynomial (Fin (k + 1)) ℚ))
    (hcert : IsE0BadCert k n G_rat fun G_sub ↦
      ¬ ∃ h ∈ AddMonoidAlgebra.laurentSpanOfList
          (G_sub.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)),
        AddMonoidAlgebra.IsPosLaurentTuple h) :
    ∀ s : Fin n → ℝ,
      ¬ ∃ h ∈ evalX0OneSubmodule
          (shiftedInitialSubmodule (dirE0 k) s
            (AddMonoidAlgebra.laurentSpanOfList
              (G_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)))),
        AddMonoidAlgebra.IsPosLaurentTuple h := by
  classical
  obtain ⟨G_sat, S_sat, fan, H, hG_sat, hS_sub, hS_cov, hfan, hcells⟩ := hcert
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  let G_real := G_rat.map fun g i ↦ MvPolynomial.map φ (g i)
  -- Step 1: Certify `Ideal.span S_sat = e0SatIdeal G_rat` and its real extension.
  have hGB_sat_Q := isGroebnerBasis_of_isGBCert hG_sat
  rw [e0SatElimGens_span_eq] at hGB_sat_Q
  have hS_sat_Q : e0SatIdeal G_rat =
      Ideal.span (S_sat.toFinset : Set (MvPolynomial (Fin (k + 1 + n)) ℚ)) := by
    have helim := (hGB_sat_Q.comap_rename_lex Fin.strictMono_succ
      (isUpperSet_range_finSucc (k + 1 + n))).ideal_eq_span
    rw [← e0SatIdeal_def] at helim
    rw [helim]
    congr 1; ext p
    simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
    constructor
    · intro hp
      obtain ⟨p', hp', heq⟩ := hS_cov _ hp (fun α hα ↦ coeff_rename_succ_eq_zero p hα)
      have : p' = p := MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) heq
      rwa [← this]
    · exact hS_sub p
  have hS_sat_R : e0SatIdeal G_real =
      Ideal.span (MvPolynomial.map φ ''
        (S_sat.toFinset : Set (MvPolynomial (Fin (k + 1 + n)) ℚ))) := by
    have hGB_sat_R := hGB_sat_Q.map hφ_inj
      (fun g _ hg0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 hg0)
    have hmap_elim :
        (Ideal.span (Set.range fun r : Fin G_rat.length ↦
            MvPolynomial.rename Fin.succ (toZLinearFin (G_rat.get r))) ⊔
          Ideal.span {e0SatElimPoly k n (R := ℚ)}).map (MvPolynomial.map φ) =
        Ideal.span (Set.range fun r : Fin G_real.length ↦
            MvPolynomial.rename Fin.succ (toZLinearFin (G_real.get r))) ⊔
          Ideal.span {e0SatElimPoly k n (R := ℝ)} := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      congr 1
      · congr 1; ext x
        simp only [Set.mem_image, Set.mem_range, G_real]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
          refine ⟨r.cast (List.length_map _).symm, ?_⟩
          simp [MvPolynomial.map_rename, map_toZLinearFin]
        · rintro ⟨r, rfl⟩
          refine ⟨_, ⟨r.cast (List.length_map _), rfl⟩, ?_⟩
          simp [MvPolynomial.map_rename, map_toZLinearFin]
      · congr 1; ext x
        simp [map_e0SatElimPoly]
    rw [hmap_elim] at hGB_sat_R
    have helim := (hGB_sat_R.comap_rename_lex Fin.strictMono_succ
      (isUpperSet_range_finSucc (k + 1 + n))).ideal_eq_span
    rw [← e0SatIdeal_def] at helim
    rw [helim]
    congr 1; ext q
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨g, hg, hEq⟩
      have h0 : ∀ α ∈ g.support, α 0 = 0 := by
        intro α hα
        have hα' : α ∈ (MvPolynomial.rename Fin.succ q).support := by
          rw [← hEq, MvPolynomial.support_map_of_injective _ hφ_inj]; exact hα
        exact coeff_rename_succ_eq_zero q hα'
      obtain ⟨p, hp, rfl⟩ := hS_cov g hg h0
      refine ⟨p, hp, ?_⟩
      apply MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
      rw [← hEq, MvPolynomial.map_rename]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨MvPolynomial.rename Fin.succ p, hS_sub p hp, MvPolynomial.map_rename _ _ _⟩
  -- Step 2: For any shift `s : Fin n → ℝ`, pick its sign code `code < 3 ^ H.length`.
  intro s
  obtain ⟨code, hcode_lt, hmatches⟩ := exists_signCode_matches n H s
  have hmatches' := (matchesSignCode_def n H code s).mp hmatches
  rcases hcells code hcode_lt with ⟨u, y, y0, hmotz⟩ | ⟨ℓ, hcone, hsubBad⟩
  · exact (not_matchesSignCode_of_isAffineMotzkinWitness hmotz ⟨s, hmatches⟩).elim
  · let W := (fan.get ℓ).1
    let B := (fan.get ℓ).2
    let m_W := MonomialOrder.lex.weightRefinement W
    obtain ⟨hGB_B_cert, hB_zhom⟩ := hfan (fan.get ℓ) (List.get_mem _ _)
    have hB_ne0 : ∀ b ∈ B, b ≠ 0 := ((isGBCert_def _ _ _).mp hGB_B_cert).1
    have hGB_B_Q := isGroebnerBasis_of_isGBCert hGB_B_cert
    have hGB_B_R : m_W.IsGroebnerBasis
        (MvPolynomial.map φ '' (B.toFinset : Set _)) (e0SatIdeal G_real) := by
      have hmap := hGB_B_Q.map hφ_inj (fun g _ hg0 ↦ m_W.isUnit_leadingCoeff.2 hg0)
      rw [Ideal.map_span] at hmap
      rwa [← hS_sat_R] at hmap
    -- Lift `B` to a `realWeightOrder m_W (e0ShiftWeight k n s)`-GB of `e0SatIdeal G_real`!
    let Ws := e0ShiftWeight k n s
    have hWs_nn := e0ShiftWeight_nonneg k n s
    let m_s := realWeightOrder m_W Ws hWs_nn
    have hdeg_eq : ∀ b ∈ MvPolynomial.map φ '' (B.toFinset : Set _),
        m_s.degree b = m_W.degree b := by
      rintro _ ⟨b, hb, rfl⟩
      have hb_mem : b ∈ B := List.mem_toFinset.mp hb
      have hb0 : b ≠ 0 := hB_ne0 b hb_mem
      have hmb0 : MvPolynomial.map φ b ≠ 0 := fun h0 ↦
        hb0 (MvPolynomial.map_injective φ hφ_inj (h0.trans (map_zero _).symm))
      rw [m_W.degree_map_of_injective hφ_inj]
      refine m_s.toSyn.injective (le_antisymm ?_ ?_)
      · -- Show `m_s.degree (map φ b) ≼[m_s] m_W.degree b`.
        have hmem_supp : m_s.degree (MvPolynomial.map φ b) ∈ b.support := by
          rw [← MvPolynomial.support_map_of_injective b hφ_inj]
          exact m_s.degree_mem_support hmb0
        by_cases heq : m_s.degree (MvPolynomial.map φ b) = m_W.degree b
        · rw [heq]
        · obtain ⟨j, hjH, hjsign⟩ := hcone b hb_mem _ hmem_supp heq
          obtain ⟨e, he⟩ := hB_zhom b hb_mem
          have hz_eq :
              zDegFin k n (m_W.degree b) = zDegFin k n (m_s.degree (MvPolynomial.map φ b)) := by
            rw [he _ (m_W.degree_mem_support hb0), he _ hmem_supp]
          have hdiff := realWeight_e0ShiftWeight_sub k n s hz_eq
          have hle_wt : realWeight Ws (m_s.degree (MvPolynomial.map φ b)) ≤
              realWeight Ws (m_W.degree b) := by
            have hlt3 : signCode code j.val < 3 := signCode_lt_three code j.val
            have hmj := hmatches' j
            rw [← hjH] at hdiff
            by_cases h0 : signCode code j.val = 0
            · have := hmj.1 h0; linarith
            · have h1 : signCode code j.val = 1 := by omega
              have := hmj.2.1 h1; linarith
          rcases lt_or_eq_of_le hle_wt with hlt | heq_wt
          · exact le_of_lt (realWeightOrder_lt_of_weight_lt m_W Ws hWs_nn hlt)
          · rcases lt_or_eq_of_le (m_W.le_degree hmem_supp) with hlt_mW | heq_mW
            · exact le_of_lt ((realWeightOrder_lt_iff m_W Ws hWs_nn).mpr (Or.inr ⟨heq_wt, hlt_mW⟩))
            · rw [m_W.toSyn.injective heq_mW]
      · exact m_s.le_degree (by
          rw [MvPolynomial.support_map_of_injective b hφ_inj]
          exact m_W.degree_mem_support hb0)
    have hGB_s : m_s.IsGroebnerBasis
        (MvPolynomial.map φ '' (B.toFinset : Set _)) (e0SatIdeal G_real) :=
      isGroebnerBasis_of_degree_eq m_W m_s hGB_B_R hdeg_eq
    -- Compare `facePoly` with `realWeightInitialForm Ws (map φ b)` for every `b ∈ B`.
    have hface_eq : ∀ b ∈ B,
        MvPolynomial.map φ (facePoly k n H code (m_W.degree b) b) =
          realWeightInitialForm Ws (MvPolynomial.map φ b) := by
      intro b hb
      have hb0 : b ≠ 0 := hB_ne0 b hb
      obtain ⟨e, he⟩ := hB_zhom b hb
      have hdeg_wt : realWeightDeg Ws (MvPolynomial.map φ b) = realWeight Ws (m_W.degree b) := by
        refine realWeightDeg_eq_of_le_of_exists Ws (fun β hβ ↦ ?_) ⟨m_W.degree b, ?_, rfl⟩
        · rw [MvPolynomial.support_map_of_injective b hφ_inj] at hβ
          by_cases hEq : β = m_W.degree b
          · rw [hEq]
          · obtain ⟨j, hjH, hjsign⟩ := hcone b hb β hβ hEq
            have hz_eq : zDegFin k n (m_W.degree b) = zDegFin k n β := by
              rw [he _ (m_W.degree_mem_support hb0), he _ hβ]
            have hdiff := realWeight_e0ShiftWeight_sub k n s hz_eq
            rw [← hjH] at hdiff
            have hlt3 : signCode code j.val < 3 := signCode_lt_three code j.val
            by_cases h0 : signCode code j.val = 0
            · linarith [(hmatches' j).1 h0]
            · linarith [(hmatches' j).2.1 (by omega)]
        · rw [MvPolynomial.support_map_of_injective b hφ_inj]
          exact m_W.degree_mem_support hb0
      ext β
      rw [MvPolynomial.coeff_map, coeff_facePoly, coeff_realWeightInitialForm, hdeg_wt,
        MvPolynomial.coeff_map]
      by_cases hβ : β ∈ b.support
      · have hiff : (β = m_W.degree b ∨ ∃ j : Fin H.length,
            H.get j = diffHyperplane k n (m_W.degree b) β ∧ signCode code j.val = 1) ↔
            realWeight Ws β = realWeight Ws (m_W.degree b) := by
          have hz_eq : zDegFin k n (m_W.degree b) = zDegFin k n β := by
            rw [he _ (m_W.degree_mem_support hb0), he _ hβ]
          have hdiff := realWeight_e0ShiftWeight_sub k n s hz_eq
          constructor
          · rintro (rfl | ⟨j, hjH, hj1⟩)
            · rfl
            · rw [← hjH] at hdiff; linarith [(hmatches' j).2.1 hj1]
          · intro heq_wt
            by_cases hEq : β = m_W.degree b
            · exact Or.inl hEq
            · right
              obtain ⟨j, hjH, hjsign⟩ := hcone b hb β hβ hEq
              refine ⟨j, hjH, ?_⟩
              have hlt3 : signCode code j.val < 3 := signCode_lt_three code j.val
              by_contra hne1
              have h0 : signCode code j.val = 0 := by omega
              have := (hmatches' j).1 h0
              rw [← hjH] at hdiff
              linarith
        by_cases hc : realWeight Ws β = realWeight Ws (m_W.degree b)
        · have hc' := hiff.mpr hc
          simp only [hc', hc, ↓reduceIte]
        · have hc' := mt hiff.mp hc
          simp only [hc', hc, ↓reduceIte, map_zero]
      · have h0 : b.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
        simp [h0]
    -- Show `evalX0OneSubmodule (shiftedInitialSubmodule (dirE0 k) s M) ≤ laurentSpanOfList (...)`.
    have hsub_le : evalX0OneSubmodule
        (shiftedInitialSubmodule (dirE0 k) s (AddMonoidAlgebra.laurentSpanOfList G_real)) ≤
        AddMonoidAlgebra.laurentSpanOfList
          ((cellSubGens k n H code W B).map fun g i ↦ MvPolynomial.map φ (g i)) := by
      let B1 := B.filter fun b ↦
        @decide (∀ β ∈ b.support, zDegFin k n β = 1) (Classical.propDecidable _)
      have hspan_init : shiftedInitialSubmodule (dirE0 k) s
          (AddMonoidAlgebra.laurentSpanOfList G_real) ≤
          Submodule.span (AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ))
            ((fun b ↦ polyToLaurentTuple
                (fromZLinearFin (realWeightInitialForm Ws (MvPolynomial.map φ b)))) ''
              (B1.toFinset : Set _)) := by
        rw [shiftedInitialSubmodule_def, Submodule.span_le]
        rintro _ ⟨g, hgM, rfl⟩
        obtain ⟨μ, f, hshift⟩ := exists_monomial_shift_to_poly g
        have hfM : polyToLaurentTuple f ∈ AddMonoidAlgebra.laurentSpanOfList G_real := by
          rw [← hshift]; exact (AddMonoidAlgebra.laurentSpanOfList G_real).smul_mem _ hgM
        have hfI : toZLinearFin f ∈ e0SatIdeal G_real :=
          (mem_e0SatIdeal_real_iff_laurent G_real f).mpr hfM
        have hin_mem := realWeightInitialForm_mem_span_of_isGroebnerBasis m_s Ws
          (fun a b hlt ↦ realWeightOrder_lt_of_weight_lt m_W Ws hWs_nn hlt) hGB_s _ hfI
        rw [Ideal.span, Submodule.mem_span_set] at hin_mem
        obtain ⟨c, hT_sub, hsum⟩ := hin_mem
        let T := c.support
        -- Take the `zDeg = 1` component of `hsum`.
        have hcomp := congr_arg (MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1) hsum
        have hf_in_z1 : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
            (realWeightInitialForm Ws (toZLinearFin f)) 1 := by
          intro α hα
          have hsupp := ((mem_support_realWeightInitialForm Ws _ α).mp
            (MvPolynomial.mem_support_iff.mpr hα)).1
          exact isWeightedHomogeneous_toZLinearFin f (MvPolynomial.mem_support_iff.mp hsupp)
        rw [hf_in_z1.weightedHomogeneousComponent_same, Finsupp.sum, map_sum] at hcomp
        change ∑ x ∈ T, MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1 (c x * x) =
          realWeightInitialForm Ws (toZLinearFin f) at hcomp
        have hT_form : ∀ r ∈ T, ∃ b ∈ B, r = realWeightInitialForm Ws (MvPolynomial.map φ b) := by
          intro r hr
          obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hT_sub hr
          exact ⟨b, List.mem_toFinset.mp hb, rfl⟩
        -- Apply `polyToLaurentTuple ∘ fromZLinearFin` term by term!
        have hpoly_in : tupleShiftedInitialForm (dirE0 k) s (polyToLaurentTuple f) ∈
            Submodule.span (AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ))
              ((fun b ↦ polyToLaurentTuple
                  (fromZLinearFin (realWeightInitialForm Ws (MvPolynomial.map φ b)))) ''
                (B1.toFinset : Set _)) := by
          rw [← fromZLinearFin_toZLinearFin f, ← polyToLaurentTuple_fromZLinearFin_initialForm s
            (fun β hβ ↦ by
              rw [zDegFin_def]
              exact isWeightedHomogeneous_toZLinearFin f (MvPolynomial.mem_support_iff.mp hβ))]
          rw [← hcomp]
          -- Show `fromZLinearFin` distributes over `∑ r ∈ T, ...` and each term lies in the span.
          have hlin_sum : ∀ (S : Finset (MvPolynomial (Fin (k + 1 + n)) ℝ))
              (F : MvPolynomial (Fin (k + 1 + n)) ℝ → MvPolynomial (Fin (k + 1 + n)) ℝ),
              (∀ r ∈ S, MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) (F r) 1) →
              polyToLaurentTuple (fromZLinearFin (∑ r ∈ S, F r)) =
                ∑ r ∈ S, polyToLaurentTuple (fromZLinearFin (F r)) := by
            intro S F hF
            induction S using Finset.induction_on with
            | empty =>
              funext i
              have h0 : fromZLinearFin (0 : MvPolynomial (Fin (k + 1 + n)) ℝ) i = 0 := by
                ext m; simp [coeff_fromZLinearFin]
              simp [h0, polyToLaurentTuple_apply]
            | insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have hS1 : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) (∑ r ∈ S, F r) 1 :=
                MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun r hr ↦
                  hF r (Finset.mem_insert_of_mem hr)
              have ha1 := hF a (Finset.mem_insert_self a S)
              have hadd : fromZLinearFin (F a + ∑ r ∈ S, F r) =
                  fromZLinearFin (F a) + fromZLinearFin (∑ r ∈ S, F r) := by
                have h1 : toZLinearFin (fromZLinearFin (F a) + fromZLinearFin (∑ r ∈ S, F r)) =
                    F a + ∑ r ∈ S, F r := by
                  rw [toZLinearFin_add, toZLinearFin_fromZLinearFin ha1,
                    toZLinearFin_fromZLinearFin hS1]
                rw [← h1, fromZLinearFin_toZLinearFin]
              rw [hadd, show polyToLaurentTuple (fromZLinearFin (F a) +
                  fromZLinearFin (∑ r ∈ S, F r)) =
                polyToLaurentTuple (fromZLinearFin (F a)) +
                  polyToLaurentTuple (fromZLinearFin (∑ r ∈ S, F r)) from
                funext fun i ↦ by simp [polyToLaurentTuple_apply]]
              rw [ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)]
          rw [hlin_sum T _ fun r _ ↦
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 1 _]
          refine Submodule.sum_mem _ fun r hr ↦ ?_
          obtain ⟨b, hbB, rfl⟩ := hT_form r hr
          obtain ⟨eb, heb⟩ := hB_zhom b hbB
          have hb_ne := hB_ne0 b hbB
          have heb_ge : 1 ≤ eb := by
            obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hb_ne
            have hbm : MvPolynomial.map φ b ∈ e0SatIdeal G_real :=
              hGB_B_R.subset ⟨b, List.mem_toFinset.mpr hbB, rfl⟩
            have hβ' : β ∈ (MvPolynomial.map φ b).support := by
              rwa [MvPolynomial.support_map_of_injective _ hφ_inj]
            have hpos := zDegFin_pos_of_mem_e0SatIdeal G_real hbm hβ'
            have := heb β hβ; omega
          have hrin_hom : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
              (realWeightInitialForm Ws (MvPolynomial.map φ b)) eb := by
            intro α hα
            have h1 := ((mem_support_realWeightInitialForm Ws _ α).mp
              (MvPolynomial.mem_support_iff.mpr hα)).1
            rw [MvPolynomial.support_map_of_injective _ hφ_inj] at h1
            rw [← zDegFin_def]; exact heb α h1
          by_cases heb1 : eb = 1
          · subst heb1
            have hb_B1 : b ∈ B1 := by
              simp only [B1, List.mem_filter, decide_eq_true_eq]
              exact ⟨hbB, heb⟩
            have hcomp_mul : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1
                (c (realWeightInitialForm Ws (MvPolynomial.map φ b)) *
                  realWeightInitialForm Ws (MvPolynomial.map φ b)) =
                MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0
                  (c (realWeightInitialForm Ws (MvPolynomial.map φ b))) *
                  realWeightInitialForm Ws (MvPolynomial.map φ b) := by
              ext α
              rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
                MvPolynomial.coeff_mul]
              split_ifs with h1
              · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
                have hsum := Finset.mem_antidiagonal.mp hxy
                rw [MvPolynomial.coeff_weightedHomogeneousComponent]
                by_cases h2 : (realWeightInitialForm Ws (MvPolynomial.map φ b)).coeff xy.2 = 0
                · simp [h2]
                · have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = 1 := hrin_hom h2
                  have hw1 : Finsupp.weight (zWeightFin k n) xy.1 = 0 := by
                    have := congr_arg (Finsupp.weight (zWeightFin k n)) hsum
                    rw [map_add, hw2] at this; omega
                  simp [hw1]
              · symm; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
                have hsum := Finset.mem_antidiagonal.mp hxy
                rw [MvPolynomial.coeff_weightedHomogeneousComponent]
                by_cases h2 : (realWeightInitialForm Ws (MvPolynomial.map φ b)).coeff xy.2 = 0
                · simp [h2]
                · have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = 1 := hrin_hom h2
                  have hne0 : Finsupp.weight (zWeightFin k n) xy.1 ≠ 0 := by
                    intro h0; apply h1; rw [← hsum, map_add, h0, hw2, zero_add]
                  simp [hne0]
            obtain ⟨q, hq⟩ := exists_rename_castAdd_of_zDegFin_zero
              (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 0
                (c (realWeightInitialForm Ws (MvPolynomial.map φ b))))
            rw [hcomp_mul, ← hq]
            have hfrom_smul : fromZLinearFin (MvPolynomial.rename (Fin.castAdd n) q *
                realWeightInitialForm Ws (MvPolynomial.map φ b)) =
                q • fromZLinearFin (realWeightInitialForm Ws (MvPolynomial.map φ b)) := by
              have h1 : toZLinearFin (q • fromZLinearFin
                  (realWeightInitialForm Ws (MvPolynomial.map φ b))) =
                  MvPolynomial.rename (Fin.castAdd n) q *
                    realWeightInitialForm Ws (MvPolynomial.map φ b) := by
                rw [toZLinearFin_smul, toZLinearFin_fromZLinearFin hrin_hom]
              rw [← h1, fromZLinearFin_toZLinearFin]
            rw [hfrom_smul]
            have hpt_smul : polyToLaurentTuple (q • fromZLinearFin
                (realWeightInitialForm Ws (MvPolynomial.map φ b))) =
                polyToLaurent (k + 1) q • polyToLaurentTuple
                  (fromZLinearFin (realWeightInitialForm Ws (MvPolynomial.map φ b))) :=
              funext fun i ↦ by simp [polyToLaurentTuple_apply]
            rw [hpt_smul]
            exact Submodule.smul_mem _ _
              (Submodule.subset_span ⟨b, List.mem_toFinset.mpr hb_B1, rfl⟩)
          · have hcomp0 : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1
                (c (realWeightInitialForm Ws (MvPolynomial.map φ b)) *
                  realWeightInitialForm Ws (MvPolynomial.map φ b)) = 0 := by
              ext α
              rw [MvPolynomial.coeff_weightedHomogeneousComponent,
                AddMonoidAlgebra.coeff_zero, zero_apply]
              split_ifs with h1
              · rw [MvPolynomial.coeff_mul]
                refine Finset.sum_eq_zero fun xy hxy ↦ ?_
                have hsum := Finset.mem_antidiagonal.mp hxy
                by_cases h2 : (realWeightInitialForm Ws (MvPolynomial.map φ b)).coeff xy.2 = 0
                · simp [h2]
                · have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = eb := hrin_hom h2
                  have := congr_arg (Finsupp.weight (zWeightFin k n)) hsum
                  rw [map_add, hw2] at this
                  omega
              · rfl
            have hfrom0 : fromZLinearFin (0 : MvPolynomial (Fin (k + 1 + n)) ℝ) = 0 := by
              funext i; ext m; simp [coeff_fromZLinearFin]
            rw [hcomp0, hfrom0,
              show polyToLaurentTuple (0 : Fin n → MvPolynomial (Fin (k + 1)) ℝ) = 0 from
              funext fun i ↦ by simp [polyToLaurentTuple_apply]]
            exact Submodule.zero_mem _
        -- Unshift by `single (-natToIntExp (k + 1) μ) 1`!
        have hinit_shift : tupleShiftedInitialForm (dirE0 k) s (polyToLaurentTuple f) =
            AddMonoidAlgebra.single (natToIntExp (k + 1) μ) (1 : ℝ) •
              tupleShiftedInitialForm (dirE0 k) s g := by
          rw [← hshift, tupleShiftedInitialForm_single_smul _ _ _ one_ne_zero]
        have hg_eq : tupleShiftedInitialForm (dirE0 k) s g =
            AddMonoidAlgebra.single (-natToIntExp (k + 1) μ) (1 : ℝ) •
              tupleShiftedInitialForm (dirE0 k) s (polyToLaurentTuple f) := by
          rw [hinit_shift, smul_smul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
          have h1 : (AddMonoidAlgebra.single (0 : Fin (k + 1) →₀ ℤ) (1 : ℝ)) = 1 := rfl
          rw [h1, one_smul]
        rw [hg_eq]
        exact Submodule.smul_mem _ _ hpoly_in
      -- Apply `evalX0OneSubmodule` to `hspan_init`.
      intro h hh
      obtain ⟨g, hg, rfl⟩ := (mem_evalX0OneSubmodule_iff _ _).mp hh
      have hg' := hspan_init hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg'
      · rintro _ ⟨b, hbB1, rfl⟩
        have hb_mem : b ∈ B1 := List.mem_toFinset.mp hbB1
        have hbB : b ∈ B := (List.mem_filter.mp hb_mem).1
        rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum]
        have hgen_mem : (fun i ↦ MvPolynomial.map φ
            (evalX0OnePoly (fromZLinearFin (facePoly k n H code (m_W.degree b) b) i))) ∈
            ((cellSubGens k n H code W B).map fun g i ↦ MvPolynomial.map φ (g i)) := by
          simp only [cellSubGens, List.mem_map]
          exact ⟨fun i ↦ evalX0OnePoly (fromZLinearFin (facePoly k n H code (m_W.degree b) b) i),
            ⟨b, hb_mem, rfl⟩, rfl⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hgen_mem
        refine ⟨fun r' ↦ if r' = r then 1 else 0, ?_⟩
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp only [↓reduceIte, Pi.smul_apply, one_smul, hr, map_evalX0OnePoly,
            map_fromZLinearFin, hface_eq b hbB, polyToLaurentTuple_apply]
          rw [← polyToLaurent_eq_toLaurentHom]
          exact polyToLaurent_evalX0OnePoly _
        · intro r' _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hzero : (fun i : Fin n ↦
            evalX0OneRingHom k ((0 : Fin n → AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ)) i)) = 0 :=
          funext fun _ ↦ map_zero _
        rw [hzero]; exact Submodule.zero_mem _
      · intro g₁ g₂ _ _ ih₁ ih₂
        have hadd : (fun i ↦ evalX0OneRingHom k ((g₁ + g₂) i)) =
            (fun i ↦ evalX0OneRingHom k (g₁ i)) + (fun i ↦ evalX0OneRingHom k (g₂ i)) :=
          funext fun i ↦ map_add _ _ _
        rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
      · intro q g _ ihg
        have hsmul : (fun i ↦ evalX0OneRingHom k ((q • g) i)) =
            evalX0OneRingHom k q • (fun i ↦ evalX0OneRingHom k (g i)) :=
          funext fun i ↦ map_mul _ _ _
        rw [hsmul]; exact Submodule.smul_mem _ _ ihg
    rintro ⟨h, hh, hpos⟩
    exact hsubBad ⟨h, hsub_le hh, hpos⟩

private lemma exists_cell_of_ltOf {k n : ℕ}
    (G_rat : List (Fin n → MvPolynomial (Fin (k + 1)) ℚ))
    (S_sat : List (MvPolynomial (Fin (k + 1 + n)) ℚ))
    (hS_sat_span : Ideal.span (S_sat.toFinset : Set _) = e0SatIdeal G_rat)
    (s₀ : Fin n → ℝ) :
    ∃ (W : Fin (k + 1 + n) → ℕ) (B : List (MvPolynomial (Fin (k + 1 + n)) ℚ)),
      IsGBCert (MonomialOrder.lex.weightRefinement W) S_sat B ∧
      (∀ b ∈ B, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e) ∧
      ∀ s : Fin n → ℝ,
        Ideal.span ((realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s)
          (e0ShiftWeight_nonneg k n s)).leadingTerm ''
            (e0SatIdeal G_rat : Set (MvPolynomial (Fin (k + 1 + n)) ℚ))) =
        Ideal.span ((realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s₀)
          (e0ShiftWeight_nonneg k n s₀)).leadingTerm ''
            (e0SatIdeal G_rat : Set (MvPolynomial (Fin (k + 1 + n)) ℚ))) →
        ∀ b ∈ B, ∀ β ∈ b.support,
          realWeight (e0ShiftWeight k n s) β ≤
            realWeight (e0ShiftWeight k n s)
              ((MonomialOrder.lex.weightRefinement W).degree b) := by
  classical
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  let I_sat := e0SatIdeal G_rat
  have hI_hom :
      I_sat.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule ℚ (zWeightFin k n)) :=
    e0SatIdeal_isHomogeneous G_rat
  let m_s0 := realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s₀)
    (e0ShiftWeight_nonneg k n s₀)
  obtain ⟨B_set, hB_red⟩ := m_s0.exists_isReducedGroebnerBasis I_sat
  let B : List (MvPolynomial (Fin (k + 1 + n)) ℚ) := hB_red.finite.toFinset.toList
  have hB_toFinset : (B.toFinset : Set _) = B_set := by
    ext b; simp [B]
  have hB_zhom : ∀ b ∈ B, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e := by
    intro b hb
    have hb_set : b ∈ B_set := hB_toFinset ▸ List.mem_toFinset.mpr hb
    have hwh := hB_red.isWeightedHomogeneous hI_hom hb_set
    refine ⟨zDegFin k n (m_s0.degree b), fun β hβ ↦ ?_⟩
    rw [zDegFin_def, zDegFin_def]
    exact hwh (MvPolynomial.mem_support_iff.mp hβ)
  let pairs : List (MvPolynomial (Fin (k + 1 + n)) ℚ × (Fin (k + 1 + n) →₀ ℕ)) :=
    B.flatMap fun b ↦ b.support.toList.map fun β ↦ (b, β)
  let eqPairs := pairs.filter fun p ↦
    decide (realWeight (e0ShiftWeight k n s₀) p.2 =
      realWeight (e0ShiftWeight k n s₀) (m_s0.degree p.1))
  let ltPairs := pairs.filter fun p ↦
    decide (realWeight (e0ShiftWeight k n s₀) p.2 <
      realWeight (e0ShiftWeight k n s₀) (m_s0.degree p.1))
  let M_eq : Matrix (Fin eqPairs.length) (Fin n) ℚ := Matrix.of fun r i ↦
    let p := eqPairs.get r
    ((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℚ)
  let b_eq : Fin eqPairs.length → ℚ := fun r ↦
    (-((diffHyperplane k n (m_s0.degree (eqPairs.get r).1) (eqPairs.get r).2).2 : ℚ))
  have hMs0 : M_eq.map φ *ᵥ s₀ = ratVecToReal b_eq := by
    ext r
    let p := eqPairs.get r
    have hmem : p ∈ eqPairs := List.get_mem _ _
    obtain ⟨hp_pairs, hwt_eq⟩ := List.mem_filter.mp hmem
    have hwt_eq' := decide_eq_true_eq.mp hwt_eq
    obtain ⟨b, hbB, hβ_in⟩ := List.mem_flatMap.mp hp_pairs
    obtain ⟨β, hβ_supp, hp_eq⟩ := List.mem_map.mp hβ_in
    have hb0 : b ≠ 0 := hB_red.ne_zero b (hB_toFinset ▸ List.mem_toFinset.mpr hbB)
    obtain ⟨e, he⟩ := hB_zhom b hbB
    have hz_eq : zDegFin k n (m_s0.degree p.1) = zDegFin k n p.2 := by
      rw [← hp_eq]
      rw [he _ (m_s0.degree_mem_support hb0), he _ (Finset.mem_toList.mp hβ_supp)]
    have hdiff := realWeight_e0ShiftWeight_sub k n s₀ hz_eq
    rw [hwt_eq', sub_self] at hdiff
    simp only [M_eq, b_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      ratVecToReal_apply, eq_ratCast, Rat.cast_neg, Rat.cast_intCast, affineEval_def]
      at hdiff ⊢
    linarith
  have hlt_gap : ∀ p ∈ ltPairs,
      ∃ δp : ℝ, 0 < δp ∧ ∀ q : Fin n → ℚ, (∀ i, |(q i : ℝ) - s₀ i| < δp) →
        affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) (fun i ↦ (q i : ℝ)) < 0 := by
    intro p hp
    obtain ⟨hp_pairs, hwt_lt⟩ := List.mem_filter.mp hp
    have hwt_lt' := decide_eq_true_eq.mp hwt_lt
    obtain ⟨b, hbB, hβ_in⟩ := List.mem_flatMap.mp hp_pairs
    obtain ⟨β, hβ_supp, hp_eq⟩ := List.mem_map.mp hβ_in
    have hb0 : b ≠ 0 := hB_red.ne_zero b (hB_toFinset ▸ List.mem_toFinset.mpr hbB)
    obtain ⟨e, he⟩ := hB_zhom b hbB
    have hz_eq : zDegFin k n (m_s0.degree p.1) = zDegFin k n p.2 := by
      rw [← hp_eq]
      rw [he _ (m_s0.degree_mem_support hb0), he _ (Finset.mem_toList.mp hβ_supp)]
    have hneg : affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀ < 0 := by
      rw [← realWeight_e0ShiftWeight_sub k n s₀ hz_eq]; linarith
    let Cnorm : ℝ := 1 + ∑ i : Fin n, |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)|
    have hC_pos : 0 < Cnorm := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        abs_nonneg ((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)
      linarith
    refine ⟨(-affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀) / Cnorm,
      div_pos (by linarith) hC_pos, fun q hq ↦ ?_⟩
    have hdiff_ev :
        affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) (fun i ↦ (q i : ℝ)) -
        affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀ ≤
        (∑ i : Fin n, |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)|) *
          ((-affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀) / Cnorm) := by
      have hsub :
          affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) (fun i ↦ (q i : ℝ)) -
          affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀ =
          ∑ i : Fin n, ((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ) *
            ((q i : ℝ) - s₀ i) := by
        rw [affineEval_def, affineEval_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ) * ((q i : ℝ) - s₀ i)
          ≤ |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ) * ((q i : ℝ) - s₀ i)| :=
            le_abs_self _
        _ = |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)| * |(q i : ℝ) - s₀ i| :=
            abs_mul _ _
        _ ≤ |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)| *
              ((-affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀) / Cnorm) :=
            mul_le_mul_of_nonneg_left (hq i).le (abs_nonneg _)
    have hmul_lt : (∑ i : Fin n, |((diffHyperplane k n (m_s0.degree p.1) p.2).1 i : ℝ)|) *
        ((-affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀) / Cnorm) <
        -affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀ := by
      rw [mul_div_assoc', div_lt_iff₀ hC_pos]
      have hpos_rhs : 0 < -affineEval n (diffHyperplane k n (m_s0.degree p.1) p.2) s₀ := by
        linarith
      nlinarith
    linarith
  let δp : { p // p ∈ ltPairs } → ℝ := fun p ↦ (hlt_gap p.val p.property).choose
  have hδp_pos : ∀ p : { p // p ∈ ltPairs }, 0 < δp p :=
      fun p ↦ (hlt_gap p.val p.property).choose_spec.1
  have hδp_spec : ∀ p : { p // p ∈ ltPairs }, ∀ q : Fin n → ℚ,
      (∀ i, |(q i : ℝ) - s₀ i| < δp p) →
      affineEval n (diffHyperplane k n (m_s0.degree p.val.1) p.val.2) (fun i ↦ (q i : ℝ)) < 0 :=
    fun p ↦ (hlt_gap p.val p.property).choose_spec.2
  let Sδ : Finset ℝ := insert (1 : ℝ) (Finset.univ.image fun p : { p // p ∈ ltPairs } ↦ δp p)
  let δ : ℝ := Sδ.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ Sδ := Finset.min'_mem Sδ (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with h1 | himg
    · rw [h1]; norm_num
    · obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp himg
      rw [← hp_eq]; exact hδp_pos p
  obtain ⟨q, hMq, hq_close⟩ := exists_rat_mulVec_eq_near M_eq b_eq s₀ hMs0 hδ_pos
  let Sq : Finset ℚ := insert (0 : ℚ) (Finset.univ.image fun i : Fin n ↦ -q i)
  let qOff : ℚ := Sq.max' (Finset.insert_nonempty _ _)
  have hq_nn : ∀ i : Fin n, 0 ≤ q i + qOff := by
    intro i
    have hle : -q i ≤ qOff := Finset.le_max' Sq (-q i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    linarith
  let D : ℕ := ∏ i : Fin n, (q i + qOff).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i + qOff).den_pos
  let W_L : Fin (k + 1 + n) → ℕ := fun idx ↦
    if h : idx.val < k + 1 then
      if idx.val = 0 then D else 0
    else
      ((D : ℚ) * (q ⟨idx.val - (k + 1), by omega⟩ + qOff)).num.toNat
  have hW_rat : ∀ i : Fin n, (W_L (Fin.natAdd (k + 1) i) : ℝ) =
      (D : ℝ) * ((q i : ℝ) + (qOff : ℝ)) := by
    intro i
    have hnot : ¬ (k + 1 + i.val < k + 1) := by omega
    simp only [W_L, Fin.val_natAdd, hnot, ↓reduceDIte]
    have hdvd : (q i + qOff).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hdvd
    have hint : (D : ℚ) * (q i + qOff) = ((c : ℤ) * (q i + qOff).num : ℤ) := by
      rw [hc]; push_cast
      calc ((q i + qOff).den : ℚ) * (c : ℚ) * (q i + qOff)
          = (c : ℚ) * ((q i + qOff) * ((q i + qOff).den : ℚ)) := by ring
        _ = (c : ℚ) * ((q i + qOff).num : ℚ) := by rw [Rat.mul_den_eq_num]
    have hnn : 0 ≤ (D : ℚ) * (q i + qOff) := mul_nonneg (Nat.cast_nonneg D) (hq_nn i)
    have hnum_eq : (((D : ℚ) * (q i + qOff)).num.toNat : ℚ) = (D : ℚ) * (q i + qOff) := by
      rw [hint, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by
        have : (0 : ℚ) ≤ ((c : ℤ) * (q i + qOff).num : ℤ) := hint ▸ hnn
        exact_mod_cast this)]
    have hcast := congr_arg (algebraMap ℚ ℝ) hnum_eq
    simpa [eq_ratCast] using hcast
  have hW_diff : ∀ {α β : Fin (k + 1 + n) →₀ ℕ}, zDegFin k n α = zDegFin k n β →
      ((Finsupp.weight W_L β : ℕ) : ℝ) - ((Finsupp.weight W_L α : ℕ) : ℝ) =
        (D : ℝ) * affineEval n (diffHyperplane k n α β) (fun i ↦ (q i : ℝ)) := by
    intro α β hz
    have hform : ∀ γ : Fin (k + 1 + n) →₀ ℕ,
        ((Finsupp.weight W_L γ : ℕ) : ℝ) =
          (D : ℝ) * ((γ (Fin.castAdd n 0) : ℝ) +
            (∑ i : Fin n, (γ (Fin.natAdd (k + 1) i) : ℝ) * (q i : ℝ)) +
            (zDegFin k n γ : ℝ) * (qOff : ℝ)) := by
      intro γ
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Nat.cast_sum,
        Fin.sum_univ_add, zDegFin_eq_sum, Nat.cast_sum, Finset.sum_mul]
      simp only [smul_eq_mul]
      have hx : ∑ j : Fin (k + 1), ((γ (Fin.castAdd n j) * W_L (Fin.castAdd n j) : ℕ) : ℝ) =
          (D : ℝ) * (γ (Fin.castAdd n 0) : ℝ) := by
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · have h0 : Fin.castAdd n (0 : Fin (k + 1)) = 0 := Fin.ext rfl
          simp [W_L, h0, mul_comm]
        · intro j _ hne
          have hcast_ne : Fin.castAdd n j ≠ 0 := fun h ↦
            hne (Fin.ext (by simpa using congr_arg Fin.val h))
          have hle : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
          simp [W_L, hle, hcast_ne]
        · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
      have hz' : ∑ i : Fin n, ((γ (Fin.natAdd (k + 1) i) * W_L (Fin.natAdd (k + 1) i) : ℕ) : ℝ) =
          (D : ℝ) * ((∑ i : Fin n, (γ (Fin.natAdd (k + 1) i) : ℝ) * (q i : ℝ)) +
            ∑ i : Fin n, (γ (Fin.natAdd (k + 1) i) : ℝ) * (qOff : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_mul, hW_rat i]; ring
      rw [hx, hz']; ring
    rw [hform β, hform α, hz, affineEval_def, diffHyperplane_def]
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    ring
  let m_W := MonomialOrder.lex.weightRefinement W_L
  have hdeg_W : ∀ b ∈ B_set, m_W.degree b = m_s0.degree b := by
    intro b hb_set
    have hb_fin : b ∈ (B.toFinset : Set (MvPolynomial (Fin (k + 1 + n)) ℚ)) :=
      hB_toFinset.symm ▸ hb_set
    have hbB : b ∈ B := List.mem_toFinset.mp (Finset.mem_coe.mp hb_fin)
    have hb0 : b ≠ 0 := hB_red.ne_zero b hb_set
    obtain ⟨e, he⟩ := hB_zhom b hbB
    refine m_W.toSyn.injective (le_antisymm ?_ ?_)
    · have hβ_supp := m_W.degree_mem_support hb0
      have hle_s0 : m_W.degree b ≼[m_s0] m_s0.degree b := m_s0.le_degree hβ_supp
      have hz_eq : zDegFin k n (m_s0.degree b) = zDegFin k n (m_W.degree b) := by
        rw [he _ (m_s0.degree_mem_support hb0), he _ hβ_supp]
      have hp_mem : (b, m_W.degree b) ∈ pairs :=
        List.mem_flatMap.mpr ⟨b, hbB, List.mem_map.mpr ⟨m_W.degree b,
          Finset.mem_toList.mpr hβ_supp, rfl⟩⟩
      rcases lt_or_eq_of_le hle_s0 with hlt_s0 | heq_s0
      · rw [realWeightOrder_lt_iff] at hlt_s0
        rcases hlt_s0 with hlt_wt | ⟨heq_wt, hlex⟩
        · have hmem_lt : (b, m_W.degree b) ∈ ltPairs :=
            List.mem_filter.mpr ⟨hp_mem, decide_eq_true hlt_wt⟩
          have hneg := hδp_spec ⟨(b, m_W.degree b), hmem_lt⟩ q fun i ↦ by
            have hle_δ : δ ≤ δp ⟨(b, m_W.degree b), hmem_lt⟩ :=
              Finset.min'_le Sδ _ (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            linarith [hq_close i]
          have hWd := hW_diff hz_eq
          have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
          have hlt_r : ((Finsupp.weight W_L (m_W.degree b) : ℕ) : ℝ) <
              ((Finsupp.weight W_L (m_s0.degree b) : ℕ) : ℝ) := by nlinarith
          have hlt_nat : Finsupp.weight W_L (m_W.degree b) <
              Finsupp.weight W_L (m_s0.degree b) := by exact_mod_cast hlt_r
          exact le_of_lt (MonomialOrder.lex.weightRefinement_lt_of_weight_lt W_L hlt_nat)
        · have hmem_eq : (b, m_W.degree b) ∈ eqPairs :=
            List.mem_filter.mpr ⟨hp_mem, decide_eq_true heq_wt⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem_eq
          have hMqr := congr_fun hMq r
          simp only [M_eq, b_eq, Matrix.mulVec, dotProduct, Matrix.of_apply, hr] at hMqr
          have hev0 : affineEval n (diffHyperplane k n (m_s0.degree b) (m_W.degree b))
              (fun i ↦ (q i : ℝ)) = 0 := by
            have hq_cast := congr_arg φ hMqr
            simp only [map_sum, map_mul, map_neg, eq_ratCast, Rat.cast_intCast,
              affineEval_def] at hq_cast ⊢
            linarith
          have hWd := hW_diff hz_eq
          rw [hev0, mul_zero] at hWd
          have heq_r : ((Finsupp.weight W_L (m_W.degree b) : ℕ) : ℝ) =
              ((Finsupp.weight W_L (m_s0.degree b) : ℕ) : ℝ) := by linarith
          have heq_nat : Finsupp.weight W_L (m_W.degree b) =
              Finsupp.weight W_L (m_s0.degree b) := by exact_mod_cast heq_r
          exact le_of_lt ((MonomialOrder.lex.weightRefinement_lt_iff_of_weight_eq W_L
            heq_nat).mpr hlex)
      · rw [m_s0.toSyn.injective heq_s0]
    · exact m_W.le_degree (m_s0.degree_mem_support hb0)
  have hGB_W : m_W.IsGroebnerBasis
      (B.toFinset : Set (MvPolynomial (Fin (k + 1 + n)) ℚ))
      (Ideal.span (S_sat.toFinset : Set (MvPolynomial (Fin (k + 1 + n)) ℚ))) := by
    rw [hS_sat_span, hB_toFinset]
    exact isGroebnerBasis_of_degree_eq m_s0 m_W hB_red.isGroebnerBasis hdeg_W
  refine ⟨W_L, B, isGBCert_of_isGroebnerBasis
    (fun b hb ↦ hB_red.ne_zero b (hB_toFinset ▸ List.mem_toFinset.mpr hb)) hGB_W,
    hB_zhom, ?_⟩
  intro s hs_lt b hbB β hβ
  have hb_set : b ∈ B_set := hB_toFinset ▸ List.mem_toFinset.mpr hbB
  have hb0 : b ≠ 0 := hB_red.ne_zero b hb_set
  let m_s := realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s) (e0ShiftWeight_nonneg k n s)
  have hdeg_ms : m_s.degree b = m_s0.degree b := by
    have hlt_mem : m_s.leadingTerm b ∈
        Ideal.span (m_s0.leadingTerm '' (I_sat : Set _)) := by
      rw [← hs_lt]
      exact Ideal.subset_span ⟨b, hB_red.isGroebnerBasis.subset hb_set, rfl⟩
    rw [hB_red.isGroebnerBasis.span_leadingTerm_image] at hlt_mem
    have hdiv : ∃ b' ∈ B_set, m_s0.degree b' ≤ m_s.degree b := by
      have hlc_ne : m_s.leadingCoeff b ≠ 0 := m_s.leadingCoeff_ne_zero_iff.mpr hb0
      have hsupp_lt : m_s.degree b ∈ (m_s.leadingTerm b).support := by
        rw [MonomialOrder.leadingTerm, MvPolynomial.support_monomial]; simp [hlc_ne]
      rw [Ideal.span, Submodule.mem_span_set] at hlt_mem
      obtain ⟨c, hT_sub, hsum⟩ := hlt_mem
      have hcoeff_ne : (Finsupp.sum c fun r a ↦ a * r).coeff (m_s.degree b) ≠ 0 := by
        rw [show (Finsupp.sum c fun r a ↦ a * r) = c.sum fun r a ↦ a • r from rfl, hsum]
        exact MvPolynomial.mem_support_iff.mp hsupp_lt
      rw [Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff_ne
      obtain ⟨r, hrT, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
      obtain ⟨b', hb', rfl⟩ := hT_sub hrT
      rw [MonomialOrder.leadingTerm, MvPolynomial.coeff_mul_monomial'] at hmul_ne
      split_ifs at hmul_ne with hle
      · exact ⟨b', hb', hle⟩
      · exact (hmul_ne rfl).elim
    obtain ⟨b', hb', hle⟩ := hdiv
    by_cases hbb' : b' = b
    · rw [hbb'] at hle
      have hle_s0 : m_s.degree b ≼[m_s0] m_s0.degree b :=
        m_s0.le_degree (m_s.degree_mem_support hb0)
      exact m_s0.toSyn.injective (le_antisymm hle_s0 (m_s0.toSyn_monotone hle))
    · exact (hB_red.not_degree_le b hb_set (m_s.degree b) (m_s.degree_mem_support hb0)
        b' hb' hbb' hle).elim
  rw [hdeg_W b hb_set, ← hdeg_ms]
  have hle_ms : β ≼[m_s] m_s.degree b := m_s.le_degree hβ
  rcases lt_or_eq_of_le hle_ms with hlt | heq
  · rw [realWeightOrder_lt_iff] at hlt
    rcases hlt with hlt_wt | ⟨heq_wt, _⟩
    · exact hlt_wt.le
    · exact heq_wt.le
  · rw [m_s.toSyn.injective heq]

/-- **Completeness of `IsE0BadCert`**: if for every shift `s : Fin n → ℝ`, the `k`-variable
`x₀ ↦ 1` reduction of `In_{e₀, s}(M)` contains no positive Laurent tuple, then a finite rational
certificate `IsE0BadCert` exists. -/
theorem isE0BadCert_of_e0_bad {k n : ℕ}
    (G_rat : List (Fin n → MvPolynomial (Fin (k + 1)) ℚ))
    (hbad : ∀ s : Fin n → ℝ,
      ¬ ∃ h ∈ evalX0OneSubmodule
          (shiftedInitialSubmodule (dirE0 k) s
            (AddMonoidAlgebra.laurentSpanOfList
              (G_rat.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)))),
        AddMonoidAlgebra.IsPosLaurentTuple h) :
    IsE0BadCert k n G_rat fun G_sub ↦
      ¬ ∃ h ∈ AddMonoidAlgebra.laurentSpanOfList
          (G_sub.map fun g i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i)),
        AddMonoidAlgebra.IsPosLaurentTuple h := by
  classical
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  let G_real := G_rat.map fun g i ↦ MvPolynomial.map φ (g i)
  -- Step 1: Take a reduced lexicographic Gröbner basis `G_sat` of the Rabinowitsch ideal over `ℚ`.
  let J_sat : Ideal (MvPolynomial (Fin (k + 1 + n + 1)) ℚ) :=
    Ideal.span ((e0SatElimGens G_rat).toFinset : Set _)
  obtain ⟨G_sat_set, hG_sat_red⟩ := MonomialOrder.lex.exists_isReducedGroebnerBasis J_sat
  let G_sat_fin : Finset (MvPolynomial (Fin (k + 1 + n + 1)) ℚ) := hG_sat_red.finite.toFinset
  let G_sat : List (MvPolynomial (Fin (k + 1 + n + 1)) ℚ) := G_sat_fin.toList
  have hG_sat_toFinset : (G_sat.toFinset : Set _) = G_sat_set := by
    ext g; simp [G_sat, G_sat_fin]
  have hG_sat_GB : MonomialOrder.lex.IsGroebnerBasis (G_sat.toFinset : Set _) J_sat :=
    hG_sat_toFinset.symm ▸ hG_sat_red.isGroebnerBasis
  have hG_sat_cert : IsGBCert MonomialOrder.lex (e0SatElimGens G_rat) G_sat :=
    isGBCert_of_isGroebnerBasis
      (fun b hb ↦ hG_sat_red.ne_zero b (hG_sat_toFinset ▸ List.mem_toFinset.mpr hb)) hG_sat_GB
  -- Extract `S_sat` from the elements of `G_sat` with no `X 0`.
  let proj0 : MvPolynomial (Fin (k + 1 + n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + 1 + n)) ℚ :=
    MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin (k + 1 + n)) ℚ) MvPolynomial.X)
  let G_sat0 := G_sat.filter fun g ↦ decide (∀ α ∈ g.support, α 0 = 0)
  let S_sat : List (MvPolynomial (Fin (k + 1 + n)) ℚ) := G_sat0.map proj0
  have hrename_proj0 : ∀ g : MvPolynomial (Fin (k + 1 + n + 1)) ℚ,
      (∀ α ∈ g.support, α 0 = 0) → MvPolynomial.rename Fin.succ (proj0 g) = g := by
    intro g hg0
    conv_rhs => rw [g.as_sum]
    conv_lhs => rw [g.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα0 := hg0 α hα
    have hproj_mon : proj0 (MvPolynomial.monomial α (g.coeff α)) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1 + n) ↦ α j.succ) (g.coeff α) := by
      simp only [proj0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ, Fin.cases_zero, hα0, pow_zero,
        one_mul]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp
    rw [hproj_mon, MvPolynomial.rename_monomial]
    refine congrArg (fun m ↦ MvPolynomial.monomial m (g.coeff α)) ?_
    ext idx
    cases idx using Fin.cases with
    | zero =>
      rw [hα0]
      exact Finsupp.mapDomain_of_notMem_range _ 0 fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj
    | succ j =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _)]; simp
  have hS_sub : ∀ p ∈ S_sat, MvPolynomial.rename Fin.succ p ∈ G_sat := by
    intro p hp
    obtain ⟨g, hg0, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hg, hα0⟩ := List.mem_filter.mp hg0
    rw [hrename_proj0 g (decide_eq_true_eq.mp hα0)]
    exact hg
  have hS_cov : ∀ g ∈ G_sat, (∀ α ∈ g.support, α 0 = 0) →
      ∃ p ∈ S_sat, MvPolynomial.rename Fin.succ p = g := by
    intro g hg hα0
    refine ⟨proj0 g, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hα0⟩, rfl⟩,
      hrename_proj0 g hα0⟩
  have hS_sat_span : Ideal.span (S_sat.toFinset : Set _) = e0SatIdeal G_rat := by
    have hGB_sat_Q' : MonomialOrder.lex.IsGroebnerBasis (G_sat.toFinset : Set _)
        (Ideal.span (Set.range fun r : Fin G_rat.length ↦
            MvPolynomial.rename Fin.succ (toZLinearFin (G_rat.get r))) ⊔
          Ideal.span {e0SatElimPoly k n (R := ℚ)}) := by
      rw [show J_sat = Ideal.span ((e0SatElimGens G_rat).toFinset : Set _) from rfl,
        e0SatElimGens_span_eq] at hG_sat_GB
      exact hG_sat_GB
    have helim := (hGB_sat_Q'.comap_rename_lex Fin.strictMono_succ
      (isUpperSet_range_finSucc (k + 1 + n))).ideal_eq_span
    rw [← e0SatIdeal_def] at helim
    rw [helim]
    congr 1; ext p
    simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
    constructor
    · exact hS_sub p
    · intro hp
      have h0 : ∀ α ∈ (MvPolynomial.rename Fin.succ p).support, α 0 = 0 :=
        fun α hα ↦ coeff_rename_succ_eq_zero p hα
      obtain ⟨p', hp', heq⟩ := hS_cov _ hp h0
      have : p' = p := MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) heq
      rwa [← this]
  -- Step 2: Finite Gröbner fan of `e0SatIdeal G_rat` over `realWeightOrder lex (e0ShiftWeight s)`.
  let I_sat := e0SatIdeal G_rat
  let ltOf : (Fin n → ℝ) → Ideal (MvPolynomial (Fin (k + 1 + n)) ℚ) := fun s ↦
    Ideal.span ((realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s)
      (e0ShiftWeight_nonneg k n s)).leadingTerm '' (I_sat : Set _))
  have hfin_lt : (Set.range ltOf).Finite := by
    refine (MonomialOrder.finite_range_span_leadingTerm (I := I_sat)).subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨realWeightOrder MonomialOrder.lex (e0ShiftWeight k n s)
      (e0ShiftWeight_nonneg k n s), rfl⟩
  let ltList : List (Ideal (MvPolynomial (Fin (k + 1 + n)) ℚ)) := hfin_lt.toFinset.toList
  have hcell_ex : ∀ L : { L // L ∈ Set.range ltOf },
      ∃ (W : Fin (k + 1 + n) → ℕ) (B : List (MvPolynomial (Fin (k + 1 + n)) ℚ)),
        IsGBCert (MonomialOrder.lex.weightRefinement W) S_sat B ∧
        (∀ b ∈ B, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e) ∧
        ∀ s : Fin n → ℝ, ltOf s = L.val →
          ∀ b ∈ B, ∀ β ∈ b.support,
            realWeight (e0ShiftWeight k n s) β ≤
              realWeight (e0ShiftWeight k n s)
                ((MonomialOrder.lex.weightRefinement W).degree b) := by
    rintro ⟨L, ⟨s₀, rfl⟩⟩
    exact exists_cell_of_ltOf G_rat S_sat hS_sat_span s₀
  let W_of : { L // L ∈ Set.range ltOf } → (Fin (k + 1 + n) → ℕ) := fun L ↦ (hcell_ex L).choose
  let B_of : { L // L ∈ Set.range ltOf } → List (MvPolynomial (Fin (k + 1 + n)) ℚ) :=
    fun L ↦ (hcell_ex L).choose_spec.choose
  have hGB_of : ∀ L : { L // L ∈ Set.range ltOf },
      IsGBCert (MonomialOrder.lex.weightRefinement (W_of L)) S_sat (B_of L) :=
    fun L ↦ (hcell_ex L).choose_spec.choose_spec.1
  have hzhom_of : ∀ L : { L // L ∈ Set.range ltOf },
      ∀ b ∈ B_of L, ∃ e : ℕ, ∀ β ∈ b.support, zDegFin k n β = e :=
    fun L ↦ (hcell_ex L).choose_spec.choose_spec.2.1
  have hcone_of : ∀ L : { L // L ∈ Set.range ltOf }, ∀ s : Fin n → ℝ, ltOf s = L.val →
      ∀ b ∈ B_of L, ∀ β ∈ b.support,
        realWeight (e0ShiftWeight k n s) β ≤
          realWeight (e0ShiftWeight k n s)
            ((MonomialOrder.lex.weightRefinement (W_of L)).degree b) :=
    fun L ↦ (hcell_ex L).choose_spec.choose_spec.2.2
  let fan : List ((Fin (k + 1 + n) → ℕ) × List (MvPolynomial (Fin (k + 1 + n)) ℚ)) :=
    ltList.attach.map fun ⟨L, hL⟩ ↦
      let hL' : L ∈ Set.range ltOf := hfin_lt.mem_toFinset.mp (Finset.mem_toList.mp hL)
      (W_of ⟨L, hL'⟩, B_of ⟨L, hL'⟩)
  -- Collect all affine hyperplanes arising from `fan`.
  let H : List ((Fin n → ℤ) × ℤ) :=
    fan.flatMap fun cell ↦
      let m_W := MonomialOrder.lex.weightRefinement cell.1
      cell.2.flatMap fun b ↦
        b.support.toList.map fun β ↦ diffHyperplane k n (m_W.degree b) β
  refine ⟨G_sat, S_sat, fan, H, hG_sat_cert, hS_sub, hS_cov, ?_, ?_⟩
  · intro cell hcell
    obtain ⟨⟨L, hL⟩, _, rfl⟩ := List.mem_map.mp hcell
    exact ⟨hGB_of _, hzhom_of _⟩
  · intro code hcode_lt
    by_cases hfeas : ∃ s : Fin n → ℝ, matchesSignCode n H code s
    · right
      obtain ⟨s, hmatches⟩ := hfeas
      have hmatches' := (matchesSignCode_def n H code s).mp hmatches
      have hL_mem : ltOf s ∈ ltList := Finset.mem_toList.mpr (hfin_lt.mem_toFinset.mpr ⟨s, rfl⟩)
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin fan.length,
          fan.get ℓ = (W_of ⟨ltOf s, ⟨s, rfl⟩⟩, B_of ⟨ltOf s, ⟨s, rfl⟩⟩) := by
        have hmem_fan : (W_of ⟨ltOf s, ⟨s, rfl⟩⟩, B_of ⟨ltOf s, ⟨s, rfl⟩⟩) ∈ fan := by
          simp only [fan, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨ltOf s, hL_mem, rfl⟩
        exact List.mem_iff_get.mp hmem_fan
      have hGB_cell : IsGBCert (MonomialOrder.lex.weightRefinement (fan.get ℓ).1)
          S_sat (fan.get ℓ).2 := hℓ ▸ hGB_of ⟨ltOf s, ⟨s, rfl⟩⟩
      have hcell_ne0 : ∀ b ∈ (fan.get ℓ).2, b ≠ 0 := ((isGBCert_def _ _ _).mp hGB_cell).1
      refine ⟨ℓ, ?_, ?_⟩
      · intro b hbB β hβ hne
        have hmem_H : diffHyperplane k n
            ((MonomialOrder.lex.weightRefinement (fan.get ℓ).1).degree b) β ∈ H := by
          simp only [H, List.mem_flatMap, List.mem_map, Finset.mem_toList]
          exact ⟨fan.get ℓ, List.get_mem _ _, b, hbB, β, hβ, rfl⟩
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem_H
        refine ⟨j, hj, ?_⟩
        intro h2
        have hpos := (hmatches' j).2.2 h2
        rw [hj] at hpos
        have hW_eq : (fan.get ℓ).1 = W_of ⟨ltOf s, ⟨s, rfl⟩⟩ := congr_arg Prod.fst hℓ
        have hB_eq : (fan.get ℓ).2 = B_of ⟨ltOf s, ⟨s, rfl⟩⟩ := congr_arg Prod.snd hℓ
        obtain ⟨e, he⟩ := hzhom_of ⟨ltOf s, ⟨s, rfl⟩⟩ b (hB_eq ▸ hbB)
        have hb0 : b ≠ 0 := hcell_ne0 b hbB
        have hz_eq : zDegFin k n ((MonomialOrder.lex.weightRefinement (fan.get ℓ).1).degree b) =
            zDegFin k n β := by
          rw [he _ ((MonomialOrder.lex.weightRefinement (fan.get ℓ).1).degree_mem_support hb0),
            he _ hβ]
        have hdiff := realWeight_e0ShiftWeight_sub k n s hz_eq
        have hle := hcone_of ⟨ltOf s, ⟨s, rfl⟩⟩ s rfl b (hB_eq ▸ hbB) β hβ
        rw [← hW_eq] at hle
        linarith
      · -- Show `laurentSpanOfList (cellSubGens)` is contained in `evalX0OneSubmodule (...)`,
        -- hence has no positive Laurent tuple by `hbad s`!
        let W := (fan.get ℓ).1
        let B := (fan.get ℓ).2
        let m_W := MonomialOrder.lex.weightRefinement W
        let Ws := e0ShiftWeight k n s
        have hS_sat_R : e0SatIdeal G_real =
            Ideal.span (MvPolynomial.map φ '' (S_sat.toFinset : Set _)) := by
          have hGB_sat_Q' := isGroebnerBasis_of_isGBCert hG_sat_cert
          rw [e0SatElimGens_span_eq] at hGB_sat_Q'
          have hGB_sat_R := hGB_sat_Q'.map hφ_inj
            (fun g _ hg0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 hg0)
          have hmap_elim :
              (Ideal.span (Set.range fun r : Fin G_rat.length ↦
                  MvPolynomial.rename Fin.succ (toZLinearFin (G_rat.get r))) ⊔
                Ideal.span {e0SatElimPoly k n (R := ℚ)}).map (MvPolynomial.map φ) =
              Ideal.span (Set.range fun r : Fin G_real.length ↦
                  MvPolynomial.rename Fin.succ (toZLinearFin (G_real.get r))) ⊔
                Ideal.span {e0SatElimPoly k n (R := ℝ)} := by
            rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span]
            congr 1
            · congr 1; ext x
              simp only [Set.mem_image, Set.mem_range, G_real]
              constructor
              · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
                refine ⟨r.cast (List.length_map _).symm, ?_⟩
                simp [MvPolynomial.map_rename, map_toZLinearFin]
              · rintro ⟨r, rfl⟩
                refine ⟨_, ⟨r.cast (List.length_map _), rfl⟩, ?_⟩
                simp [MvPolynomial.map_rename, map_toZLinearFin]
            · congr 1; ext x
              simp [map_e0SatElimPoly]
          rw [hmap_elim] at hGB_sat_R
          have helim := (hGB_sat_R.comap_rename_lex Fin.strictMono_succ
            (isUpperSet_range_finSucc (k + 1 + n))).ideal_eq_span
          rw [← e0SatIdeal_def] at helim
          rw [helim]; congr 1; ext q
          simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
          constructor
          · rintro ⟨g, hg, hEq⟩
            have h0 : ∀ α ∈ g.support, α 0 = 0 := by
              intro α hα
              have hα' : α ∈ (MvPolynomial.rename Fin.succ q).support := by
                rw [← hEq, MvPolynomial.support_map_of_injective _ hφ_inj]; exact hα
              exact coeff_rename_succ_eq_zero q hα'
            obtain ⟨p, hp, rfl⟩ := hS_cov g hg h0
            refine ⟨p, hp, ?_⟩
            apply MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
            rw [← hEq, MvPolynomial.map_rename]
          · rintro ⟨p, hp, rfl⟩
            exact ⟨MvPolynomial.rename Fin.succ p, hS_sub p hp, MvPolynomial.map_rename _ _ _⟩
        have hsub_in : AddMonoidAlgebra.laurentSpanOfList
            ((cellSubGens k n H code W B).map fun g i ↦ MvPolynomial.map φ (g i)) ≤
            evalX0OneSubmodule
              (shiftedInitialSubmodule (dirE0 k) s
                (AddMonoidAlgebra.laurentSpanOfList G_real)) := by
          intro h hh
          rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum] at hh
          obtain ⟨c, rfl⟩ := hh
          refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
          have hmem_gen := List.get_mem
            ((cellSubGens k n H code W B).map fun g i ↦ MvPolynomial.map φ (g i)) r
          simp only [cellSubGens, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem_gen
          obtain ⟨_, ⟨b, ⟨hbB, hbz1⟩, rfl⟩, heq_r⟩ := hmem_gen
          have hface : MvPolynomial.map φ (facePoly k n H code (m_W.degree b) b) =
              realWeightInitialForm Ws (MvPolynomial.map φ b) := by
            have hb0 : b ≠ 0 := hcell_ne0 b hbB
            have hdeg_wt : realWeightDeg Ws (MvPolynomial.map φ b) =
                realWeight Ws (m_W.degree b) := by
              refine realWeightDeg_eq_of_le_of_exists Ws (fun β hβ ↦ ?_) ⟨m_W.degree b, ?_, rfl⟩
              · rw [MvPolynomial.support_map_of_injective b hφ_inj] at hβ
                have hW_eq : W = W_of ⟨ltOf s, ⟨s, rfl⟩⟩ := congr_arg Prod.fst hℓ
                have hB_eq : B = B_of ⟨ltOf s, ⟨s, rfl⟩⟩ := congr_arg Prod.snd hℓ
                have hle := hcone_of ⟨ltOf s, ⟨s, rfl⟩⟩ s rfl b (hB_eq ▸ hbB) β hβ
                rwa [← hW_eq] at hle
              · rw [MvPolynomial.support_map_of_injective b hφ_inj]
                exact m_W.degree_mem_support hb0
            ext β
            rw [MvPolynomial.coeff_map, coeff_facePoly, coeff_realWeightInitialForm, hdeg_wt,
              MvPolynomial.coeff_map]
            by_cases hβ : β ∈ b.support
            · have hz_eq : zDegFin k n (m_W.degree b) = zDegFin k n β := by
                rw [hbz1 _ (m_W.degree_mem_support hb0), hbz1 _ hβ]
              have hdiff := realWeight_e0ShiftWeight_sub k n s hz_eq
              have hiff : (β = m_W.degree b ∨ ∃ j : Fin H.length,
                  H.get j = diffHyperplane k n (m_W.degree b) β ∧ signCode code j.val = 1) ↔
                  realWeight Ws β = realWeight Ws (m_W.degree b) := by
                constructor
                · rintro (rfl | ⟨j, hjH, hj1⟩)
                  · rfl
                  · rw [← hjH] at hdiff; linarith [(hmatches' j).2.1 hj1]
                · intro heq_wt
                  right
                  have hmem_H : diffHyperplane k n (m_W.degree b) β ∈ H := by
                    simp only [H, List.mem_flatMap, List.mem_map, Finset.mem_toList]
                    exact ⟨fan.get ℓ, List.get_mem _ _, b, hbB, β, hβ, rfl⟩
                  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem_H
                  refine ⟨j, hj, ?_⟩
                  have hlt3 : signCode code j.val < 3 := signCode_lt_three code j.val
                  rw [← hj] at hdiff
                  by_contra hne1
                  by_cases h0 : signCode code j.val = 0
                  · linarith [(hmatches' j).1 h0]
                  · linarith [(hmatches' j).2.2 (by omega)]
              by_cases hc : realWeight Ws β = realWeight Ws (m_W.degree b)
              · have hc' := hiff.mpr hc
                simp only [hc', hc, ↓reduceIte]
              · have hc' := mt hiff.mp hc
                simp only [hc', hc, ↓reduceIte, map_zero]
            · have h0 : b.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
              simp [h0]
          rw [mem_evalX0OneSubmodule_iff]
          refine ⟨tupleShiftedInitialForm (dirE0 k) s
              (polyToLaurentTuple (fromZLinearFin (MvPolynomial.map φ b))), ?_, ?_⟩
          · rw [shiftedInitialSubmodule_def]
            refine Submodule.subset_span
              ⟨polyToLaurentTuple (fromZLinearFin (MvPolynomial.map φ b)), ?_, rfl⟩
            rw [SetLike.mem_coe, ← mem_e0SatIdeal_real_iff_laurent]
            have hmb_hom : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
                (MvPolynomial.map φ b) 1 := by
              intro α hα
              have h1 := MvPolynomial.mem_support_iff.mpr hα
              rw [MvPolynomial.support_map_of_injective _ hφ_inj] at h1
              rw [← zDegFin_def]; exact hbz1 α h1
            rw [toZLinearFin_fromZLinearFin hmb_hom, hS_sat_R]
            have hb_in_S : b ∈ Ideal.span (S_sat.toFinset : Set _) :=
              (isGroebnerBasis_of_isGBCert hGB_cell).subset
                (List.mem_toFinset.mpr hbB)
            rw [← Ideal.map_span]
            exact Ideal.mem_map_of_mem _ hb_in_S
          · funext i
            have heq_ri := congr_fun heq_r i
            dsimp only [cellSubGens]
            rw [← heq_ri, ← polyToLaurentTuple_fromZLinearFin_initialForm s (fun β hβ ↦ by
              rw [MvPolynomial.support_map_of_injective _ hφ_inj] at hβ; exact hbz1 β hβ)]
            simp only [polyToLaurentTuple_apply, map_evalX0OnePoly, map_fromZLinearFin]
            rw [hface, ← polyToLaurent_eq_toLaurentHom]
            exact polyToLaurent_evalX0OnePoly _
        rintro ⟨h, hh, hpos⟩
        exact hbad s ⟨h, hsub_in hh, hpos⟩
    · exact Or.inl (exists_isAffineMotzkinWitness_of_not_matches hfeas)

end E0BadCert

end PaperLib
