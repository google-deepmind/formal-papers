/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Duality

/-!
# Coordinate Dot-Product Functionals and Dual Norm Isometry

Continuous linear functionals induced by coordinate identifications `e : E ≃ₗ[ℝ] (d → ℝ)` on
arbitrary finite-dimensional real normed spaces `E`, together with the isometric dual-norm
identification `(PiLp p (fun _ : d ↦ ℝ))^* ≅ PiLp q (fun _ : d ↦ ℝ)` for conjugate exponents
`[p.HolderConjugate q]`:

1. **General finite-dimensional coordinate functionals**: `Optimization.coordDotFunctional` with
   surjectivity onto `StrongDual ℝ E` (`eq_coordDotFunctional`), linearity in coefficient vectors,
   and automatic `SecondCountableTopology E` from finite dimensionality.
2. **Isometric dual norm formula on `PiLp p`**: `Optimization.piLpDotFunctional`,
   `eq_piLpDotFunctional`, `norm_piLpDotFunctional_eq` (`‖piLpDotFunctional p a‖ =
   ‖WithLp.toLp q a‖` across `p = 1`, `p = ∞`, and `1 < p < ∞`), and
   `exists_vec_eq_and_norm_strongDual_eq`.

## Main declarations

- `Optimization.coordDotFunctional`, `Optimization.coordDotFunctional_def`,
  `Optimization.coordDotFunctional_apply`, `Optimization.coordDotFunctional_neg_eq`,
  `Optimization.coordDotFunctional_sub_eq`, `Optimization.eq_coordDotFunctional`.
- `Optimization.piLpDotFunctional`, `Optimization.piLpDotFunctional_def`,
  `Optimization.piLpDotFunctional_apply`, `Optimization.piLpDotFunctional_sub_eq`,
  `Optimization.eq_piLpDotFunctional`, `Optimization.norm_piLpDotFunctional_eq`,
  `Optimization.exists_vec_eq_and_norm_strongDual_eq`.

## References

* Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler,
  *Hedging against Black Swans in Day-Ahead Energy Markets*, arXiv:2510.14328 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Optimization

/-! ### 1. Coordinate dot-product functionals on general finite-dimensional normed spaces -/

section CoordDualNorm

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear functional `v ↦ a ⬝ᵥ e v` on a finite-dimensional normed space `E` equipped
with a coordinate isomorphism `e : E ≃ₗ[ℝ] (d → ℝ)`. Its operator norm `‖coordDotFunctional e a‖`
is the dual norm `‖a‖_*` of `a` induced by `‖·‖` on `E`. -/
def coordDotFunctional (e : E ≃ₗ[ℝ] (d → ℝ)) (a : d → ℝ) : StrongDual ℝ E :=
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ dotProduct a (e v)
      map_add' := fun x y ↦ by simp [map_add, dotProduct_add]
      map_smul' := fun c x ↦ by simp [map_smul, dotProduct_smul, smul_eq_mul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Definitional unfolding of `Optimization.coordDotFunctional`. -/
theorem coordDotFunctional_def (e : E ≃ₗ[ℝ] (d → ℝ)) (a : d → ℝ) (v : E) :
    coordDotFunctional e a v = dotProduct a (e v) :=
  rfl

/-- Evaluation of `Optimization.coordDotFunctional`. -/
@[simp, grind =]
theorem coordDotFunctional_apply (e : E ≃ₗ[ℝ] (d → ℝ)) (a : d → ℝ) (v : E) :
    coordDotFunctional e a v = dotProduct a (e v) :=
  rfl

/-- Negating the coefficient vector negates `Optimization.coordDotFunctional`. -/
theorem coordDotFunctional_neg_eq (e : E ≃ₗ[ℝ] (d → ℝ)) (a : d → ℝ) :
    coordDotFunctional e (-a) = -coordDotFunctional e a := by
  ext v
  simp [neg_dotProduct]

/-- Subtracting two coefficient vectors subtracts the corresponding
`Optimization.coordDotFunctional`s. -/
theorem coordDotFunctional_sub_eq (e : E ≃ₗ[ℝ] (d → ℝ)) (a b : d → ℝ) :
    coordDotFunctional e a - coordDotFunctional e b = coordDotFunctional e (a - b) := by
  ext v
  simp [sub_dotProduct]

/-- Every `ψ : StrongDual ℝ E` on a finite-dimensional normed space identified via
`e : E ≃ₗ[ℝ] (d → ℝ)` is represented by `Optimization.coordDotFunctional e a` with
`a i = ψ (e.symm (Pi.single i 1))`. -/
theorem eq_coordDotFunctional (e : E ≃ₗ[ℝ] (d → ℝ)) (ψ : StrongDual ℝ E) :
    ∃ a : d → ℝ, ψ = coordDotFunctional e a := by
  classical
  refine ⟨fun i ↦ ψ (e.symm (Pi.single i 1)), ?_⟩
  ext x
  have hx : e x = ∑ i : d, (e x i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hxE : x = ∑ i : d, (e x i) • e.symm (Pi.single i (1 : ℝ)) := by
    apply e.injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact hx
  nth_rw 1 [hxE]
  simp only [map_sum, map_smul, smul_eq_mul, coordDotFunctional_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end CoordDualNorm

/-! ### 2. Continuous linear functionals and isometric dual norms on `PiLp p` -/

section PiLpDualNorm

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq r <;> simp [h]

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain h | rfl | h := lt_trichotomy r 0
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma abs_sign_eq_one {r : ℝ} (hr : r ≠ 0) : |Real.sign r| = 1 := by
  obtain h | h := lt_or_gt_of_ne hr
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

variable {d : Type*} [Fintype d]

/-- The continuous linear functional `x ↦ a ⬝ᵥ WithLp.ofLp x` on `PiLp p (fun _ : d ↦ ℝ)`. -/
def piLpDotFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : d → ℝ) :
    StrongDual ℝ (PiLp p (fun _ : d ↦ ℝ)) :=
  coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) a

/-- Definitional unfolding of `Optimization.piLpDotFunctional`. -/
theorem piLpDotFunctional_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : d → ℝ)
    (x : PiLp p (fun _ : d ↦ ℝ)) :
    piLpDotFunctional p a x = dotProduct a (WithLp.ofLp x) :=
  rfl

/-- Evaluation of `Optimization.piLpDotFunctional`. -/
@[simp, grind =]
theorem piLpDotFunctional_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : d → ℝ)
    (x : PiLp p (fun _ : d ↦ ℝ)) :
    piLpDotFunctional p a x = dotProduct a (WithLp.ofLp x) :=
  rfl

/-- Subtracting two dot-product functionals subtracts their coefficient vectors. -/
theorem piLpDotFunctional_sub_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : d → ℝ) :
    piLpDotFunctional p a - piLpDotFunctional p b = piLpDotFunctional p (a - b) :=
  coordDotFunctional_sub_eq (WithLp.linearEquiv p ℝ (d → ℝ)) a b

/-- Every `ψ : StrongDual ℝ (PiLp p (fun _ : d ↦ ℝ))` is represented by
`Optimization.piLpDotFunctional p a` with `a i = ψ (PiLp.single p i 1)`. -/
theorem eq_piLpDotFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ψ : StrongDual ℝ (PiLp p (fun _ : d ↦ ℝ))) :
    ∃ a : d → ℝ, ψ = piLpDotFunctional p a :=
  eq_coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) ψ

/-- **Isometric dual norm formula**: for conjugate exponents `[p.HolderConjugate q]`,
`‖Optimization.piLpDotFunctional p a‖ = ‖WithLp.toLp q a‖`. -/
theorem norm_piLpDotFunctional_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (a : d → ℝ) :
    ‖piLpDotFunctional p a‖ = ‖WithLp.toLp q a‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (PiLp.norm_nonneg' _) fun x ↦ ?_
    rw [Real.norm_eq_abs, piLpDotFunctional_apply, dotProduct_comm]
    calc
      |WithLp.ofLp x ⬝ᵥ a|
          ≤ ‖WithLp.toLp p (WithLp.ofLp x)‖ * ‖WithLp.toLp q a‖ :=
            ChanceConstrained.abs_dotProduct_le_piLp_norm_mul p q (WithLp.ofLp x) a
      _ = ‖WithLp.toLp q a‖ * ‖x‖ := by
            rw [WithLp.toLp_ofLp, mul_comm]
  · by_cases ha : a = 0
    · subst ha
      simp
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
      by_cases hd : Nonempty d
      · classical
        obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ |a i|)
          (Finset.univ_nonempty_iff.mpr hd)
        have htop : ‖WithLp.toLp ⊤ a‖ = |a i₀| := by
          simp only [PiLp.norm_eq_ciSup, Real.norm_eq_abs]
          exact le_antisymm (ciSup_le fun j ↦ hi₀ j (Finset.mem_univ j))
            (le_ciSup (Finite.bddAbove_range (fun j ↦ |a j|)) i₀)
        let u : PiLp 1 (fun _ : d ↦ ℝ) := PiLp.single 1 i₀ (Real.sign (a i₀))
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [PiLp.norm_single, Real.norm_eq_abs]
          exact abs_sign_le_one _
        have hval : piLpDotFunctional 1 a u = |a i₀| := by
          rw [piLpDotFunctional_apply, dotProduct, Finset.sum_eq_single i₀]
          · have hu : WithLp.ofLp u i₀ = Real.sign (a i₀) := by simp [u]
            rw [hu, mul_comm, sign_mul_self]
          · intro j _ hj
            simp [u, hj]
          · intro hi₀_not
            exact (hi₀_not (Finset.mem_univ i₀)).elim
        have hle := (le_abs_self (piLpDotFunctional 1 a u)).trans
          (by simpa [Real.norm_eq_abs] using (piLpDotFunctional 1 a).le_opNorm u)
        rw [htop, ← hval]
        exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hu_norm)
      · have : IsEmpty d := not_nonempty_iff.mp hd
        simp [PiLp.norm_eq_ciSup]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
      let u : PiLp ⊤ (fun _ : d ↦ ℝ) := WithLp.toLp ⊤ (fun i ↦ Real.sign (a i))
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        exact abs_sign_le_one _
      have hval : piLpDotFunctional ⊤ a u = ‖WithLp.toLp 1 a‖ := by
        rw [piLpDotFunctional_apply, dotProduct, PiLp.norm_eq_of_L1]
        simp only [u, Real.norm_eq_abs]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, sign_mul_self]
      have hle := (le_abs_self (piLpDotFunctional ⊤ a u)).trans
        (by simpa [Real.norm_eq_abs] using (piLpDotFunctional ⊤ a).le_opNorm u)
      rw [← hval]
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hu_norm)
    · have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
      have hpqR : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      have hp_pos : 0 < p.toReal := hpqR.pos
      have hq_pos : 0 < q.toReal := hpqR.symm.pos
      have hq1_pos : 0 < q.toReal - 1 := hpqR.symm.sub_one_pos
      let M : ℝ := ‖WithLp.toLp q a‖
      have hM_pos : 0 < M := by
        dsimp [M]
        rw [norm_pos_iff]
        intro hz
        apply ha
        ext i
        simpa using congrFun (congrArg WithLp.ofLp hz) i
      let u : PiLp p (fun _ : d ↦ ℝ) :=
        WithLp.toLp p (fun i ↦ Real.sign (a i) * |a i| ^ (q.toReal - 1))
      have hu_term : ∀ i : d, |Real.sign (a i) * |a i| ^ (q.toReal - 1)| ^ p.toReal =
          |a i| ^ q.toReal := fun i ↦ by
        by_cases hai : a i = 0
        · simp [hai, hq1_pos.ne', hp_pos.ne', hq_pos.ne']
        · rw [abs_mul, abs_sign_eq_one hai, one_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
            hpqR.symm.sub_one_mul_conj]
      have hsum_eq : ∑ i : d, |a i| ^ q.toReal = M ^ q.toReal := by
        dsimp [M]
        rw [PiLp.norm_eq_sum hq_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        simp [Real.norm_eq_abs]
      have hu_norm : ‖u‖ = M ^ (q.toReal - 1) := by
        rw [PiLp.norm_eq_sum hp_pos]
        simp only [u, Real.norm_eq_abs, hu_term, hsum_eq]
        rw [← Real.rpow_mul hM_pos.le, one_div]
        congr 1
        rw [mul_comm]
        have hsub : 1 - q.toReal⁻¹ = p.toReal⁻¹ := by linarith [hpqR.inv_add_inv_eq_one]
        rw [← hsub, sub_mul, one_mul, inv_mul_cancel₀ hq_pos.ne']
      have hval : piLpDotFunctional p a u = M ^ q.toReal := by
        rw [piLpDotFunctional_apply, dotProduct, ← hsum_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hai : a i = 0
        · simp [u, hai, hq_pos.ne']
        · have hmul : a i * (Real.sign (a i) * |a i| ^ (q.toReal - 1)) =
              |a i| * |a i| ^ (q.toReal - 1) := by
            rw [← mul_assoc, mul_comm (a i) (Real.sign (a i)), sign_mul_self]
          rw [show WithLp.ofLp u i = Real.sign (a i) * |a i| ^ (q.toReal - 1) from rfl, hmul]
          nth_rw 1 [← Real.rpow_one |a i|]
          rw [← Real.rpow_add (abs_pos.mpr hai), add_sub_cancel]
      have hle : M ^ q.toReal ≤ ‖piLpDotFunctional p a‖ * M ^ (q.toReal - 1) := by
        rw [← hval, ← hu_norm]
        exact (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using (piLpDotFunctional p a).le_opNorm u)
      have hpow_split : M ^ q.toReal = M * M ^ (q.toReal - 1) := by
        nth_rw 2 [← Real.rpow_one M]
        rw [← Real.rpow_add hM_pos, add_sub_cancel]
      rw [hpow_split] at hle
      exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hM_pos _)

/-- Combined representation and isometric dual norm identity for any `ψ : StrongDual ℝ (PiLp p)`.
-/
theorem exists_vec_eq_and_norm_strongDual_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (ψ : StrongDual ℝ (PiLp p (fun _ : d ↦ ℝ))) :
    ∃ a : d → ℝ, ψ = piLpDotFunctional p a ∧ ‖ψ‖ = ‖WithLp.toLp q a‖ := by
  obtain ⟨a, rfl⟩ := eq_piLpDotFunctional p ψ
  exact ⟨a, rfl, norm_piLpDotFunctional_eq a⟩

end PiLpDualNorm

end Optimization
