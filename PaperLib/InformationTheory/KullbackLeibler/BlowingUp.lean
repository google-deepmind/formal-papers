module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hamming Thickenings, Marton's Blowing-Up Lemma, and Volume Chernoff Bounds

Hamming thickenings (`hammingThickening`), Marton's Hamming transportation-information inequality
and blowing-up lemma (`marton_blowing_up`, `marton_blowing_up_sqrt`), product expansion upper
bounds (`pi_hammingThickening_le`, `pi_hammingThickening_le_of_support`), the binary-entropy
Chernoff bound on Hamming ball volumes (`hammingBallVolume_le_pow_mul_exp_binEntropy`), and a
joint non-vacuity witness on `Bool`.

## Main declarations

* `InformationTheory.hammingThickening`, `InformationTheory.hammingThickening_def`,
  `InformationTheory.mem_hammingThickening_iff`, `InformationTheory.subset_hammingThickening`,
  `InformationTheory.hammingThickening_mono`, `InformationTheory.hammingThickening_empty`,
  `InformationTheory.hammingThickening_zero`, `InformationTheory.hammingThickening_singleton`,
  `InformationTheory.hammingThickening_hammingThickening_subset`.
* `InformationTheory.exists_pmf_coupling_sum_hammingDist_le`,
  `InformationTheory.marton_blowing_up_succ`, `InformationTheory.marton_blowing_up`,
  `InformationTheory.marton_blowing_up_sqrt`.
* `InformationTheory.pi_hammingThickening_le_of_support`,
  `InformationTheory.pi_hammingThickening_le_of_ratio`,
  `InformationTheory.pi_hammingThickening_le`.
* `InformationTheory.sum_choose_le_exp_binEntropy`,
  `InformationTheory.hammingBallVolume_le_pow_mul_exp_binEntropy`.
* `InformationTheory.exists_bool_blowing_up_witness`.

## References

* Abdelaziz Bounhar, Mireille Sarkiss, Michèle Wigger, *Distributed Detection under Stringent
  Resource Constraints*, arXiv:2601.07989 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Hamming thickenings -/

section HammingThickening

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The $\ell$-Hamming thickening (or $\ell$-blowup) of a finite set $A \subseteq \alpha^\iota$,
defined as the union $\bigcup_{x \in A} B_{\mathrm{H}}(x, \ell)$ of closed Hamming balls of
radius $\ell$ centered at points of $A$. -/
def hammingThickening (A : Finset (ι → α)) (ℓ : ℕ) : Finset (ι → α) :=
  A.biUnion fun x ↦ TauCeti.hammingBall x ℓ

/-- Definitional expansion of `InformationTheory.hammingThickening`. -/
theorem hammingThickening_def (A : Finset (ι → α)) (ℓ : ℕ) :
    hammingThickening A ℓ = A.biUnion fun x ↦ TauCeti.hammingBall x ℓ := by rfl

/-- Membership characterization of `InformationTheory.hammingThickening`: `y` lies in
`hammingThickening A ℓ` if and only if some `x ∈ A` satisfies `hammingDist x y ≤ ℓ`. -/
@[simp, grind =]
theorem mem_hammingThickening_iff {A : Finset (ι → α)} {ℓ : ℕ} {y : ι → α} :
    y ∈ hammingThickening A ℓ ↔ ∃ x ∈ A, hammingDist x y ≤ ℓ := by simp [hammingThickening_def]

/-- Every set is contained in its $\ell$-Hamming thickening for every $\ell \in \mathbb{N}$. -/
theorem subset_hammingThickening (A : Finset (ι → α)) (ℓ : ℕ) :
    A ⊆ hammingThickening A ℓ := fun x hx ↦ mem_hammingThickening_iff.mpr ⟨x, hx, by simp⟩

/-- Monotonicity of `hammingThickening` in both the base set and the radius. -/
theorem hammingThickening_mono {A₁ A₂ : Finset (ι → α)} {ℓ₁ ℓ₂ : ℕ}
    (hA : A₁ ⊆ A₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    hammingThickening A₁ ℓ₁ ⊆ hammingThickening A₂ ℓ₂ := fun _ hy ↦ by
  obtain ⟨x, hx, hxy⟩ := mem_hammingThickening_iff.mp hy
  exact mem_hammingThickening_iff.mpr ⟨x, hA hx, hxy.trans hℓ⟩

/-- The Hamming thickening of the empty set is empty. -/
@[simp]
theorem hammingThickening_empty (ℓ : ℕ) :
    hammingThickening (∅ : Finset (ι → α)) ℓ = ∅ := by ext y; simp

/-- The $0$-Hamming thickening of `A` equals `A`. -/
@[simp]
theorem hammingThickening_zero (A : Finset (ι → α)) :
    hammingThickening A 0 = A := by ext y; simp

/-- The $\ell$-Hamming thickening of a singleton `{x}` is `TauCeti.hammingBall x ℓ`. -/
@[simp]
theorem hammingThickening_singleton (x : ι → α) (ℓ : ℕ) :
    hammingThickening {x} ℓ = TauCeti.hammingBall x ℓ := by ext y; simp

/-- Iterated Hamming thickenings satisfy `(A_{ℓ₁})_{ℓ₂} ⊆ A_{ℓ₁ + ℓ₂}`. -/
theorem hammingThickening_hammingThickening_subset (A : Finset (ι → α)) (ℓ₁ ℓ₂ : ℕ) :
    hammingThickening (hammingThickening A ℓ₁) ℓ₂ ⊆ hammingThickening A (ℓ₁ + ℓ₂) := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := mem_hammingThickening_iff.mp hz
  obtain ⟨x, hx, hxy⟩ := mem_hammingThickening_iff.mp hy
  exact mem_hammingThickening_iff.mpr
    ⟨x, hx, (hammingDist_triangle x y z).trans (Nat.add_le_add hxy hyz)⟩

end HammingThickening

/-! ### Finite maximal coupling, KL chain rule, and Marton's blowing-up lemma -/

section MartonBlowingUp

private lemma single_pmf_maximal_coupling {α : Type*} [Fintype α] [DecidableEq α]
    (q p : PMF α) (hqp : ∀ a, p a = 0 → q a = 0) :
    ∃ coup : PMF (α × α), coup.map Prod.fst = q ∧ coup.map Prod.snd = p ∧
      ∑ z : α × α, (coup z).toReal * (if z.1 ≠ z.2 then (1 : ℝ) else 0) ≤
        √((1 / 2 : ℝ) * discreteKLDiv (fun a ↦ (q a).toReal) (fun a ↦ (p a).toReal)) := by
  let _ : MeasurableSpace α := ⊤
  have hms : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hmeq : MeasurableEq α := ⟨by
    rw [show Set.diagonal α = ⋃ a : α, ({a} : Set α) ×ˢ ({a} : Set α) by
      ext ⟨x, y⟩; simp [eq_comm]]
    exact MeasurableSet.iUnion fun a ↦
      (measurableSet_singleton a).prod (measurableSet_singleton a)⟩
  let μ : Measure α := q.toMeasure; let ν : Measure α := p.toMeasure
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hnull : ∀ a ∈ s, q a = 0 := fun a ha ↦ hqp a <| by
      simpa [ν] using measure_mono_null (Set.singleton_subset_iff.mpr ha) hs
    rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun a _ ↦ by by_cases ha : a ∈ s <;> simp [ha, hnull]
  have hkl : klDiv μ ν =
      ENNReal.ofReal (discreteKLDiv (fun a ↦ (q a).toReal) (fun a ↦ (p a).toReal)) := by
    rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
      integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite,
      probReal_univ, probReal_univ, add_sub_cancel_right, discreteKLDiv_def]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hμa : μ.real {a} = (q a).toReal := by simp [μ, Measure.real]
    have hνa : ν.real {a} = (p a).toReal := by simp [ν, Measure.real]
    by_cases hqa : (q a).toReal = 0
    · simp [hμa, hqa]
    · have hqa0 : q a ≠ 0 := fun h0 ↦ hqa (by simp [h0])
      have hν0 : ν {a} ≠ 0 := by simpa [ν] using mt (hqp a) hqa0
      rw [ite_eq_right hqa, smul_eq_mul,
        Measure.llr_eq_log_real_div_real_singleton μ ν a hν0 (measure_ne_top ν {a}), hμa, hνa]
  have hkl_nn : 0 ≤ discreteKLDiv (fun a ↦ (q a).toReal) (fun a ↦ (p a).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      q.sum_toReal_eq_one p.sum_toReal_eq_one fun a ha ↦ by
        simp [hqp a ((ENNReal.toReal_eq_zero_iff _).mp ha |>.resolve_right (p.apply_ne_top a))]
  have hpinsker : probTvDist μ ν ≤
      √((1 / 2 : ℝ) * discreteKLDiv (fun a ↦ (q a).toReal) (fun a ↦ (p a).toReal)) := by
    have h := probTvDist_le_sqrt_half_klDiv (by rw [hkl]; exact ENNReal.ofReal_ne_top)
    rw [hkl, ENNReal.toReal_ofReal hkl_nn] at h; simpa [div_eq_inv_mul, mul_comm] using h
  let ρ : Measure (α × α) := ProbabilityTheory.dobrushinCoupling μ ν
  have hρ_coup : TauCeti.IsCoupling ρ μ ν :=
    ProbabilityTheory.isCoupling_dobrushinCoupling (by simp)
  have hρ_prob : IsProbabilityMeasure ρ := hρ_coup.isProbabilityMeasure
  have hρ_tv : ρ.real (Set.diagonal α)ᶜ = probTvDist μ ν := by
    rw [probTvDist_def]
    linarith [ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal (μ := μ) (ν := ν)
      (by simp)]
  have hmeas_prod : MeasurableSingletonClass (α × α) := ⟨fun ⟨a, b⟩ ↦
    Set.singleton_prod_singleton ▸ (measurableSet_singleton a).prod (measurableSet_singleton b)⟩
  let coup : PMF (α × α) :=
    PMF.ofFintype (fun z : α × α ↦ ρ {z}) (by rw [sum_measure_singleton]; simp)
  refine ⟨coup, ?_, ?_, ?_⟩
  · ext a; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · have hρ_fst : ρ ({a} ×ˢ Set.univ) = ∑ b : α, ρ {(a, b)} := by
        rw [show ({a} ×ˢ Set.univ : Set (α × α)) =
            ((Finset.univ.image fun b : α ↦ (a, b) : Finset (α × α)) : Set (α × α)) by
            ext ⟨x, y⟩; simp [eq_comm], ← sum_measure_singleton,
          Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
      simp only [coup, ↓reduceIte, PMF.ofFintype_apply]
      rw [← hρ_fst, hρ_coup.measure_prod_univ (measurableSet_singleton a)]; simp [μ]
    · exact fun a' _ ha' ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right (Ne.symm ha')
    · simp
  · ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single b]
    · have hρ_snd : ρ (Set.univ ×ˢ {b}) = ∑ a : α, ρ {(a, b)} := by
        rw [show (Set.univ ×ˢ {b} : Set (α × α)) =
            ((Finset.univ.image fun a : α ↦ (a, b) : Finset (α × α)) : Set (α × α)) by
            ext ⟨x, y⟩; simp [eq_comm], ← sum_measure_singleton,
          Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
      simp only [coup, ↓reduceIte, PMF.ofFintype_apply]
      rw [← hρ_snd, hρ_coup.measure_univ_prod (measurableSet_singleton b)]; simp [ν]
    · exact fun b' _ hb' ↦ Finset.sum_eq_zero fun a _ ↦ ite_eq_right (Ne.symm hb')
    · simp
  · have hterm : ∀ z : α × α, (coup z).toReal * (if z.1 ≠ z.2 then (1 : ℝ) else 0) =
        if z.1 ≠ z.2 then (ρ {z}).toReal else 0 := fun z ↦ by
      by_cases h : z.1 ≠ z.2 <;> simp [coup, h]
    simp_rw [hterm, ← Finset.sum_filter, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
      sum_measure_singleton, ← show (Set.diagonal α)ᶜ =
        ((Finset.univ.filter (fun z : α × α ↦ z.1 ≠ z.2) : Finset (α × α)) : Set (α × α)) by
        ext ⟨x, y⟩; simp]
    exact hρ_tv.le.trans hpinsker

private lemma hammingDist_cons {α : Type*} {n : ℕ} [DecidableEq α] (x y : Fin (n + 1) → α) :
    hammingDist x y = (if x 0 ≠ y 0 then 1 else 0) +
      hammingDist (fun j : Fin n ↦ x j.succ) (fun j : Fin n ↦ y j.succ) := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ]

private lemma pmf_pi_cons {α : Type*} {n : ℕ} (P : Fin (n + 1) → PMF α) (x : Fin (n + 1) → α) :
    PMF.pi P x = P 0 (x 0) * PMF.pi (fun j : Fin n ↦ P j.succ) (fun j : Fin n ↦ x j.succ) := by
  rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]

private lemma sum_fin_succ {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    {f : (Fin (n + 1) → α) → M} :
    ∑ x : Fin (n + 1) → α, f x = ∑ a : α, ∑ x' : Fin n → α, f (Fin.cons a x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]; rfl

private lemma headPMF_apply {α : Type*} [Fintype α] {n : ℕ}
    (Q : PMF (Fin (n + 1) → α)) (a : α) :
    Q.map (fun x ↦ x 0) a = ∑ x' : Fin n → α, Q (Fin.cons a x') := by
  classical
  rw [PMF.map_apply, tsum_fintype, sum_fin_succ, Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · exact fun _ _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha']
  · simp

private noncomputable def condTailPMF {α : Type*} [Fintype α] {n : ℕ}
    (Q : PMF (Fin (n + 1) → α)) (a : α) (ha : Q.map (fun x ↦ x 0) a ≠ 0) :
    PMF (Fin n → α) :=
  PMF.ofFintype (fun x' : Fin n → α ↦ Q (Fin.cons a x') / Q.map (fun x ↦ x 0) a) <| by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← headPMF_apply Q a, ← div_eq_mul_inv]
    exact ENNReal.div_self ha ((Q.map (fun x ↦ x 0)).apply_ne_top a)

private lemma condTailPMF_apply {α : Type*} [Fintype α] {n : ℕ}
    (Q : PMF (Fin (n + 1) → α)) (a : α) (ha : Q.map (fun x ↦ x 0) a ≠ 0) (x' : Fin n → α) :
    condTailPMF Q a ha x' = Q (Fin.cons a x') / Q.map (fun x ↦ x 0) a := rfl

private lemma discreteKLDiv_chain_rule {α : Type*} [Fintype α] {n : ℕ}
    (Q : PMF (Fin (n + 1) → α)) (P : Fin (n + 1) → PMF α)
    (hQP : ∀ x, PMF.pi P x = 0 → Q x = 0) :
    discreteKLDiv (fun x ↦ (Q x).toReal) (fun x ↦ (PMF.pi P x).toReal) =
      discreteKLDiv (fun a ↦ (Q.map (fun x ↦ x 0) a).toReal) (fun a ↦ (P 0 a).toReal) +
        ∑ a : α, if ha : Q.map (fun x ↦ x 0) a ≠ 0 then
          (Q.map (fun x ↦ x 0) a).toReal *
            discreteKLDiv (fun x' ↦ (condTailPMF Q a ha x').toReal)
              (fun x' ↦ (PMF.pi (fun j : Fin n ↦ P j.succ) x').toReal)
        else 0 := by
  let Q₀ : PMF α := Q.map (fun x ↦ x 0)
  let P₀ : PMF α := P 0; let P' : Fin n → PMF α := fun j ↦ P j.succ
  rw [discreteKLDiv_eq_sum, sum_fin_succ, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : Q₀ a = 0
  · have hxa : ∀ x' : Fin n → α, Q (Fin.cons a x') = 0 := fun x' ↦ le_antisymm
      ((Finset.single_le_sum (f := fun y ↦ Q (Fin.cons a y)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ x')).trans_eq ((headPMF_apply Q a).symm.trans ha)) zero_le
    rw [dite_eq_right (not_not.mpr ha), show (Q₀ a).toReal = 0 by simp [ha], zero_mul, add_zero]
    exact Finset.sum_eq_zero fun x' _ ↦ by simp [hxa x']
  · rw [dite_eq_left ha, discreteKLDiv_eq_sum, Finset.mul_sum]
    have hQ₀_pos : 0 < (Q₀ a).toReal := ENNReal.toReal_pos ha (Q₀.apply_ne_top a)
    have hQ₀_sum : ∑ x' : Fin n → α, (Q (Fin.cons a x')).toReal = (Q₀ a).toReal := by
      rw [← ENNReal.toReal_sum fun x' _ ↦ Q.apply_ne_top _, ← headPMF_apply Q a]
    have hsplit : ∑ x' : Fin n → α,
          (Q (Fin.cons a x')).toReal *
            Real.log ((Q (Fin.cons a x')).toReal / (PMF.pi P (Fin.cons a x')).toReal) =
        ∑ x' : Fin n → α,
          ((Q (Fin.cons a x')).toReal * Real.log ((Q₀ a).toReal / (P₀ a).toReal) +
            (Q₀ a).toReal * ((condTailPMF Q a ha x').toReal *
              Real.log ((condTailPMF Q a ha x').toReal / (PMF.pi P' x').toReal))) := by
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hQx : Q (Fin.cons a x') = 0
      · simp [condTailPMF_apply, hQx]
      · have hPx : P₀ a * PMF.pi P' x' ≠ 0 := by
          rw [show P₀ a * PMF.pi P' x' = PMF.pi P (Fin.cons a x') from
            by simpa [P₀, P'] using (pmf_pi_cons P (Fin.cons a x')).symm]
          exact mt (hQP (Fin.cons a x')) hQx
        have hQ_pos := ENNReal.toReal_pos hQx (Q.apply_ne_top _)
        have hP₀_pos := ENNReal.toReal_pos (left_ne_zero_of_mul hPx) (P₀.apply_ne_top a)
        have hP'_pos :=
          ENNReal.toReal_pos (right_ne_zero_of_mul hPx) ((PMF.pi P').apply_ne_top x')
        have hcond_eq :
            (condTailPMF Q a ha x').toReal = (Q (Fin.cons a x')).toReal / (Q₀ a).toReal := by
          rw [condTailPMF_apply, ENNReal.toReal_div]
        have hcond_pos : 0 < (condTailPMF Q a ha x').toReal := hcond_eq ▸ div_pos hQ_pos hQ₀_pos
        have hratio : (Q (Fin.cons a x')).toReal / (PMF.pi P (Fin.cons a x')).toReal =
            ((Q₀ a).toReal / (P₀ a).toReal) *
              ((condTailPMF Q a ha x').toReal / (PMF.pi P' x').toReal) := by
          rw [show PMF.pi P (Fin.cons a x') = P₀ a * PMF.pi P' x' from
              by simpa [P₀, P'] using pmf_pi_cons P (Fin.cons a x'), ENNReal.toReal_mul, hcond_eq]
          field_simp [hQ₀_pos.ne', hP₀_pos.ne', hP'_pos.ne']
        rw [hratio, Real.log_mul (div_pos hQ₀_pos hP₀_pos).ne' (div_pos hcond_pos hP'_pos).ne',
          mul_add, hcond_eq]
        congr 1; field_simp [hQ₀_pos.ne']
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hQ₀_sum]

private lemma sum_toReal_mul_sqrt_le_sqrt_sum {α : Type*} [Fintype α]
    (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a : α, (p a).toReal * √(f a) ≤ √(∑ a : α, (p a).toReal * f a) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a ↦ √((p a).toReal)) (fun a ↦ √((p a).toReal * f a))
  have hprod : ∑ a : α, √((p a).toReal) * √((p a).toReal * f a) =
      ∑ a : α, (p a).toReal * √(f a) := Finset.sum_congr rfl fun a _ ↦ by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_assoc,
      Real.mul_self_sqrt ENNReal.toReal_nonneg]
  rw [hprod, Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg,
    p.sum_toReal_eq_one, one_mul,
    Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf a))] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma sqrt_half_add_sqrt_half_mul_le {n : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √((1 / 2 : ℝ) * u) + √(((n : ℝ) / 2) * v) ≤ √((((n + 1 : ℕ) : ℝ) / 2) * (u + v)) := by
  have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
  have hcross : 2 * √((1 / 2 : ℝ) * u) * √(((n : ℝ) / 2) * v) = √((n : ℝ) * u) * √v := by
    rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg (by norm_num) hu),
      show (1 / 2 : ℝ) * u * (((n : ℝ) / 2) * v) = (1 / 2 : ℝ) ^ 2 * ((n : ℝ) * u * v) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), ← Real.sqrt_mul hnu]; ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_sq, Real.sq_sqrt (mul_nonneg (by norm_num) hu),
    Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) hv), hcross]
  have hsq_gap : 0 ≤ (√((n : ℝ) * u) - √v) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hnu, Real.sq_sqrt hv] at hsq_gap; push_cast; linarith

private lemma pmf_pair_eq_zero_of_map_fst {α β : Type*} {μ : PMF (α × β)} {q : PMF α}
    (hfst : μ.map Prod.fst = q) {a : α} (ha : q a = 0) (b : β) : μ (a, b) = 0 := by
  classical
  have hle : μ (a, b) ≤ (μ.map Prod.fst) a := by
    rw [PMF.map_apply]
    simpa using le_tsum (fun z : α × β ↦ if a = z.1 then μ z else 0) (a, b)
  rw [hfst, ha] at hle; exact le_antisymm hle zero_le

private lemma marton_transport_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (P : Fin n → PMF α) (Q : PMF (Fin n → α)),
      (∀ x, PMF.pi P x = 0 → Q x = 0) →
      ∃ coup : PMF ((Fin n → α) × (Fin n → α)),
        coup.map Prod.fst = Q ∧ coup.map Prod.snd = PMF.pi P ∧
        ∑ z : (Fin n → α) × (Fin n → α), (coup z).toReal * (hammingDist z.1 z.2 : ℝ) ≤
          √(((n : ℝ) / 2) *
            discreteKLDiv (fun x ↦ (Q x).toReal) (fun x ↦ (PMF.pi P x).toReal))
  | 0, P, Q, _ => by
    refine ⟨Q.map (fun x ↦ (x, x)), by rw [PMF.map_comp]; exact PMF.map_id Q, ?_, ?_⟩
    · rw [PMF.map_comp, show (Prod.snd ∘ fun x : Fin 0 → α ↦ (x, x)) = id from rfl, PMF.map_id]
      ext x; rw [PMF.pi_apply, Fin.prod_univ_zero]
      have hsum : ∑ y : Fin 0 → α, Q y = 1 := by simpa [tsum_fintype] using Q.tsum_coe
      exact (Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
        (fun h ↦ absurd (Finset.mem_univ x) h)).symm.trans hsum
    · exact (Finset.sum_eq_zero fun z _ ↦ by simp [Subsingleton.elim z.1 z.2]).trans_le
        (Real.sqrt_nonneg _)
  | n + 1, P, Q, hQP => by
    set Q₀ : PMF α := Q.map (fun x ↦ x 0)
    set P₀ : PMF α := P 0; set P' : Fin n → PMF α := fun j ↦ P j.succ
    have hQ₀P₀ : ∀ a : α, P₀ a = 0 → Q₀ a = 0 := fun a ha ↦ by
      rw [show Q₀ = Q.map (fun x ↦ x 0) from rfl, headPMF_apply]
      refine Finset.sum_eq_zero fun x' _ ↦ hQP (Fin.cons a x') ?_
      rw [pmf_pi_cons, Fin.cons_zero, show P 0 a = P₀ a from rfl, ha, zero_mul]
    obtain ⟨coup₀, hcoup₀_fst, hcoup₀_snd, hcoup₀_tv⟩ := single_pmf_maximal_coupling Q₀ P₀ hQ₀P₀
    have hcond_dom : ∀ (a : α) (ha : Q₀ a ≠ 0) (x' : Fin n → α),
        PMF.pi P' x' = 0 → condTailPMF Q a ha x' = 0 := fun a ha x' hx' ↦ by
      rw [condTailPMF_apply, hQP (Fin.cons a x')
        (by rw [pmf_pi_cons]; simpa [P'] using congrArg (P 0 a * ·) hx'), ENNReal.zero_div]
    have hih : ∀ (a : α) (ha : Q₀ a ≠ 0), ∃ coupa : PMF ((Fin n → α) × (Fin n → α)),
        coupa.map Prod.fst = condTailPMF Q a ha ∧ coupa.map Prod.snd = PMF.pi P' ∧
        ∑ z' : (Fin n → α) × (Fin n → α), (coupa z').toReal * (hammingDist z'.1 z'.2 : ℝ) ≤
          √(((n : ℝ) / 2) * discreteKLDiv (fun x' ↦ (condTailPMF Q a ha x').toReal)
            (fun x' ↦ (PMF.pi P' x').toReal)) :=
      fun a ha ↦ marton_transport_aux n P' (condTailPMF Q a ha) (hcond_dom a ha)
    choose coup_cond hc_fst hc_snd hc_bound using hih
    let head : (Fin (n + 1) → α) → α := fun x ↦ x 0
    let tail : (Fin (n + 1) → α) → (Fin n → α) := fun x j ↦ x j.succ
    have hhead_cons : ∀ a x', head (Fin.cons a x') = a := fun a x' ↦ by simp [head]
    have htail_cons : ∀ a x', tail (Fin.cons a x') = x' := fun a x' ↦ by ext j; simp [tail]
    let w : ((Fin (n + 1) → α) × (Fin (n + 1) → α)) → ℝ≥0∞ := fun z ↦
      coup₀ (head z.1, head z.2) *
        if ha : Q₀ (head z.1) ≠ 0 then coup_cond (head z.1) ha (tail z.1, tail z.2) else 0
    have hw_sum_y : ∀ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α, w (x, y) = Q x := fun x ↦ by
      rw [sum_fin_succ]
      by_cases ha : Q₀ (x 0) = 0
      · have hQx : Q x = 0 := le_antisymm ((by
          simpa [show Fin.cons (x 0) (tail x) = x from Fin.cons_self_tail x] using
            Finset.single_le_sum (f := fun y ↦ Q (Fin.cons (x 0) y)) (fun _ _ ↦ zero_le)
              (Finset.mem_univ (tail x)) : Q x ≤ ∑ y, Q (Fin.cons (x 0) y)).trans_eq
          ((headPMF_apply Q (x 0)).symm.trans ha)) zero_le
        rw [hQx]
        exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun y' _ ↦ by simp [w, head, ha]
      · have hsplit : ∑ b : α, ∑ y' : Fin n → α, w (x, Fin.cons b y') =
            (∑ b : α, coup₀ (head x, b)) *
              (∑ y' : Fin n → α, coup_cond (head x) ha (tail x, y')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y' _ ↦ by simp [w, head, tail, ha]
        rw [hsplit, ← PMF.map_fst_apply_fintype, hcoup₀_fst, ← PMF.map_fst_apply_fintype,
          hc_fst (head x) ha, condTailPMF_apply,
          show Fin.cons (head x) (tail x) = x from Fin.cons_self_tail x]
        exact ENNReal.mul_div_cancel (by simpa [head] using ha) ((Q₀).apply_ne_top (head x))
    have hw_sum_x : ∀ y : Fin (n + 1) → α,
        ∑ x : Fin (n + 1) → α, w (x, y) = PMF.pi P y := fun y ↦ by
      rw [sum_fin_succ]
      have hterm : ∀ a : α, ∑ x' : Fin n → α, w (Fin.cons a x', y) =
          coup₀ (a, head y) * PMF.pi P' (tail y) := fun a ↦ by
        by_cases ha : Q₀ a = 0
        · simp [w, head, ha, pmf_pair_eq_zero_of_map_fst hcoup₀_fst ha (head y)]
        · rw [show ∑ x' : Fin n → α, w (Fin.cons a x', y) =
              coup₀ (a, head y) * ∑ x' : Fin n → α, coup_cond a ha (x', tail y) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [w, head, tail, ha],
            ← PMF.map_snd_apply_fintype, hc_snd a ha]
      simp_rw [hterm, ← Finset.sum_mul, ← PMF.map_snd_apply_fintype, hcoup₀_snd]
      rw [show y = Fin.cons (head y) (tail y) from (Fin.cons_self_tail y).symm, pmf_pi_cons]
    let coup : PMF ((Fin (n + 1) → α) × (Fin (n + 1) → α)) := PMF.ofFintype w (by
      rw [Fintype.sum_prod_type]; simp_rw [hw_sum_y]; simpa [tsum_fintype] using Q.tsum_coe)
    refine ⟨coup, ?_, ?_, ?_⟩
    · ext x; rw [PMF.map_fst_apply_fintype]; exact hw_sum_y x
    · ext y; rw [PMF.map_snd_apply_fintype]; exact hw_sum_x y
    · let d : α → ℝ := fun a ↦ if ha : Q₀ a ≠ 0 then
        discreteKLDiv (fun x' ↦ (condTailPMF Q a ha x').toReal)
          (fun x' ↦ (PMF.pi P' x').toReal) else 0
      let csum : α → ℝ := fun a ↦ if ha : Q₀ a ≠ 0 then
        ∑ z' : (Fin n → α) × (Fin n → α),
          (coup_cond a ha z').toReal * (hammingDist z'.1 z'.2 : ℝ) else 0
      have hd_nn : ∀ a : α, 0 ≤ d a := fun a ↦ by
        dsimp only [d]; split_ifs with ha
        · exact discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
            (fun _ ↦ ENNReal.toReal_nonneg) (condTailPMF Q a ha).sum_toReal_eq_one
            (PMF.pi P').sum_toReal_eq_one fun x' hx' ↦ by
              have h0 := (ENNReal.toReal_eq_zero_iff _).mp hx' |>.resolve_right
                ((PMF.pi P').apply_ne_top x')
              simp [hcond_dom a ha x' h0]
        · exact le_rfl
      have hdist_split : ∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
            (coup z).toReal * (hammingDist z.1 z.2 : ℝ) =
          (∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
            (w z).toReal * (if head z.1 ≠ head z.2 then (1 : ℝ) else 0)) +
          (∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
            (w z).toReal * (hammingDist (tail z.1) (tail z.2) : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
        change (w (x, y)).toReal * (hammingDist x y : ℝ) = _
        rw [hammingDist_cons x y, Nat.cast_add, mul_add]
        congr 2; by_cases h0 : x 0 ≠ y 0 <;> simp [head, h0]
      have hterm1 : ∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
            (w z).toReal * (if head z.1 ≠ head z.2 then (1 : ℝ) else 0) =
          ∑ p : α × α, (coup₀ p).toReal * (if p.1 ≠ p.2 then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, sum_fin_succ, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm, sum_fin_succ]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        by_cases ha : Q₀ a = 0
        · simp [w, hhead_cons, ha, pmf_pair_eq_zero_of_map_fst hcoup₀_fst ha b]
        · have hc_sum : ∑ x' : Fin n → α, ∑ y' : Fin n → α,
              (coup_cond a ha (x', y')).toReal = 1 := by
            rw [← Fintype.sum_prod_type (f := fun z ↦ ((coup_cond a ha) z).toReal)]
            exact (coup_cond a ha).sum_toReal_eq_one
          have heq : ∑ x' : Fin n → α, ∑ y' : Fin n → α,
              (w (Fin.cons a x', Fin.cons b y')).toReal *
                (if head (Fin.cons a x') ≠ head (Fin.cons b y') then (1 : ℝ) else 0) =
              ((∑ x' : Fin n → α, ∑ y' : Fin n → α, (coup_cond a ha (x', y')).toReal) *
                ((coup₀ (a, b)).toReal * (if a ≠ b then (1 : ℝ) else 0))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
            simp [w, hhead_cons, htail_cons, ha, ENNReal.toReal_mul]; ring
          rw [heq, hc_sum, one_mul]
      have hterm2 : ∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
            (w z).toReal * (hammingDist (tail z.1) (tail z.2) : ℝ) =
          ∑ a : α, (Q₀ a).toReal * csum a := by
        rw [Fintype.sum_prod_type, sum_fin_succ]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : Q₀ a = 0
        · rw [show (Q₀ a).toReal = 0 by simp [ha], zero_mul]
          exact Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [w, head, ha]
        · have hcol : ∑ b : α, (coup₀ (a, b)).toReal = (Q₀ a).toReal := by
            rw [← ENNReal.toReal_sum fun b _ ↦ coup₀.apply_ne_top (a, b),
              ← PMF.map_fst_apply_fintype, hcoup₀_fst]
          have hsum_y : ∀ x' : Fin n → α,
              ∑ y : Fin (n + 1) → α,
                (w (Fin.cons a x', y)).toReal * (hammingDist x' (tail y) : ℝ) =
              (Q₀ a).toReal * ∑ y' : Fin n → α,
                (coup_cond a ha (x', y')).toReal * (hammingDist x' y' : ℝ) := fun x' ↦ by
            rw [sum_fin_succ, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            have hpt : ∑ b : α, (w (Fin.cons a x', Fin.cons b y')).toReal *
                (hammingDist x' (tail (Fin.cons b y')) : ℝ) =
                (∑ b : α, (coup₀ (a, b)).toReal) *
                  ((coup_cond a ha (x', y')).toReal * (hammingDist x' y' : ℝ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp [w, hhead_cons, htail_cons, ha, ENNReal.toReal_mul]; ring
            rw [hpt, hcol]
          simp_rw [htail_cons, hsum_y, ← Finset.mul_sum]
          dsimp only [csum]; rw [dite_eq_left ha, Fintype.sum_prod_type]
      have hterm2_le : ∑ a : α, (Q₀ a).toReal * csum a ≤
          √(((n : ℝ) / 2) * ∑ a : α, (Q₀ a).toReal * d a) := by
        have h1 : ∑ a : α, (Q₀ a).toReal * csum a ≤
            ∑ a : α, (Q₀ a).toReal * √(((n : ℝ) / 2) * d a) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases ha : Q₀ a ≠ 0
          · simpa [csum, d, ha] using hc_bound a ha
          · dsimp only [csum]; rw [dite_eq_right ha]; exact Real.sqrt_nonneg _
        refine h1.trans ((sum_toReal_mul_sqrt_le_sqrt_sum Q₀ fun a ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) (hd_nn a)).trans_eq ?_)
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
      let u : ℝ := discreteKLDiv (fun a ↦ (Q₀ a).toReal) (fun a ↦ (P₀ a).toReal)
      let v : ℝ := ∑ a : α, (Q₀ a).toReal * d a
      have hu_nn : 0 ≤ u := discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        Q₀.sum_toReal_eq_one P₀.sum_toReal_eq_one fun a ha ↦ by
          have h0 := (ENNReal.toReal_eq_zero_iff _).mp ha |>.resolve_right (P₀.apply_ne_top a)
          simp [hQ₀P₀ a h0]
      have hv_nn : 0 ≤ v := Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd_nn a)
      have hv_eq : v = ∑ a : α, if ha : Q₀ a ≠ 0 then
          (Q₀ a).toReal * discreteKLDiv (fun x' ↦ (condTailPMF Q a ha x').toReal)
            (fun x' ↦ (PMF.pi P' x').toReal) else 0 := Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : Q₀ a = 0 <;> simp [d, ha]
      calc ∑ z : (Fin (n + 1) → α) × (Fin (n + 1) → α),
              (coup z).toReal * (hammingDist z.1 z.2 : ℝ)
          = (∑ p : α × α, (coup₀ p).toReal * (if p.1 ≠ p.2 then (1 : ℝ) else 0)) +
              ∑ a : α, (Q₀ a).toReal * csum a := by rw [hdist_split, hterm1, hterm2]
        _ ≤ √((1 / 2 : ℝ) * u) + √(((n : ℝ) / 2) * v) := add_le_add hcoup₀_tv hterm2_le
        _ ≤ √((((n + 1 : ℕ) : ℝ) / 2) * (u + v)) := sqrt_half_add_sqrt_half_mul_le hu_nn hv_nn
        _ = √((((n + 1 : ℕ) : ℝ) / 2) *
              discreteKLDiv (fun x ↦ (Q x).toReal) (fun x ↦ (PMF.pi P x).toReal)) := by
            rw [discreteKLDiv_chain_rule Q P hQP, ← hv_eq]

/-- **Marton's Hamming transportation-information inequality**: for any product probability mass
function `PMF.pi P` on `Fin n → α` and any `Q : PMF (Fin n → α)` dominated by `PMF.pi P`,
there exists a coupling `coup` of `Q` and `PMF.pi P` whose expected Hamming distance is at most
`√((n / 2) * D(Q ‖ PMF.pi P))`. -/
theorem exists_pmf_coupling_sum_hammingDist_le {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (Q : PMF (Fin n → α))
    (hQP : ∀ x, PMF.pi P x = 0 → Q x = 0) :
    ∃ coup : PMF ((Fin n → α) × (Fin n → α)),
      coup.map Prod.fst = Q ∧ coup.map Prod.snd = PMF.pi P ∧
      ∑ z : (Fin n → α) × (Fin n → α), (coup z).toReal * (hammingDist z.1 z.2 : ℝ) ≤
        √(((n : ℝ) / 2) *
          discreteKLDiv (fun x ↦ (Q x).toReal) (fun x ↦ (PMF.pi P x).toReal)) :=
  marton_transport_aux n P Q hQP

private lemma blowing_up_tail_bound {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (A : Finset (Fin n → α)) {η : ℝ}
    (hη : 0 < η) (hA : η ≤ ∑ x ∈ A, (PMF.pi P x).toReal) (ℓ : ℕ) :
    ((ℓ : ℝ) + 1) * ∑ y ∈ (hammingThickening A ℓ)ᶜ, (PMF.pi P y).toReal ≤
      √(((n : ℝ) / 2) * (-Real.log η)) := by
  set Pprod := PMF.pi P; set pA_enn := ∑ x ∈ A, Pprod x; set pA := ∑ x ∈ A, (Pprod x).toReal
  have hpA_toReal : pA_enn.toReal = pA := ENNReal.toReal_sum fun x _ ↦ Pprod.apply_ne_top x
  have hpA_pos : 0 < pA := hη.trans_le hA
  have hpA_ne0 : pA_enn ≠ 0 := fun h0 ↦ by linarith [hpA_toReal ▸ h0 ▸ ENNReal.toReal_zero]
  have hcond_sum : ∑ x : Fin n → α, (if x ∈ A then Pprod x / pA_enn else 0) = 1 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact ENNReal.div_self hpA_ne0 (ENNReal.sum_ne_top.mpr fun x _ ↦ Pprod.apply_ne_top x)
  let Q : PMF (Fin n → α) := PMF.ofFintype (fun x ↦ if x ∈ A then Pprod x / pA_enn else 0)
    hcond_sum
  have hQP : ∀ x, Pprod x = 0 → Q x = 0 := fun x hx ↦ by dsimp [Q]; split_ifs <;> simp [hx]
  have hkl_Q :
      discreteKLDiv (fun x ↦ (Q x).toReal) (fun x ↦ (Pprod x).toReal) = -Real.log pA := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ x : Fin n → α, (Q x).toReal * Real.log ((Q x).toReal / (Pprod x).toReal) =
        if x ∈ A then ((Pprod x).toReal / pA) * (-Real.log pA) else 0 := fun x ↦ by
      by_cases hxA : x ∈ A
      · have hQx : (Q x).toReal = (Pprod x).toReal / pA := by
          simp [Q, hxA, ENNReal.toReal_div, hpA_toReal]
        by_cases hPx : (Pprod x).toReal = 0
        · simp [hQx, hPx, hxA]
        · rw [hQx, ite_eq_left_iff.mpr fun h ↦ absurd hxA h,
            show ((Pprod x).toReal / pA) / (Pprod x).toReal = pA⁻¹ by
              field_simp [hPx, hpA_pos.ne'], Real.log_inv]
      · simp [Q, hxA]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ x ∈ A, (Pprod x).toReal = pA from rfl,
      div_self hpA_pos.ne', one_mul]
  obtain ⟨coup, hcoup_fst, hcoup_snd, hcoup_dist⟩ :=
    exists_pmf_coupling_sum_hammingDist_le P Q hQP
  have hdist_le :
      ∑ z : (Fin n → α) × (Fin n → α), (coup z).toReal * (hammingDist z.1 z.2 : ℝ) ≤
        √(((n : ℝ) / 2) * (-Real.log η)) :=
    hcoup_dist.trans (hkl_Q ▸ Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hη hA)) (div_nonneg (Nat.cast_nonneg n) (by norm_num))))
  have hmarkov : ∀ z : (Fin n → α) × (Fin n → α),
      (if z.2 ∈ (hammingThickening A ℓ)ᶜ then (coup z).toReal * ((ℓ : ℝ) + 1) else 0) ≤
        (coup z).toReal * (hammingDist z.1 z.2 : ℝ) := fun ⟨x, y⟩ ↦ by
    by_cases hy : y ∈ (hammingThickening A ℓ)ᶜ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      by_cases hx : x ∈ A
      · have hgt : ℓ + 1 ≤ hammingDist x y := Nat.lt_of_not_ge fun hle ↦
          (Finset.mem_compl.mp hy) (mem_hammingThickening_iff.mpr ⟨x, hx, hle⟩)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) ENNReal.toReal_nonneg
      · simp [pmf_pair_eq_zero_of_map_fst hcoup_fst (by simp [Q, hx] : Q x = 0) y]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hsum_markov : ((ℓ : ℝ) + 1) * ∑ y ∈ (hammingThickening A ℓ)ᶜ, (Pprod y).toReal =
      ∑ z : (Fin n → α) × (Fin n → α),
        (if z.2 ∈ (hammingThickening A ℓ)ᶜ then (coup z).toReal * ((ℓ : ℝ) + 1) else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : Fin n → α, ∑ x : Fin n → α,
          (if (x, y).2 ∈ (hammingThickening A ℓ)ᶜ then
            (coup (x, y)).toReal * ((ℓ : ℝ) + 1) else 0) =
        if y ∈ (hammingThickening A ℓ)ᶜ then (Pprod y).toReal * ((ℓ : ℝ) + 1) else 0 := fun y ↦ by
      by_cases hy : y ∈ (hammingThickening A ℓ)ᶜ
      · dsimp only; simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ coup.apply_ne_top (x, y),
          ← PMF.map_snd_apply_fintype, hcoup_snd]
      · simp [hy]
    simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_mul, mul_comm]
  rw [hsum_markov]; exact (Finset.sum_le_sum fun z _ ↦ hmarkov z).trans hdist_le

/-- **Marton's blowing-up lemma** (shift-free form valid for all `ℓ : ℕ`, with denominator
`ℓ + 1`): if `A` has mass at least `η > 0` under `PMF.pi P`, then
`1 - √((n / 2) * (-Real.log η)) / (ℓ + 1) ≤ ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal`.
-/
theorem marton_blowing_up_succ {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (A : Finset (Fin n → α)) {η : ℝ}
    (hη : 0 < η) (hA : η ≤ ∑ x ∈ A, (PMF.pi P x).toReal) (ℓ : ℕ) :
    1 - √(((n : ℝ) / 2) * (-Real.log η)) / ((ℓ : ℝ) + 1) ≤
      ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal := by
  have hcompl_le : ∑ y ∈ (hammingThickening A ℓ)ᶜ, (PMF.pi P y).toReal ≤
      √(((n : ℝ) / 2) * (-Real.log η)) / ((ℓ : ℝ) + 1) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)).mpr
      (by linarith [blowing_up_tail_bound P A hη hA ℓ])
  have hsplit := Finset.sum_add_sum_compl (hammingThickening A ℓ) (fun y ↦ (PMF.pi P y).toReal)
  rw [(PMF.pi P).sum_toReal_eq_one] at hsplit; linarith

/-- **Marton's blowing-up lemma**: for any product probability mass function `PMF.pi P` on
`Fin n → α`, any set `A` with `η ≤ ∑ x ∈ A, (PMF.pi P x).toReal` (`0 < η`), and any `0 < ℓ`,
`1 - √((n / 2) * (-Real.log η)) / ℓ ≤ ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal`. -/
theorem marton_blowing_up {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (A : Finset (Fin n → α)) {η : ℝ}
    (hη : 0 < η) (hA : η ≤ ∑ x ∈ A, (PMF.pi P x).toReal) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    1 - √(((n : ℝ) / 2) * (-Real.log η)) / (ℓ : ℝ) ≤
      ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal := by
  have hdiv : √(((n : ℝ) / 2) * (-Real.log η)) / ((ℓ : ℝ) + 1) ≤
      √(((n : ℝ) / 2) * (-Real.log η)) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Nat.cast_pos.mpr hℓ) (by linarith)
  linarith [marton_blowing_up_succ P A hη hA ℓ]

/-- **Marton's blowing-up lemma (standard `√(n * (-log η))` form)**: under the same hypotheses as
`marton_blowing_up`,
`1 - √(n * (-Real.log η)) / ℓ ≤ ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal`. -/
theorem marton_blowing_up_sqrt {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (A : Finset (Fin n → α)) {η : ℝ}
    (hη : 0 < η) (hA : η ≤ ∑ x ∈ A, (PMF.pi P x).toReal) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    1 - √((n : ℝ) * (-Real.log η)) / (ℓ : ℝ) ≤
      ∑ y ∈ hammingThickening A ℓ, (PMF.pi P y).toReal := by
  have hA_le_one : ∑ x ∈ A, (PMF.pi P x).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi P).sum_toReal_eq_one
  have hdiv : √(((n : ℝ) / 2) * (-Real.log η)) / (ℓ : ℝ) ≤
      √((n : ℝ) * (-Real.log η)) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (neg_nonneg.mpr (Real.log_nonpos hη.le (hA.trans hA_le_one))))) (Nat.cast_nonneg ℓ)
  exact (sub_le_sub_left hdiv 1).trans (marton_blowing_up P A hη hA hℓ)

end MartonBlowingUp

/-! ### Product expansion upper bound and Hamming ball Chernoff bound -/

section ExpansionAndVolume

private lemma sum_biUnion_le_of_nonneg {β γ : Type*} [DecidableEq γ]
    (s : Finset β) (t : β → Finset γ) {f : γ → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have hsub := Finset.sum_sdiff (Finset.subset_union_left (s₁ := t x) (s₂ := s.biUnion t))
      (f := f)
    have hdiff : (t x ∪ s.biUnion t) \ t x ⊆ s.biUnion t := fun y hy ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1).elim
        (fun h ↦ absurd h (Finset.mem_sdiff.mp hy).2) id
    have hsdiff := Finset.sum_le_sum_of_subset_of_nonneg hdiff fun y _ _ ↦ hf y
    linarith

/-- **Support-restricted product expansion upper bound**: if `S : Finset α` contains the supports
of all coordinate distributions `P i`, contains all coordinates of elements of `B`, and satisfies
`(P i y₁).toReal ≤ γ⁻¹ * (P i y₂).toReal` on `S` (`0 < γ ≤ 1`), then
`∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤`
`(TauCeti.hammingBallVolume |α| n ℓ : ℝ) * γ⁻¹ ^ ℓ * ∑ y ∈ B, (PMF.pi P y).toReal`. -/
theorem pi_hammingThickening_le_of_support {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (B : Finset (Fin n → α)) (S : Finset α)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hzero : ∀ i y, y ∉ S → P i y = 0) (hB : ∀ y ∈ B, ∀ i, y i ∈ S)
    (hP : ∀ i y₁ y₂, y₁ ∈ S → y₂ ∈ S → (P i y₁).toReal ≤ γ⁻¹ * (P i y₂).toReal) (ℓ : ℕ) :
    ∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤
      (TauCeti.hammingBallVolume (Fintype.card α) n ℓ : ℝ) * γ⁻¹ ^ ℓ *
        ∑ y ∈ B, (PMF.pi P y).toReal := by
  have hinv_ge : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
  have hpoint : ∀ x ∈ B, ∀ y ∈ TauCeti.hammingBall x ℓ,
      (PMF.pi P y).toReal ≤ γ⁻¹ ^ ℓ * (PMF.pi P x).toReal := fun x hx y hy ↦ by
    by_cases hyS : ∀ i : Fin n, y i ∈ S
    · let E : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
      have hE : E.card ≤ ℓ := by simpa [E, hammingDist] using TauCeti.mem_hammingBall.mp hy
      have hcoord : ∀ i : Fin n,
          (P i (y i)).toReal ≤ (if i ∈ E then γ⁻¹ else 1) * (P i (x i)).toReal := fun i ↦ by
        by_cases hi : i ∈ E
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact hP i (y i) (x i) (hyS i) (hB x hx i)
        · have hxy : x i = y i := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hxy, one_mul]
      have hprod_split : ∏ i : Fin n, ((if i ∈ E then γ⁻¹ else 1) * (P i (x i)).toReal) =
          γ⁻¹ ^ E.card * ∏ i : Fin n, (P i (x i)).toReal := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
      rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ hcoord i).trans
        (hprod_split.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv_ge hE)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)))
    · push Not at hyS; obtain ⟨i₀, hi₀⟩ := hyS
      rw [PMF.pi_apply, ENNReal.toReal_prod,
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hzero i₀ (y i₀) hi₀])]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ0.le) ℓ) ENNReal.toReal_nonneg
  have hbi := sum_biUnion_le_of_nonneg B (fun x ↦ TauCeti.hammingBall x ℓ)
    (f := fun y ↦ (PMF.pi P y).toReal) fun _ ↦ ENNReal.toReal_nonneg
  have hball : ∑ x ∈ B, ∑ y ∈ TauCeti.hammingBall x ℓ, (PMF.pi P y).toReal ≤
      ∑ x ∈ B, (TauCeti.hammingBallVolume (Fintype.card α) n ℓ : ℝ) *
        (γ⁻¹ ^ ℓ * (PMF.pi P x).toReal) := Finset.sum_le_sum fun x hx ↦ by
    refine (Finset.sum_le_sum fun y hy ↦ hpoint x hx y hy).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, TauCeti.card_hammingBall, Fintype.card_fin]
  refine hbi.trans (hball.trans_eq ?_); simp_rw [← mul_assoc, ← Finset.mul_sum]

/-- **Ratio-bounded product expansion upper bound**: if `(P i y₁).toReal ≤ γ⁻¹ * (P i y₂).toReal`
for all `i, y₁, y₂` (`0 < γ ≤ 1`), then
`∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤`
`(TauCeti.hammingBallVolume |α| n ℓ : ℝ) * γ⁻¹ ^ ℓ * ∑ y ∈ B, (PMF.pi P y).toReal`. -/
theorem pi_hammingThickening_le_of_ratio {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (B : Finset (Fin n → α)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hP : ∀ i y₁ y₂, (P i y₁).toReal ≤ γ⁻¹ * (P i y₂).toReal) (ℓ : ℕ) :
    ∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤
      (TauCeti.hammingBallVolume (Fintype.card α) n ℓ : ℝ) * γ⁻¹ ^ ℓ *
        ∑ y ∈ B, (PMF.pi P y).toReal :=
  pi_hammingThickening_le_of_support P B Finset.univ hγ0 hγ1
    (fun _ _ h ↦ absurd (Finset.mem_univ _) h) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun i y₁ y₂ _ _ ↦ hP i y₁ y₂) ℓ

/-- **Product expansion upper bound**: if every coordinate probability `(P i y).toReal ≥ γ` for
some `γ ∈ (0, 1]`, then
`∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤`
`(TauCeti.hammingBallVolume |α| n ℓ : ℝ) * γ⁻¹ ^ ℓ * ∑ y ∈ B, (PMF.pi P y).toReal`. -/
theorem pi_hammingThickening_le {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (P : Fin n → PMF α) (B : Finset (Fin n → α)) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hP : ∀ i y, γ ≤ (P i y).toReal) (ℓ : ℕ) :
    ∑ y ∈ hammingThickening B ℓ, (PMF.pi P y).toReal ≤
      (TauCeti.hammingBallVolume (Fintype.card α) n ℓ : ℝ) * γ⁻¹ ^ ℓ *
        ∑ y ∈ B, (PMF.pi P y).toReal := by
  refine pi_hammingThickening_le_of_ratio P B hγ0 hγ1 (fun i y₁ y₂ ↦ ?_) ℓ
  have hle1 : (P i y₁).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P i) y₁)
  exact hle1.trans ((inv_mul_cancel₀ hγ0.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (hP i y₂) (inv_nonneg.mpr hγ0.le)))

/-- **Elementary Chernoff bound for partial binomial sums**: for `1 ≤ n` and `2 * ℓ ≤ n`,
`∑ j ∈ Finset.range (ℓ + 1), (n.choose j : ℝ) ≤ Real.exp (n * Real.binEntropy (ℓ / n))`. -/
theorem sum_choose_le_exp_binEntropy {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 * ℓ ≤ n) :
    (∑ j ∈ Finset.range (ℓ + 1), (n.choose j : ℝ)) ≤
      Real.exp ((n : ℝ) * Real.binEntropy ((ℓ : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp
  have hn0 : (0 : ℝ) < n := by positivity
  set p : ℝ := (ℓ : ℝ) / n
  have hp0 : 0 < p := div_pos (by exact_mod_cast hℓpos) hn0
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; linarith [show (2 : ℝ) * (ℓ : ℝ) ≤ n from by exact_mod_cast hℓ]
  have hp1 : 0 < 1 - p := by linarith
  have hℓn : ℓ ≤ n := by omega
  have hpow_le : ∀ j ∈ Finset.range (ℓ + 1),
      p ^ ℓ * (1 - p) ^ (n - ℓ) ≤ p ^ j * (1 - p) ^ (n - j) := fun j hj ↦ by
    have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (div_nonneg hp0.le hp1.le)
      ((div_le_one hp1).mpr (by linarith)) hjℓ) (pow_nonneg hp1.le n)
    have hpow_id : ∀ k ≤ n, (1 - p) ^ n * (p / (1 - p)) ^ k = p ^ k * (1 - p) ^ (n - k) :=
      fun k hk ↦ by
        rw [div_pow, show (1 - p) ^ n = (1 - p) ^ k * (1 - p) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hk]]; field_simp [hp1.ne']
    rwa [hpow_id ℓ hℓn, hpow_id j (hjℓ.trans hℓn)] at hmul
  have hbinom :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) = 1 := by
    have h := add_pow p (1 - p) n; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm
  have hsum_le :
      (∑ j ∈ Finset.range (ℓ + 1), (n.choose j : ℝ)) * (p ^ ℓ * (1 - p) ^ (n - ℓ)) ≤ 1 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpow_le j hj)
      (Nat.cast_nonneg _)).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hℓn)) fun _ _ _ ↦ by positivity).trans_eq hbinom)
  have hexp_eq : p ^ ℓ * (1 - p) ^ (n - ℓ) = Real.exp (-((n : ℝ) * Real.binEntropy p)) := by
    rw [← Real.exp_log (mul_pos (pow_pos hp0 ℓ) (pow_pos hp1 (n - ℓ))),
      Real.log_mul (pow_pos hp0 ℓ).ne' (pow_pos hp1 (n - ℓ)).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hℓn, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only [p]; congr 1; field_simp [hn0.ne']; ring
  rw [hexp_eq, Real.exp_neg, ← div_eq_mul_inv] at hsum_le
  exact (div_le_one (Real.exp_pos _)).mp hsum_le

/-- **Binary-entropy Chernoff bound on Hamming ball volume**: for `1 ≤ q`, `1 ≤ n`, and
`2 * ℓ ≤ n`,
`(TauCeti.hammingBallVolume q n ℓ : ℝ) ≤ q ^ ℓ * Real.exp (n * Real.binEntropy (ℓ / n))`. -/
theorem hammingBallVolume_le_pow_mul_exp_binEntropy {q n ℓ : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hℓ : 2 * ℓ ≤ n) :
    (TauCeti.hammingBallVolume q n ℓ : ℝ) ≤
      (q : ℝ) ^ ℓ * Real.exp ((n : ℝ) * Real.binEntropy ((ℓ : ℝ) / n)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hvol_le : (TauCeti.hammingBallVolume q n ℓ : ℝ) ≤
      (q : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), (n.choose j : ℝ) := by
    rw [TauCeti.hammingBallVolume_def]; push_cast
    rw [Nat.cast_sub hq, Nat.cast_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpow : ((q : ℝ) - 1) ^ j ≤ (q : ℝ) ^ ℓ :=
      (pow_le_pow_left₀ (by linarith) (by linarith) j).trans
        (pow_le_pow_right₀ hq1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  exact hvol_le.trans (mul_le_mul_of_nonneg_left (sum_choose_le_exp_binEntropy hn hℓ)
    (pow_nonneg (by positivity) ℓ))

end ExpansionAndVolume

/-! ### Non-vacuity witness on `Bool` -/

section Witness

/-- Concrete non-vacuity witness on `Bool` (`n = 3`, `ℓ = 1`, `η = 4 / 5`, `γ = 1 / 20`) showing
strict positivity of both `marton_blowing_up` and `marton_blowing_up_sqrt` lower bounds, strict
properness of the thickened probability (`< 1`), `pi_hammingThickening_le`, and
`hammingBallVolume_le_pow_mul_exp_binEntropy`. -/
theorem exists_bool_blowing_up_witness :
    ∃ (P : Fin 3 → PMF Bool) (A : Finset (Fin 3 → Bool)) (η γ : ℝ),
      0 < η ∧ η ≤ ∑ x ∈ A, (PMF.pi P x).toReal ∧
      0 < 1 - √((3 : ℝ) * (-Real.log η)) / (1 : ℝ) ∧
      1 - √((3 : ℝ) * (-Real.log η)) / (1 : ℝ) <
        1 - √(((3 : ℝ) / 2) * (-Real.log η)) / (1 : ℝ) ∧
      1 - √(((3 : ℝ) / 2) * (-Real.log η)) / (1 : ℝ) ≤
        ∑ y ∈ hammingThickening A 1, (PMF.pi P y).toReal ∧
      ∑ y ∈ hammingThickening A 1, (PMF.pi P y).toReal < 1 ∧
      0 < γ ∧ γ ≤ 1 ∧ (∀ i y, γ ≤ (P i y).toReal) ∧
      ∑ y ∈ hammingThickening A 1, (PMF.pi P y).toReal ≤
        (TauCeti.hammingBallVolume (Fintype.card Bool) 3 1 : ℝ) * γ⁻¹ ^ 1 *
          ∑ y ∈ A, (PMF.pi P y).toReal ∧
      (TauCeti.hammingBallVolume (Fintype.card Bool) 3 1 : ℝ) ≤
        (Fintype.card Bool : ℝ) ^ 1 * Real.exp ((3 : ℝ) * Real.binEntropy ((1 : ℝ) / 3)) := by
  let p : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ((19 / 20 : ℝ≥0) : ℝ≥0∞) else ((1 / 20 : ℝ≥0) : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.coe_add]; norm_cast; norm_num)
  let P : Fin 3 → PMF Bool := fun _ ↦ p; let c : Fin 3 → Bool := fun _ ↦ true
  let A : Finset (Fin 3 → Bool) := {c}; let η : ℝ := 4 / 5; let γ : ℝ := 1 / 20
  have hp_true : (p true).toReal = 19 / 20 := by simp [p]
  have hp_false : (p false).toReal = 1 / 20 := by simp [p]
  have hP_ge : ∀ i y, γ ≤ (P i y).toReal := fun i y ↦ by
    cases y <;> simp only [P, hp_false, hp_true, γ] <;> norm_num
  have hA_mass : η ≤ ∑ x ∈ A, (PMF.pi P x).toReal := by
    rw [Finset.sum_singleton, PMF.pi_apply, ENNReal.toReal_prod]
    simp only [P, c, hp_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num [η]
  have hlog_pos : 0 < -Real.log η := by
    rw [show η = 4 / 5 from rfl, ← Real.log_inv, inv_div]; exact Real.log_pos (by norm_num)
  have hlog_lt : -Real.log η < 1 / 4 := by
    rw [show η = 4 / 5 from rfl, ← Real.log_inv, inv_div]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)]
  have hsqrt_pos : 0 < 1 - √((3 : ℝ) * (-Real.log η)) / (1 : ℝ) := by
    rw [div_one, sub_pos, Real.sqrt_lt' (by norm_num)]; nlinarith
  have hsqrt_lt : 1 - √((3 : ℝ) * (-Real.log η)) / (1 : ℝ) <
      1 - √(((3 : ℝ) / 2) * (-Real.log η)) / (1 : ℝ) := by
    rw [div_one, div_one, sub_lt_sub_iff_left]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hthick_lt : ∑ y ∈ hammingThickening A 1, (PMF.pi P y).toReal < 1 := by
    let f : Fin 3 → Bool := fun _ ↦ false
    have hf_not : f ∉ hammingThickening A 1 := by
      rw [hammingThickening_singleton, TauCeti.mem_hammingBall]
      have hdist : hammingDist c f = 3 := by simp [hammingDist, c, f]
      omega
    have hP_pos : 0 < (PMF.pi P f).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_pos fun _ _ ↦ by simp [P, f, hp_false]
    have hsplit := Finset.sum_add_sum_compl (hammingThickening A 1) (fun y ↦ (PMF.pi P y).toReal)
    rw [(PMF.pi P).sum_toReal_eq_one] at hsplit
    linarith [Finset.single_le_sum (f := fun y ↦ (PMF.pi P y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_compl.mpr hf_not)]
  refine ⟨P, A, η, γ, by norm_num [η], hA_mass, hsqrt_pos, hsqrt_lt, ?_, hthick_lt,
    by norm_num [γ], by norm_num [γ], hP_ge,
    pi_hammingThickening_le P A (by norm_num [γ]) (by norm_num [γ]) hP_ge 1, ?_⟩
  · simpa using marton_blowing_up P A (by norm_num [η]) hA_mass (ℓ := 1) (by norm_num)
  · simpa using hammingBallVolume_le_pow_mul_exp_binEntropy (q := Fintype.card Bool)
      (n := 3) (ℓ := 1) (by norm_num) (by norm_num) (by norm_num)

end Witness

end InformationTheory

end
