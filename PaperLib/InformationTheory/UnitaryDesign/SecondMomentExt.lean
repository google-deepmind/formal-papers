module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Second-Moment Haar Twirling, Weingarten Calculus, and Trace Moments

Second-order Haar twirling on `Matrix.unitaryGroup d ℂ`, the explicit two-copy unitary commutant
characterization via the identity and swap matrices, the exact second-moment depolarization /
Weingarten formula (Collins--Matsumoto--Novak 2021), and first- and second-moment Haar trace
contraction identities for matrix conjugation `U * ρ * Uᴴ`.

## Main declarations

* `Matrix.swapMatrix`: the canonical swap involution on `Fin 2 → d` exchanging the two tensor
  factors, together with `swapMatrix_mul_self`, `swapMatrix_conjTranspose`, `trace_swapMatrix`,
  and `commute_piKronecker_two_swapMatrix`.
* `Matrix.commute_forall_unitaryGroup_piKronecker_two_iff`: every matrix on `Fin 2 → d` commuting
  with `V ⊗ V` for all `V ∈ unitaryGroup d ℂ` is a linear combination `α • 1 + β • swapMatrix d`.
* `Matrix.haarTensorTwirl_two_eq`, `Matrix.haarTensorTwirl_two_eq_of_card_eq_one`: exact formulas
  for `haarTensorTwirl 2 O` on `Matrix (Fin 2 → d) (Fin 2 → d) ℂ`.
* `Matrix.integral_unitaryGroup_entry_mul_conj`: four-index second-moment Weingarten integral
  `∫ U, U i j * U k l * star (U m n) * star (U p q) ∂haarProb`.
* `Matrix.integral_unitaryGroup_trace_conj_mul`,
  `Matrix.integral_unitaryGroup_trace_conj_mul_sq`,
  `Matrix.integral_unitaryGroup_normSq_trace_conj_mul`: first- and second-moment Haar trace
  contraction formulas for matrix conjugation `U * ρ * Uᴴ`.

## References

* Denis Janković, Jean-Gabriel Hartmann, Mario Ruben, Paul-Antoine Hervieux, *Noisy Qudit vs
  Multiple Qubits : Conditions on Gate Efficiency for Enhancing Fidelity*, arXiv:2302.04543
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Swap operator on two tensor copies -/

section SwapMatrix

variable (d : Type*) [DecidableEq d]

/-- The two-copy swap permutation matrix on `Fin 2 → d`, sending `(a, b) ↦ (b, a)`. -/
def swapMatrix : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  Matrix.of fun σ τ ↦ if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0

/-- Definitional expansion of `Matrix.swapMatrix`. -/
theorem swapMatrix_def :
    swapMatrix d = Matrix.of fun σ τ ↦ if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.swapMatrix`. -/
@[simp, grind =]
theorem swapMatrix_apply (σ τ : Fin 2 → d) :
    swapMatrix d σ τ = if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0 := by rfl

private lemma swapPerm_iff {d : Type*} (σ τ : Fin 2 → d) :
    (σ 0 = τ 1 ∧ σ 1 = τ 0) ↔ (fun i : Fin 2 ↦ σ (Equiv.swap 0 1 i)) = τ := by
  refine ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [h0, h1]
  · simpa using congrFun h 1
  · simpa using congrFun h 0

/-- Conjugate transposition leaves `Matrix.swapMatrix` invariant. -/
@[simp]
theorem swapMatrix_conjTranspose : (swapMatrix d)ᴴ = swapMatrix d := by
  ext σ τ
  simp only [conjTranspose_apply, swapMatrix_apply, apply_ite star, star_one, star_zero]
  congr 1
  exact propext ⟨fun ⟨h0, h1⟩ ↦ ⟨h1.symm, h0.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h1.symm, h0.symm⟩⟩

/-- `Matrix.swapMatrix` is Hermitian. -/
theorem isHermitian_swapMatrix : (swapMatrix d).IsHermitian :=
  swapMatrix_conjTranspose d

variable {d}

/-- `Matrix.swapMatrix d` is an involution (`swapMatrix d * swapMatrix d = 1`). -/
@[simp]
theorem swapMatrix_mul_self [Fintype d] : swapMatrix d * swapMatrix d = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, swapMatrix_apply, swapPerm_iff, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun i : Fin 2 ↦ σ (Equiv.swap 0 1 i))]
  · have hinv : (fun i : Fin 2 ↦ σ (Equiv.swap 0 1 (Equiv.swap 0 1 i))) = σ := by
      ext i; simp
    simp only [↓reduceIte, one_mul, hinv]
  · intro ρ _ hne
    simp [Ne.symm hne]
  · simp

/-- The trace of `Matrix.swapMatrix d` equals `Fintype.card d`. -/
@[simp]
theorem trace_swapMatrix [Fintype d] : (swapMatrix d).trace = (Fintype.card d : ℂ) := by
  simp only [trace, diag_apply, swapMatrix_apply]
  have hinj : Function.Injective (fun a : d ↦ (fun _ : Fin 2 ↦ a)) :=
    fun a b h ↦ congrFun h 0
  calc
    ∑ σ : Fin 2 → d, (if σ 0 = σ 1 ∧ σ 1 = σ 0 then (1 : ℂ) else 0)
      = ∑ σ ∈ Finset.univ.filter (fun σ : Fin 2 → d ↦ σ 0 = σ 1), (1 : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases h : σ 0 = σ 1 <;> simp [h, eq_comm]
    _ = ((Finset.univ.image (fun a : d ↦ (fun _ : Fin 2 ↦ a))).card : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun h ↦ ⟨σ 0, funext fun i ↦ by fin_cases i <;> simp [h]⟩,
            fun ⟨a, ha⟩ ↦ by subst ha; rfl⟩
    _ = (Fintype.card d : ℂ) := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Every matrix tensor square `V ⊗ V` commutes with `Matrix.swapMatrix d`. -/
theorem commute_piKronecker_two_swapMatrix [Fintype d] (V : Matrix d d ℂ) :
    piKronecker (fun _ : Fin 2 ↦ V) * swapMatrix d =
      swapMatrix d * piKronecker (fun _ : Fin 2 ↦ V) := by
  ext σ τ
  simp only [Matrix.mul_apply, piKronecker_apply, swapMatrix_apply, swapPerm_iff, Fin.prod_univ_two]
  rw [Finset.sum_eq_single (fun i : Fin 2 ↦ τ (Equiv.swap 0 1 i)),
    Finset.sum_eq_single (fun i : Fin 2 ↦ σ (Equiv.swap 0 1 i))]
  · simp [mul_comm]
  · intro ρ _ hne
    simp [Ne.symm hne]
  · simp
  · intro ρ _ hne
    have hneq : (fun i : Fin 2 ↦ ρ (Equiv.swap 0 1 i)) ≠ τ := fun h ↦ hne <| by
      ext i
      have hi := congrFun h (Equiv.swap 0 1 i)
      simpa using hi
    simp [hneq]
  · simp

end SwapMatrix

/-! ### 2. Two-copy unitary commutant characterization -/

section TwoCopyCommutant

private def pythPhase : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I

private lemma star_pythPhase_mul_self : star pythPhase * pythPhase = 1 := by
  simp only [pythPhase, star_add, star_mul, Complex.star_def, star_div₀, star_ofNat, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

private lemma pythPhase_ne_one : pythPhase ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp [pythPhase] at this

private lemma pythPhase_sq_ne_one : pythPhase ^ 2 ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp only [pythPhase, sq, Complex.mul_im, Complex.add_im, Complex.div_ofNat_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_div, add_zero, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_self, Complex.one_im, Complex.add_re,
    Complex.div_ofNat_re] at this
  norm_num at this

private lemma pythPhase_sq_ne_self : pythPhase ^ 2 ≠ pythPhase := by
  intro h
  have := congrArg Complex.re h
  simp only [pythPhase, sq, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    sub_zero, add_zero, Complex.add_im, Complex.div_ofNat_im, zero_div, Complex.mul_im] at this
  norm_num at this

private lemma exists_perm_pair {d : Type*} {a₀ b₀ a b : d} (h0 : a₀ ≠ b₀) (h1 : a ≠ b) :
    ∃ p : Equiv.Perm d, p a₀ = a ∧ p b₀ = b := by
  classical
  let p₁ : Equiv.Perm d := Equiv.swap a₀ a
  let b₁ : d := p₁ b₀
  have hp₁a₀ : p₁ a₀ = a := Equiv.swap_apply_left a₀ a
  have hb₁a : b₁ ≠ a := fun h ↦ h0 (p₁.injective (h.trans hp₁a₀.symm)).symm
  let p : Equiv.Perm d := p₁.trans (Equiv.swap b₁ b)
  refine ⟨p, ?_, ?_⟩
  · simp [p, hp₁a₀, Equiv.swap_apply_of_ne_of_ne hb₁a.symm h1]
  · simp [p, b₁]

variable {d : Type*} [Fintype d] [DecidableEq d]

private def phaseDiagUnitary (u : d) : Matrix.unitaryGroup d ℂ :=
  ⟨diagonal fun x ↦ if x = u then pythPhase else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hct : (diagonal fun x : d ↦ if x = u then pythPhase else 1)ᴴ =
        diagonal fun x : d ↦ if x = u then star pythPhase else 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; by_cases hau : a = u <;> simp [hau]
      · simp [diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
    rw [hct, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hau : a = u
      · subst a
        simp only [diagonal_apply_eq, ↓reduceIte, one_apply_eq]
        rw [mul_comm]
        exact star_pythPhase_mul_self
      · simp [hau]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]⟩

private def permUnitary (p : Equiv.Perm d) : Matrix.unitaryGroup d ℂ :=
  ⟨Matrix.of fun a b ↦ if p a = b then (1 : ℂ) else 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
      star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (p a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hpab : p b ≠ p a := fun h ↦ hab (p.injective h).symm
        simp [hab, hpab]
    · intro x _ hne
      simp [Ne.symm hne]
    · simp⟩

private def rot345Unitary (a b : d) (hab : a ≠ b) : Matrix.unitaryGroup d ℂ :=
  ⟨Matrix.of fun x y ↦
      if x = a ∧ y = a then (3 / 5 : ℂ)
      else if x = a ∧ y = b then -(4 / 5 : ℂ)
      else if x = b ∧ y = a then (4 / 5 : ℂ)
      else if x = b ∧ y = b then (3 / 5 : ℂ)
      else if x ≠ a ∧ x ≠ b ∧ x = y then 1
      else 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_neg, star_div₀, star_ofNat, star_one, star_zero]
    by_cases hxa : x = a
    · subst x
      rw [Finset.sum_eq_add a b hab _ (by simp) (by simp)]
      · by_cases hya : y = a
        · subst y; simp [hab.symm]; norm_num
        · by_cases hyb : y = b
          · subst y; simp [hab, hab.symm]; norm_num
          · simp [hab, hab.symm, hya, hyb, Ne.symm hya]
      · intro z _ ⟨hza, hzb⟩
        simp [hza, hzb, Ne.symm hza]
    · by_cases hxb : x = b
      · subst x
        rw [Finset.sum_eq_add a b hab _ (by simp) (by simp)]
        · by_cases hya : y = a
          · subst y; simp [hab.symm]; norm_num
          · by_cases hyb : y = b
            · subst y; simp [hab, hab.symm]; norm_num
            · simp [hab, hab.symm, hya, hyb, Ne.symm hyb]
        · intro z _ ⟨hza, hzb⟩
          simp [hza, hzb, Ne.symm hzb]
      · rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst y; simp [hxa, hxb]
          · simp [hxa, hxb, hxy, Ne.symm hxy]
        · intro z _ hzx
          simp [hxa, hxb, Ne.symm hzx]
        · simp⟩

private lemma piKronecker_two_comm_perm {A : Matrix (Fin 2 → d) (Fin 2 → d) ℂ}
    (hA : ∀ V : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * A =
        A * piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)))
    (p : Equiv.Perm d) (σ τ : Fin 2 → d) :
    A (fun i ↦ p (σ i)) (fun i ↦ p (τ i)) = A σ τ := by
  have hp := congr_fun₂ (hA (permUnitary p)) σ (fun i ↦ p (τ i))
  have hlhs : (piKronecker (fun _ : Fin 2 ↦ (permUnitary p : Matrix d d ℂ)) * A)
      σ (fun i ↦ p (τ i)) = A (fun i ↦ p (σ i)) (fun i ↦ p (τ i)) := by
    simp only [Matrix.mul_apply, piKronecker_apply, Fin.prod_univ_two, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun i ↦ p (σ i))]
    · simp
    · intro ρ _ hne
      have hzero : (if p (σ 0) = ρ 0 then (1 : ℂ) else 0) *
          (if p (σ 1) = ρ 1 then 1 else 0) = 0 := by
        by_cases h0 : p (σ 0) = ρ 0
        · by_cases h1 : p (σ 1) = ρ 1
          · exact False.elim (hne (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))
          · simp [h1]
        · simp [h0]
      rw [hzero, zero_mul]
    · simp
  have hrhs : (A * piKronecker (fun _ : Fin 2 ↦ (permUnitary p : Matrix d d ℂ)))
      σ (fun i ↦ p (τ i)) = A σ τ := by
    simp only [Matrix.mul_apply, piKronecker_apply, Fin.prod_univ_two, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro ρ _ hne
      have hzero : (if p (ρ 0) = p (τ 0) then (1 : ℂ) else 0) *
          (if p (ρ 1) = p (τ 1) then 1 else 0) = 0 := by
        by_cases h0 : p (ρ 0) = p (τ 0)
        · by_cases h1 : p (ρ 1) = p (τ 1)
          · exact False.elim (hne (funext fun i ↦ by
              fin_cases i
              · exact p.injective h0
              · exact p.injective h1))
          · simp [h1]
        · simp [h0]
      rw [hzero, mul_zero]
    · simp
  rw [hlhs, hrhs] at hp
  exact hp

private lemma piKronecker_two_comm_support {A : Matrix (Fin 2 → d) (Fin 2 → d) ℂ}
    (hA : ∀ V : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * A =
        A * piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)))
    {σ τ : Fin 2 → d} (h0 : ¬(σ 0 = τ 0 ∧ σ 1 = τ 1)) (h1 : ¬(σ 0 = τ 1 ∧ σ 1 = τ 0)) :
    A σ τ = 0 := by
  have hdiag (u : d) :
      ((if σ 0 = u then pythPhase else 1) * (if σ 1 = u then pythPhase else 1) -
       (if τ 0 = u then pythPhase else 1) * (if τ 1 = u then pythPhase else 1)) * A σ τ = 0 := by
    have hV := congr_fun₂ (hA (phaseDiagUnitary u)) σ τ
    simp only [Matrix.mul_apply, piKronecker_apply, Fin.prod_univ_two, phaseDiagUnitary,
      diagonal_apply] at hV
    rw [Finset.sum_eq_single σ, Finset.sum_eq_single τ] at hV
    · simp only [↓reduceIte] at hV
      linear_combination hV
    · intro ρ _ hne
      have hzero : (if ρ 0 = τ 0 then (if ρ 0 = u then pythPhase else 1) else 0) *
          (if ρ 1 = τ 1 then (if ρ 1 = u then pythPhase else 1) else 0) = 0 := by
        by_cases ha : ρ 0 = τ 0
        · by_cases hb : ρ 1 = τ 1
          · exact False.elim (hne (funext fun i ↦ by fin_cases i <;> simp [ha, hb]))
          · simp [hb]
        · simp [ha]
      rw [hzero, mul_zero]
    · simp
    · intro ρ _ hne
      have hzero : (if σ 0 = ρ 0 then (if σ 0 = u then pythPhase else 1) else 0) *
          (if σ 1 = ρ 1 then (if σ 1 = u then pythPhase else 1) else 0) = 0 := by
        by_cases ha : σ 0 = ρ 0
        · by_cases hb : σ 1 = ρ 1
          · exact False.elim (hne (funext fun i ↦ by fin_cases i <;> simp [ha, hb]))
          · simp [hb]
        · simp [ha]
      rw [hzero, zero_mul]
    · simp
  by_cases hsame : σ 0 = σ 1
  · have hu := hdiag (σ 0)
    have hs1 : σ 1 = σ 0 := hsame.symm
    simp only [↓reduceIte, hs1] at hu
    by_cases ht0 : τ 0 = σ 0 <;> by_cases ht1 : τ 1 = σ 0
    · exfalso; apply h0; exact ⟨ht0.symm, hsame.symm.trans ht1.symm⟩
    · simp only [ht0, ht1, ↓reduceIte, mul_one, ← sq] at hu
      exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr pythPhase_sq_ne_self)
    · simp only [ht0, ht1, ↓reduceIte, one_mul, ← sq] at hu
      exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr pythPhase_sq_ne_self)
    · simp only [ht0, ht1, ↓reduceIte, mul_one] at hu
      rw [← sq] at hu
      exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr pythPhase_sq_ne_one)
  · have hu0 := hdiag (σ 0)
    have hu1 := hdiag (σ 1)
    by_cases ht00 : τ 0 = σ 0 <;> by_cases ht10 : τ 1 = σ 0
    · simp only [↓reduceIte, Ne.symm hsame, mul_one, ht00, ht10, ← sq] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left (sub_ne_zero.mpr pythPhase_sq_ne_self.symm)
    · by_cases ht11 : τ 1 = σ 1
      · exact False.elim (h0 ⟨ht00.symm, ht11.symm⟩)
      · have ht01 : τ 0 ≠ σ 1 := fun h ↦ hsame (ht00.symm.trans h)
        simp only [hsame, ↓reduceIte, one_mul, ht01, ht11, mul_one] at hu1
        exact (mul_eq_zero.mp hu1).resolve_left (sub_ne_zero.mpr pythPhase_ne_one)
    · by_cases ht01 : τ 0 = σ 1
      · exact False.elim (h1 ⟨ht10.symm, ht01.symm⟩)
      · have ht11 : τ 1 ≠ σ 1 := fun h ↦ hsame (ht10.symm.trans h)
        simp only [hsame, ↓reduceIte, one_mul, ht01, ht11, mul_one] at hu1
        exact (mul_eq_zero.mp hu1).resolve_left (sub_ne_zero.mpr pythPhase_ne_one)
    · simp only [↓reduceIte, Ne.symm hsame, mul_one, ht00, ht10] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left (sub_ne_zero.mpr pythPhase_ne_one)

/-- **Two-copy unitary commutant characterization:** a matrix `A : Matrix (Fin 2 → d) (Fin 2 → d) ℂ`
commutes with `V ⊗ V` for every `V : Matrix.unitaryGroup d ℂ` if and only if `A` lies in the
complex span of `1` and `Matrix.swapMatrix d`. -/
theorem commute_forall_unitaryGroup_piKronecker_two_iff
    {A : Matrix (Fin 2 → d) (Fin 2 → d) ℂ} :
    (∀ V : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * A =
        A * piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ))) ↔
      ∃ α β : ℂ, A = α • 1 + β • swapMatrix d := by
  refine ⟨fun hA ↦ ?_, fun ⟨α, β, h⟩ V ↦ ?_⟩
  · rcases isEmpty_or_nonempty d with hempty | hne
    · refine ⟨0, 0, ?_⟩
      ext σ τ
      exact False.elim (hempty.false (σ 0))
    · rcases subsingleton_or_nontrivial d with hsub | hnt
      · obtain ⟨a₀⟩ := hne
        refine ⟨A (fun _ ↦ a₀) (fun _ ↦ a₀), 0, ?_⟩
        ext σ τ
        have hσ : σ = fun _ ↦ a₀ := funext fun _ ↦ Subsingleton.elim _ _
        have hτ : τ = fun _ ↦ a₀ := funext fun _ ↦ Subsingleton.elim _ _
        subst hσ; subst hτ
        simp
      · obtain ⟨a₀, b₀, hab₀⟩ := hnt
        let f₀ : Fin 2 → d := fun i ↦ if i = 0 then a₀ else b₀
        let g₀ : Fin 2 → d := fun i ↦ if i = 0 then b₀ else a₀
        let cdiag : ℂ := A (fun _ ↦ a₀) (fun _ ↦ a₀)
        let α : ℂ := A f₀ f₀
        let β : ℂ := A f₀ g₀
        let B : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := A - α • 1 - β • swapMatrix d
        have hB_comm (V : Matrix.unitaryGroup d ℂ) :
            piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * B =
              B * piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) := by
          let VK := piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ))
          calc
            VK * (A - α • 1 - β • swapMatrix d)
              = VK * A - α • VK - β • (VK * swapMatrix d) := by
                  simp [VK, mul_sub]
            _ = A * VK - α • VK - β • (swapMatrix d * VK) := by
                  rw [hA V, commute_piKronecker_two_swapMatrix]
            _ = (A - α • 1 - β • swapMatrix d) * VK := by
                  simp [VK, sub_mul]
        have hB_entry (σ τ : Fin 2 → d) :
            B σ τ = if σ 0 = σ 1 ∧ τ = σ then cdiag - α - β else 0 := by
          by_cases h0 : σ 0 = τ 0 ∧ σ 1 = τ 1
          · have hστ : σ = τ := funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2]
            subst hστ
            by_cases hs : σ 0 = σ 1
            · have hσconst : σ = fun _ ↦ σ 0 := funext fun i ↦ by fin_cases i <;> simp [hs]
              have hAeq : A σ σ = cdiag := by
                have hp := piKronecker_two_comm_perm hA (Equiv.swap a₀ (σ 0))
                  (fun _ ↦ a₀) (fun _ ↦ a₀)
                have hsw : (fun i : Fin 2 ↦ Equiv.swap a₀ (σ 0) a₀) = σ := by
                  conv_rhs => rw [hσconst]
                  simp
                rw [hsw] at hp
                exact hp
              simp [B, hs, hAeq, swapMatrix_apply]
            · obtain ⟨p, hp0, hp1⟩ := exists_perm_pair hab₀ hs
              have hfp : (fun i ↦ p (f₀ i)) = σ := funext fun i ↦ by
                fin_cases i <;> simp [f₀, hp0, hp1]
              have hAeq : A σ σ = α := by
                rw [← hfp]
                exact piKronecker_two_comm_perm hA p f₀ f₀
              simp [B, hs, hAeq, swapMatrix_apply, Ne.symm hs]
          · by_cases h1 : σ 0 = τ 1 ∧ σ 1 = τ 0
            · have hs : σ 0 ≠ σ 1 := fun heq ↦ h0 ⟨heq.trans h1.2, heq.symm.trans h1.1⟩
              obtain ⟨p, hp0, hp1⟩ := exists_perm_pair hab₀ hs
              have hfp : (fun i ↦ p (f₀ i)) = σ := funext fun i ↦ by
                fin_cases i <;> simp [f₀, hp0, hp1]
              have hgp : (fun i ↦ p (g₀ i)) = τ := funext fun i ↦ by
                fin_cases i
                · simpa [g₀, hp1] using h1.2
                · simpa [g₀, hp0] using h1.1
              have hAeq : A σ τ = β := by
                rw [← hfp, ← hgp]
                exact piKronecker_two_comm_perm hA p f₀ g₀
              have hσne : σ ≠ τ := fun heq ↦ h0 ⟨by rw [heq], by rw [heq]⟩
              simp [B, hAeq, swapMatrix_apply, h1, hσne, hσne.symm]
            · have hA0 : A σ τ = 0 := piKronecker_two_comm_support hA h0 h1
              have hσne : σ ≠ τ := fun heq ↦ h0 ⟨by rw [heq], by rw [heq]⟩
              have heq_false : ¬(σ 0 = σ 1 ∧ τ = σ) := fun ⟨_, h⟩ ↦ hσne h.symm
              simp [B, hA0, hσne, swapMatrix_apply, h1, heq_false]
        let R := rot345Unitary a₀ b₀ hab₀
        have hR := congr_fun₂ (hB_comm R) (fun _ ↦ a₀) f₀
        have hR_lhs : (piKronecker (fun _ : Fin 2 ↦ (R : Matrix d d ℂ)) * B)
            (fun _ ↦ a₀) f₀ = 0 := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun ρ _ ↦ ?_
          have hfne : f₀ 0 ≠ f₀ 1 := by simp [f₀, hab₀]
          have hB0 : B ρ f₀ = 0 := by
            rw [hB_entry]
            split_ifs with h
            · exact False.elim (hfne (by rw [h.2, h.1]))
            · rfl
          rw [hB0, mul_zero]
        have hR_rhs : (B * piKronecker (fun _ : Fin 2 ↦ (R : Matrix d d ℂ)))
            (fun _ ↦ a₀) f₀ = (cdiag - α - β) * ((3 / 5 : ℂ) * -(4 / 5 : ℂ)) := by
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_single (fun _ ↦ a₀)]
          · rw [hB_entry]
            have hf0 : f₀ 0 = a₀ := by simp [f₀]
            have hf1 : f₀ 1 = b₀ := by simp [f₀]
            have hRaa : (R : Matrix d d ℂ) a₀ a₀ = (3 / 5 : ℂ) := by
              simp [R, rot345Unitary]
            have hRab : (R : Matrix d d ℂ) a₀ b₀ = -(4 / 5 : ℂ) := by
              simp [R, rot345Unitary, hab₀.symm]
            simp [piKronecker_apply, Fin.prod_univ_two, hf0, hf1, hRaa, hRab]
          · intro ρ _ hne
            have hzero : B (fun _ ↦ a₀) ρ = 0 := by
              rw [hB_entry]
              simp [hne]
            rw [hzero, zero_mul]
          · simp
        rw [hR_lhs, hR_rhs] at hR
        have hcoeff : (cdiag - α - β) = 0 :=
          (mul_eq_zero.mp hR.symm).resolve_right (by norm_num)
        refine ⟨α, β, ?_⟩
        ext σ τ
        have hB0 : B σ τ = 0 := by rw [hB_entry, hcoeff]; simp
        have hsub : A σ τ - α * (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) σ τ -
            β * swapMatrix d σ τ = 0 := hB0
        calc
          A σ τ = (A σ τ - α * (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) σ τ -
              β * swapMatrix d σ τ) + (α • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) +
                β • swapMatrix d) σ τ := by
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
          _ = (α • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) + β • swapMatrix d) σ τ := by
              rw [hsub, zero_add]
  · subst h
    simp [mul_add, add_mul, commute_piKronecker_two_swapMatrix]

end TwoCopyCommutant

/-! ### 3. Second-moment Haar twirl and 4-index Weingarten formula -/

section SecondMomentHaar

variable {d : Type*} [Fintype d] [DecidableEq d]

private def swapMulTraceCLM (m : Type*) [Fintype m] [DecidableEq m]
    (F : Matrix m m ℂ) : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (F * X).trace
      map_add' := fun X Y ↦ by simp [mul_add]
      map_smul' := fun c X ↦ by simp }
    (Fintype.card m * ‖F‖) fun X ↦ by
      change ‖(F * X).trace‖ ≤ (Fintype.card m * ‖F‖) * ‖X‖
      calc
        ‖(F * X).trace‖ ≤ (Fintype.card m : ℝ) * ‖F * X‖ := norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (Fintype.card m : ℝ) * (‖F‖ * ‖X‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul F X) (Nat.cast_nonneg _)
        _ = (Fintype.card m * ‖F‖) * ‖X‖ := by ring

private lemma swapMulTraceCLM_apply (m : Type*) [Fintype m] [DecidableEq m]
    (F X : Matrix m m ℂ) : swapMulTraceCLM m F X = (F * X).trace := rfl

private lemma trace_swapMatrix_haarTensorTwirl_two (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    (swapMatrix d * haarTensorTwirl 2 O).trace = (swapMatrix d * O).trace := by
  have hint := integrable_unitaryGroup_piKronecker_conj (d := d) 2 O
  have hcomm := (swapMulTraceCLM (Fin 2 → d) (swapMatrix d)).integral_comp_comm hint
  have hcomm' : (swapMatrix d * haarTensorTwirl 2 O).trace =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (swapMatrix d * (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ)).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    rw [haarTensorTwirl_def, ← swapMulTraceCLM_apply, ← hcomm]
    rfl
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      (swapMatrix d * (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ)).trace) =
      fun _ : Matrix.unitaryGroup d ℂ ↦ (swapMatrix d * O).trace := by
    funext U
    have hU : (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ *
        piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) = 1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      have hU1 : (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) = fun _ ↦ 1 := by
        funext _; rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property]
      rw [hU1, piKronecker_one]
    calc
      (swapMatrix d * (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ)).trace
        = ((swapMatrix d * piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ))) * O *
            (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * swapMatrix d) * O *
            (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ).trace := by
            rw [← commute_piKronecker_two_swapMatrix]
      _ = ((piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ *
            (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * swapMatrix d * O)).trace := by
            rw [trace_mul_comm]
      _ = (((piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ *
            piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ))) * swapMatrix d * O).trace := by
            simp only [Matrix.mul_assoc]
      _ = (swapMatrix d * O).trace := by
            rw [hU, Matrix.one_mul]
  rw [hcomm', hfun, integral_const, probReal_univ, one_smul]

private lemma trace_haarTensorTwirl_two (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    (haarTensorTwirl 2 O).trace = O.trace := by
  have hint := integrable_unitaryGroup_piKronecker_conj (d := d) 2 O
  have hcomm := (swapMulTraceCLM (Fin 2 → d) 1).integral_comp_comm hint
  have hcomm' : (haarTensorTwirl 2 O).trace =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    rw [← Matrix.one_mul (haarTensorTwirl 2 O), haarTensorTwirl_def, ← swapMulTraceCLM_apply,
      ← hcomm]
    simp_rw [swapMulTraceCLM_apply, Matrix.one_mul]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ).trace) =
      fun _ : Matrix.unitaryGroup d ℂ ↦ O.trace := by
    funext U
    have hU : (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ *
        piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) = 1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      have hU1 : (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) = fun _ ↦ 1 := by
        funext _; rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property]
      rw [hU1, piKronecker_one]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hcomm', hfun, integral_const, probReal_univ, one_smul]

/-- **Second-moment Haar twirl when `Fintype.card d = 1`:** `haarTensorTwirl 2 O = O`. -/
theorem haarTensorTwirl_two_eq_of_card_eq_one (hd : Fintype.card d = 1)
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    haarTensorTwirl 2 O = O := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hd
  have h1 : haarTensorTwirl 2 O (fun _ ↦ a) (fun _ ↦ a) = O (fun _ ↦ a) (fun _ ↦ a) := by
    have htr := trace_haarTensorTwirl_two O
    simp only [trace, diag_apply] at htr
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ a),
      Finset.sum_eq_single (fun _ : Fin 2 ↦ a)] at htr
    · exact htr
    · intro σ _ hne; exact False.elim (hne (funext fun i ↦ ha (σ i)))
    · simp
    · intro σ _ hne; exact False.elim (hne (funext fun i ↦ ha (σ i)))
    · simp
  ext σ τ
  have hσ : σ = fun _ ↦ a := funext fun i ↦ ha (σ i)
  have hτ : τ = fun _ ↦ a := funext fun i ↦ ha (τ i)
  subst hσ; subst hτ; exact h1

/-- **Second-moment Haar depolarization formula (two-copy Weingarten projection):** for
`2 ≤ Fintype.card d`, the 2-fold Haar twirl of any `O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ` is
the exact linear combination of `1` and `Matrix.swapMatrix d` determined by `O.trace` and
`(Matrix.swapMatrix d * O).trace`. -/
private theorem haarTensorTwirl_two_eq (hd : 2 ≤ Fintype.card d)
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    haarTensorTwirl 2 O =
      (((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ * (O.trace - (Fintype.card d : ℂ)⁻¹ *
          (swapMatrix d * O).trace)) • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) +
        (((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ * ((swapMatrix d * O).trace - (Fintype.card d : ℂ)⁻¹ *
          O.trace)) • swapMatrix d := by
  have hcomm : ∀ V : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * haarTensorTwirl 2 O =
        haarTensorTwirl 2 O * piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) := by
    intro V
    have hconj := unitary_piKronecker_conj_haarTensorTwirl 2 O V
    have hV : (piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)))ᴴ *
        piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) = 1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      have hU1 : (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)) = fun _ ↦ 1 := by
        funext _; rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem V.property]
      rw [hU1, piKronecker_one]
    let VK := piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ))
    calc
      VK * haarTensorTwirl 2 O
        = VK * haarTensorTwirl 2 O * 1 := (Matrix.mul_one _).symm
      _ = VK * haarTensorTwirl 2 O * (VKᴴ * VK) := by rw [hV]
      _ = (VK * haarTensorTwirl 2 O * VKᴴ) * VK := by simp only [Matrix.mul_assoc]
      _ = haarTensorTwirl 2 O * VK := by rw [hconj]
  obtain ⟨α, β, hT⟩ := commute_forall_unitaryGroup_piKronecker_two_iff.mp hcomm
  have htr1 : α * (Fintype.card d : ℂ) ^ 2 + β * (Fintype.card d : ℂ) = O.trace := by
    have h := trace_haarTensorTwirl_two O
    rw [hT, trace_add, trace_smul, trace_smul, trace_one, trace_swapMatrix,
      Fintype.card_fun, Fintype.card_fin] at h
    simpa [smul_eq_mul, Nat.cast_pow] using h
  have htr2 : α * (Fintype.card d : ℂ) + β * (Fintype.card d : ℂ) ^ 2 =
      (swapMatrix d * O).trace := by
    have h := trace_swapMatrix_haarTensorTwirl_two O
    rw [hT, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, swapMatrix_mul_self,
      trace_add, trace_smul, trace_smul, trace_swapMatrix, trace_one,
      Fintype.card_fun, Fintype.card_fin] at h
    simpa [smul_eq_mul, Nat.cast_pow] using h
  have hd_ne : (Fintype.card d : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card d ≠ 0)
  have hd2_ne : (Fintype.card d : ℂ) ^ 2 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (Fintype.card d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd
      nlinarith
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, Complex.one_re, Complex.zero_re] at hre
    linarith [show (Fintype.card d : ℝ) * Fintype.card d = (Fintype.card d : ℝ) ^ 2 by ring]
  have hα : α = ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
      (O.trace - (Fintype.card d : ℂ)⁻¹ * (swapMatrix d * O).trace) := by
    field_simp [hd_ne, hd2_ne]
    linear_combination (Fintype.card d : ℂ) * htr1 - htr2
  have hβ : β = ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
      ((swapMatrix d * O).trace - (Fintype.card d : ℂ)⁻¹ * O.trace) := by
    field_simp [hd_ne, hd2_ne]
    linear_combination (Fintype.card d : ℂ) * htr2 - htr1
  rw [hT, hα, hβ]

private def entryTwoCLM (m : Type*) [Fintype m] [DecidableEq m] (σ τ : Fin 2 → m) :
    Matrix (Fin 2 → m) (Fin 2 → m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M σ τ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M σ τ‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact norm_apply_le_l2_opNorm M σ τ

/-- **Four-index second-moment Weingarten formula on `U(d)`:** for `2 ≤ Fintype.card d` and any
indices `i, j, k, l, m, n, p, q : d`,
`∫ U, U i j * U k l * star (U m n) * star (U p q) ∂haarProb` equals
`(|d|^2 - 1)⁻¹ * ((δ_{im} δ_{jn} δ_{kp} δ_{lq} + δ_{ip} δ_{jq} δ_{km} δ_{ln}) -`
`|d|⁻¹ * (δ_{im} δ_{jq} δ_{kp} δ_{ln} + δ_{ip} δ_{jn} δ_{km} δ_{lq}))`. -/
theorem integral_unitaryGroup_entry_mul_conj (hd : 2 ≤ Fintype.card d)
    (i j k l m n p q : d) :
    (∫ U : Matrix.unitaryGroup d ℂ,
        (U : Matrix d d ℂ) i j * (U : Matrix d d ℂ) k l *
          star ((U : Matrix d d ℂ) m n) * star ((U : Matrix d d ℂ) p q)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
        (((if i = m ∧ k = p then (1 : ℂ) else 0) * (if j = n ∧ l = q then 1 else 0) +
          (if i = p ∧ k = m then 1 else 0) * (if j = q ∧ l = n then 1 else 0)) -
         (Fintype.card d : ℂ)⁻¹ *
          ((if i = m ∧ k = p then 1 else 0) * (if j = q ∧ l = n then 1 else 0) +
           (if i = p ∧ k = m then 1 else 0) * (if j = n ∧ l = q then 1 else 0))) := by
  let σ₀ : Fin 2 → d := fun r ↦ if r = 0 then j else l
  let τ₀ : Fin 2 → d := fun r ↦ if r = 0 then n else q
  let σ₁ : Fin 2 → d := fun r ↦ if r = 0 then i else k
  let τ₁ : Fin 2 → d := fun r ↦ if r = 0 then m else p
  let O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := Matrix.single σ₀ τ₀ 1
  have hcomm := (entryTwoCLM d σ₁ τ₁).integral_comp_comm
    (integrable_unitaryGroup_piKronecker_conj 2 O)
  have hLHS :
      (∫ U : Matrix.unitaryGroup d ℂ,
        (U : Matrix d d ℂ) i j * (U : Matrix d d ℂ) k l *
          star ((U : Matrix d d ℂ) m n) * star ((U : Matrix d d ℂ) p q)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = (haarTensorTwirl 2 O) σ₁ τ₁ := by
    rw [haarTensorTwirl_def]
    change _ = (entryTwoCLM d σ₁ τ₁) _
    rw [← hcomm]
    congr 1
    funext U
    change _ = (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
      (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ) σ₁ τ₁
    simp only [O, Matrix.mul_apply, piKronecker_apply, conjTranspose_apply, Fin.prod_univ_two,
      Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single τ₀]
    · rw [Finset.sum_eq_single σ₀]
      · simp [σ₀, τ₀, σ₁, τ₁, mul_assoc]
      · intro ρ _ hne; simp [Ne.symm hne]
      · simp
    · intro ρ _ hne
      have hzero : ∑ a : Fin 2 → d,
          (if σ₀ = a ∧ τ₀ = ρ then
            (U : Matrix d d ℂ) (σ₁ 0) (a 0) * (U : Matrix d d ℂ) (σ₁ 1) (a 1) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hne]
      rw [hzero, zero_mul]
    · simp
  have htrO : O.trace = if j = n ∧ l = q then 1 else 0 := by
    simp only [O, trace, diag_apply, Matrix.single_apply]
    by_cases h : σ₀ = τ₀
    · rw [Finset.sum_eq_single σ₀]
      · have hj : j = n := by simpa [σ₀, τ₀] using congrFun h 0
        have hl : l = q := by simpa [σ₀, τ₀] using congrFun h 1
        simp [hj, hl, h.symm]
      · intro x _ hne; simp [Ne.symm hne]
      · simp
    · have hne : ¬(j = n ∧ l = q) := fun ⟨hj, hl⟩ ↦ h <| funext fun r ↦ by
        fin_cases r <;> simp [σ₀, τ₀, hj, hl]
      rw [Finset.sum_eq_zero]
      · simp [hne]
      · intro x _
        split_ifs with hx
        · exact False.elim (h (hx.1.trans hx.2.symm))
        · rfl
  have htrFO : (swapMatrix d * O).trace = if j = q ∧ l = n then 1 else 0 := by
    simp only [O, trace, diag_apply, Matrix.mul_apply, swapMatrix_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single τ₀]
    · rw [Finset.sum_eq_single σ₀]
      · have hiff : (τ₀ 0 = σ₀ 1 ∧ τ₀ 1 = σ₀ 0) ↔ (j = q ∧ l = n) := by
          simp [σ₀, τ₀, eq_comm, and_comm]
        simp [hiff]
      · intro x _ hne; simp [Ne.symm hne]
      · simp
    · intro x _ hne
      have hz : ∑ y : Fin 2 → d, swapMatrix d x y *
          (if σ₀ = y ∧ τ₀ = x then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hne]
      exact hz
    · simp
  have h1_apply : (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) σ₁ τ₁ =
      if i = m ∧ k = p then 1 else 0 := by
    simp only [Matrix.one_apply]
    have hiff : σ₁ = τ₁ ↔ i = m ∧ k = p := ⟨fun h ↦ ⟨by simpa [σ₁, τ₁] using congrFun h 0,
      by simpa [σ₁, τ₁] using congrFun h 1⟩,
      fun ⟨h1, h2⟩ ↦ funext fun r ↦ by fin_cases r <;> simp [σ₁, τ₁, h1, h2]⟩
    simp [hiff]
  have hF_apply : swapMatrix d σ₁ τ₁ = if i = p ∧ k = m then 1 else 0 := by
    simp [swapMatrix_apply, σ₁, τ₁]
  rw [hLHS, haarTensorTwirl_two_eq hd O, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, htrO, htrFO, h1_apply, hF_apply]
  ring

end SecondMomentHaar

/-! ### 4. Haar trace moments -/

section HaarTraceMoments

variable {d : Type*} [Fintype d] [DecidableEq d]

private def traceMulCLM (m : Type*) [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (X * A).trace
      map_add' := fun X Y ↦ by simp [add_mul]
      map_smul' := fun c X ↦ by simp }
    (Fintype.card m * ‖A‖) fun X ↦ by
      change ‖(X * A).trace‖ ≤ (Fintype.card m * ‖A‖) * ‖X‖
      calc
        ‖(X * A).trace‖ ≤ (Fintype.card m : ℝ) * ‖X * A‖ := norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (Fintype.card m : ℝ) * (‖X‖ * ‖A‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul X A) (Nat.cast_nonneg _)
        _ = (Fintype.card m * ‖A‖) * ‖X‖ := by ring

private lemma traceMulCLM_apply (m : Type*) [Fintype m] [DecidableEq m]
    (A X : Matrix m m ℂ) : traceMulCLM m A X = (X * A).trace := rfl

/-- **First-moment Haar trace formula:** for a nonempty finite index type `d` and any
`ρ A : Matrix d d ℂ`,
`∫ U, (U * ρ * Uᴴ * A).trace ∂haarProb = |d|⁻¹ * ρ.trace * A.trace`. -/
theorem integral_unitaryGroup_trace_conj_mul [Nonempty d] (ρ A : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * A).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (Fintype.card d : ℂ)⁻¹ * ρ.trace * A.trace := by
  have hint := integrable_unitaryGroup_conj (d := d) ρ
  have hcomm := (traceMulCLM d A).integral_comp_comm hint
  have hLHS : (∫ U : Matrix.unitaryGroup d ℂ,
      ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * A).trace
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (haarTwirl ρ * A).trace := by
    rw [haarTwirl_def, ← traceMulCLM_apply d A, ← hcomm]
    rfl
  rw [hLHS, haarTwirl_eq_trace_smul_one, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    smul_eq_mul, div_eq_mul_inv]
  ring

omit [DecidableEq d] in
private lemma trace_piKronecker_two (X Y : Matrix d d ℂ) :
    (piKronecker (fun r : Fin 2 ↦ if r = 0 then X else Y)).trace = X.trace * Y.trace := by
  rw [trace_piKronecker, Fin.prod_univ_two]
  simp

private lemma trace_swapMatrix_mul_piKronecker_two (X Y : Matrix d d ℂ) :
    (swapMatrix d * piKronecker (fun r : Fin 2 ↦ if r = 0 then X else Y)).trace =
      (X * Y).trace := by
  have hterm (σ : Fin 2 → d) :
      (∑ ρ : Fin 2 → d, swapMatrix d σ ρ *
        piKronecker (fun r : Fin 2 ↦ if r = 0 then X else Y) ρ σ) =
        X (σ 1) (σ 0) * Y (σ 0) (σ 1) := by
    simp only [swapMatrix_apply, swapPerm_iff, piKronecker_apply, Fin.prod_univ_two, Fin.isValue,
      ↓reduceIte, Fin.one_eq_zero_iff]
    rw [Finset.sum_eq_single (fun i : Fin 2 ↦ σ (Equiv.swap 0 1 i))]
    · simp
    · intro ρ _ hne; simp [Ne.symm hne]
    · simp
  simp only [trace, diag_apply, Matrix.mul_apply, hterm]
  let e : (Fin 2 → d) ≃ d × d := ⟨fun σ ↦ (σ 1, σ 0), fun p r ↦ if r = 0 then p.2 else p.1,
    fun σ ↦ funext fun r ↦ by fin_cases r <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm]
  simp [e, Fintype.sum_prod_type]

/-- **Second-moment Haar bilinear trace formula:** for `2 ≤ Fintype.card d` and any
`ρ A B : Matrix d d ℂ`, the Haar integral of `(U * ρ * Uᴴ * A).trace * (U * ρ * Uᴴ * B).trace`
equals the exact Weingarten combination of `(ρ.trace)^2`, `(ρ * ρ).trace`, `A.trace * B.trace`,
and `(A * B).trace`. -/
theorem integral_unitaryGroup_trace_conj_mul_sq (hd : 2 ≤ Fintype.card d) (ρ A B : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * A).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * B).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
        ((ρ.trace ^ 2 - (Fintype.card d : ℂ)⁻¹ * (ρ * ρ).trace) * (A.trace * B.trace) +
         ((ρ * ρ).trace - (Fintype.card d : ℂ)⁻¹ * ρ.trace ^ 2) * (A * B).trace) := by
  let ρ2 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := piKronecker fun _ : Fin 2 ↦ ρ
  let AB : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := piKronecker fun r : Fin 2 ↦ if r = 0 then A else B
  have hint := integrable_unitaryGroup_piKronecker_conj (d := d) 2 ρ2
  have hcomm := (traceMulCLM (Fin 2 → d) AB).integral_comp_comm hint
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      ((piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * ρ2 *
        (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ) * AB).trace) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * A).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * B).trace := by
    funext U
    rw [piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul, piKronecker_mul,
      trace_piKronecker, Fin.prod_univ_two]
    simp
  have hLHS :
      (∫ U : Matrix.unitaryGroup d ℂ,
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * A).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * B).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = (haarTensorTwirl 2 ρ2 * AB).trace := by
    rw [haarTensorTwirl_def, ← traceMulCLM_apply (Fin 2 → d) AB, ← hcomm]
    simp_rw [traceMulCLM_apply, hfun]
  have hρ2_tr : ρ2.trace = ρ.trace ^ 2 := by
    rw [show ρ2 = piKronecker (fun r : Fin 2 ↦ if r = 0 then ρ else ρ) from by
      ext σ τ; simp [ρ2], trace_piKronecker_two, sq]
  have hFρ2_tr : (swapMatrix d * ρ2).trace = (ρ * ρ).trace := by
    rw [show ρ2 = piKronecker (fun r : Fin 2 ↦ if r = 0 then ρ else ρ) from by
      ext σ τ; simp [ρ2], trace_swapMatrix_mul_piKronecker_two]
  rw [hLHS, haarTensorTwirl_two_eq hd ρ2, add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    hρ2_tr, hFρ2_tr, trace_piKronecker_two, trace_swapMatrix_mul_piKronecker_two]
  ring

/-- **Pure-state second-moment Haar trace identity:** for any nonempty finite `d` and any pure
matrix `ρ : Matrix d d ℂ` (`ρ.IsHermitian`, `ρ.trace = 1`, `ρ * ρ = ρ`) and any `M : Matrix d d ℂ`,
`∫ U, ‖(U * ρ * Uᴴ * M).trace‖ ^ 2 ∂haarProb = (|d| * (|d| + 1))⁻¹ * (Re Tr(Mᴴ M) + ‖Tr M‖ ^ 2)`.
-/
theorem integral_unitaryGroup_normSq_trace_conj_mul [Nonempty d]
    {ρ : Matrix d d ℂ} (hρH : ρ.IsHermitian) (hρtr : ρ.trace = 1) (hρidem : ρ * ρ = ρ)
    (M : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
        ‖((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ *
        (RCLike.re (Mᴴ * M).trace + ‖M.trace‖ ^ 2) := by
  have hnorm_eq (U : Matrix.unitaryGroup d ℂ) :
      (‖((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2 : ℂ) =
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * Mᴴ).trace := by
    rw [← Complex.mul_conj', ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρH.eq]
    congr 1
    rw [trace_mul_comm Mᴴ]
    simp only [Matrix.mul_assoc]
  have hint_real : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      ‖((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2)
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_, by
      refine Continuous.pow ?_ 2
      exact Continuous.norm <|
        ((continuous_subtypeVal.mul continuous_const).mul
          continuous_subtypeVal.matrix_conjTranspose).mul continuous_const |>.matrix_trace⟩
  have hre : (∫ U : Matrix.unitaryGroup d ℂ,
      ‖((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      Complex.re (∫ U : Matrix.unitaryGroup d ℂ,
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * Mᴴ).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := by
    have hc := Complex.ofRealCLM.integral_comp_comm hint_real
    have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
        (‖((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2 : ℂ)) =
        fun U : Matrix.unitaryGroup d ℂ ↦
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace *
            ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * Mᴴ).trace := funext hnorm_eq
    change _ = Complex.re _
    rw [← hfun]
    simpa [Complex.ofRealCLM_apply] using (congrArg Complex.re hc).symm
  rw [hre]
  rcases Nat.lt_trichotomy (Fintype.card d) 1 with h0 | h1 | hgt
  · exact absurd h0 (Nat.not_lt.mpr Fintype.card_pos)
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1
    have hρ1 : ρ = 1 := by
      ext i j
      rw [ha i, ha j]
      simp only [Matrix.one_apply, ↓reduceIte]
      have htr : ρ.trace = ρ a a := by
        simp only [trace, diag_apply]
        rw [Finset.sum_eq_single a]
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
      rw [← htr, hρtr]
    have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
        ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * M).trace *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ * Mᴴ).trace) =
        fun _ ↦ M.trace * Mᴴ.trace := by
      funext U
      have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
        rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.property]
      simp_rw [hρ1, Matrix.mul_one, hUU, Matrix.one_mul]
    rw [hfun, integral_const, probReal_univ, one_smul]
    have htrM : Mᴴ.trace = star M.trace := trace_conjTranspose M
    have hMM : (Mᴴ * M).trace = (‖M.trace‖ ^ 2 : ℂ) := by
      have hid : Mᴴ * M = (M.trace * Mᴴ.trace) • (1 : Matrix d d ℂ) := by
        ext i j
        rw [ha i, ha j]
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one, trace, diag_apply]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single a, Finset.sum_eq_single a]
        · rw [mul_comm]
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
      rw [hid, trace_smul, trace_one, h1, Nat.cast_one, smul_eq_mul, mul_one, htrM,
        Complex.star_def, Complex.mul_conj']
    rw [h1, Nat.cast_one, hMM, htrM, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      RCLike.re_to_complex, Complex.ofReal_re]
    norm_num
    ring
  · have hd2 : 2 ≤ Fintype.card d := Nat.succ_le_of_lt hgt
    rw [integral_unitaryGroup_trace_conj_mul_sq hd2 ρ M Mᴴ, hρidem, hρtr]
    have hd_ne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdp1_ne : (Fintype.card d : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card d : ℝ) + 1 := by positivity
      intro h; exact absurd (congrArg Complex.re h) (by simpa using this.ne')
    have hdm1_ne : (Fintype.card d : ℂ) - 1 ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd2
        linarith
      intro h; exact absurd (congrArg Complex.re h) (by simpa using this.ne')
    have hsimp :
        ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
          (((1 : ℂ) ^ 2 - (Fintype.card d : ℂ)⁻¹ * 1) * (M.trace * Mᴴ.trace) +
            ((1 : ℂ) - (Fintype.card d : ℂ)⁻¹ * (1 : ℂ) ^ 2) * (M * Mᴴ).trace) =
        ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹ *
          ((Mᴴ * M).trace + M.trace * Mᴴ.trace) := by
      rw [trace_mul_comm M Mᴴ,
        show (Fintype.card d : ℂ) ^ 2 - 1 =
          ((Fintype.card d : ℂ) - 1) * ((Fintype.card d : ℂ) + 1) by ring]
      field_simp [hd_ne, hdp1_ne, hdm1_ne]
      ring
    rw [hsimp, trace_conjTranspose, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have hreal : ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹ =
        ((((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, RCLike.re_to_complex]

end HaarTraceMoments

end Matrix
