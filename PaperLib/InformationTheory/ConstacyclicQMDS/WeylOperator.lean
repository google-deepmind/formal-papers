module

public import PaperLib.InformationTheory.ConstacyclicQMDS.QuantumCode
public import PaperLib.InformationTheory.Coding.SymplecticCode

import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-Field Heisenberg–Weyl Operator Algebra on Qudit Spaces

This module develops the unitary `n`-qudit Heisenberg–Weyl operator algebra over a finite field
`F` on `QuditSpace F ι = EuclideanSpace ℂ (ι → F)`:

1. **Unitary Weyl operators and symplectic commutation** (`QuantumInformation.weylOp`,
   `QuantumInformation.weylOp_mul`, `QuantumInformation.adjoint_weylOp`,
   `QuantumInformation.weylOp_conj`,
   `QuantumInformation.commute_weylOp_of_symplecticForm_eq_zero`).
2. **Trace orthogonality and local operator synthesis**
   (`QuantumInformation.sum_diag_opMat_weylOp`, `QuantumInformation.isSupportedOn_weylOp`,
   `QuantumInformation.localKetBra_eq_sum_weylOp`): `Tr(W(w)) = 0` for `w ≠ 0`, support of
   `W(w)` on `symplecticSupp w`, and explicit expansion of every local basis operator
   `localKetBra T u v` in terms of `weylOp` supported on `T`.

## Main declarations

- `QuantumInformation.weylOp`, `QuantumInformation.weylOp_apply_ofLp`
- `QuantumInformation.weylOp_mul`, `QuantumInformation.adjoint_weylOp`
- `QuantumInformation.weylOp_conj`,
  `QuantumInformation.commute_weylOp_of_symplecticForm_eq_zero`
- `QuantumInformation.sum_diag_opMat_weylOp`, `QuantumInformation.isSupportedOn_weylOp`
- `QuantumInformation.extZeroOn`, `QuantumInformation.localKetBra_eq_sum_weylOp`
-/

@[expose] public section

open Finset Matrix BigOperators
open scoped InnerProductSpace

namespace QuantumInformation

open PaperLib.QuantumInformation

section HeisenbergWeylAlgebra

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- **Heisenberg–Weyl operator** `W(x, z)` on `QuditSpace F ι` acting by
`(W(x, z) ψ)(y) = χ(z ⬝ᵥ y) * ψ(y + x)` where `χ = AddChar.FiniteField.stdAddChar F`. -/
noncomputable def weylOp (w : (ι → F) × (ι → F)) : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  matOp fun y y' ↦ if y' = y + w.1 then AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ y) else 0

/-- Coordinate action of `weylOp w` on `ψ : QuditSpace F ι`. -/
@[simp]
theorem weylOp_apply_ofLp (w : (ι → F) × (ι → F)) (ψ : QuditSpace F ι) (y : ι → F) :
    (weylOp w ψ).ofLp y = AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ y) * ψ.ofLp (y + w.1) := by
  rw [weylOp, matOp_apply, Finset.sum_eq_single_of_mem (y + w.1) (Finset.mem_univ _)]
  · simp
  · intro y' _ hne; simp [hne]

/-- At `w = 0`, `weylOp 0` is `1` (`LinearMap.id`). -/
@[simp]
theorem weylOp_zero : weylOp (0 : (ι → F) × (ι → F)) = 1 := by
  ext ψ y
  simp [weylOp_apply_ofLp]

/-- Multiplication law `weylOp u * weylOp v = χ(v.2 ⬝ᵥ u.1) • weylOp (u + v)`. -/
theorem weylOp_mul (u v : (ι → F) × (ι → F)) :
    weylOp u * weylOp v = AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ u.1) • weylOp (u + v) := by
  ext ψ y
  change (weylOp u (weylOp v ψ)).ofLp y = _
  rw [weylOp_apply_ofLp, weylOp_apply_ofLp, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, weylOp_apply_ofLp]
  have hadd : y + u.1 + v.1 = y + (u + v).1 := by
    ext i; simp [add_assoc]
  rw [hadd]
  have hphase : AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ y) *
      AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ (y + u.1)) =
      AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ u.1) *
      AddChar.FiniteField.stdAddChar F ((u + v).2 ⬝ᵥ y) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Prod.snd_add, dotProduct_add, add_dotProduct]
    ring
  calc AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ y) *
        (AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ (y + u.1)) * ψ.ofLp (y + (u + v).1))
      = (AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ y) *
          AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ (y + u.1))) *
          ψ.ofLp (y + (u + v).1) := (mul_assoc _ _ _).symm
    _ = AddChar.FiniteField.stdAddChar F (v.2 ⬝ᵥ u.1) *
          (AddChar.FiniteField.stdAddChar F ((u + v).2 ⬝ᵥ y) *
            ψ.ofLp (y + (u + v).1)) := by rw [hphase, mul_assoc]

/-- Complex conjugate of `AddChar.FiniteField.stdAddChar K a` equals evaluation at `-a`. -/
theorem star_stdAddChar_apply {K : Type*} [Field K] [Finite K] (a : K) :
    star (AddChar.FiniteField.stdAddChar K a) = AddChar.FiniteField.stdAddChar K (-a) := by
  let _ := Fintype.ofFinite K
  have hchar : 0 < ringChar K := (CharP.char_is_prime K (ringChar K)).pos
  rw [RCLike.star_def, AddChar.starComp_apply hchar, AddChar.inv_apply]

/-- Adjoint formula `LinearMap.adjoint (weylOp u) = χ(u.2 ⬝ᵥ u.1) • weylOp (-u)`. -/
theorem adjoint_weylOp (u : (ι → F) × (ι → F)) :
    LinearMap.adjoint (weylOp u) =
      AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ u.1) • weylOp (-u) := by
  refine opMat_ext fun y y' ↦ ?_
  have hsmul : opMat (AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ u.1) • weylOp (-u)) y y' =
      AddChar.FiniteField.stdAddChar F (u.2 ⬝ᵥ u.1) * opMat (weylOp (-u)) y y' :=
    opMat_smul _ _ _ _
  rw [opMat_adjoint, hsmul]
  simp only [weylOp, opMat_matOp]
  by_cases hy : y = y' + u.1
  · have hy' : y' = y + (-u).1 := by
      rw [hy]; ext i; simp
    rw [if_ctx_congr (Iff.of_eq (eq_true hy)) (fun _ ↦ rfl) (fun _ ↦ rfl),
      if_ctx_congr (Iff.of_eq (eq_true hy')) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp only [↓reduceIte, star_stdAddChar_apply, Prod.snd_neg, neg_dotProduct]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [hy, dotProduct_add]
    abel
  · have hy' : y' ≠ y + -u.1 := fun h ↦ hy (by rw [h]; ext i; simp)
    simp only [Prod.fst_neg, hy, hy', ↓reduceIte, star_zero, mul_zero]

/-- Unitarity `LinearMap.adjoint (weylOp u) * weylOp u = 1`. -/
@[simp]
theorem adjoint_mul_weylOp (u : (ι → F) × (ι → F)) :
    LinearMap.adjoint (weylOp u) * weylOp u = 1 := by
  rw [adjoint_weylOp, smul_mul_assoc, weylOp_mul, smul_smul, ← AddChar.map_add_eq_mul]
  have h0 : u.2 ⬝ᵥ u.1 + u.2 ⬝ᵥ (-u).1 = 0 := by simp
  rw [h0, AddChar.map_zero_eq_one, one_smul, neg_add_cancel, weylOp_zero]

/-- Unitarity `weylOp u * LinearMap.adjoint (weylOp u) = 1`. -/
@[simp]
theorem weylOp_mul_adjoint (u : (ι → F) × (ι → F)) :
    weylOp u * LinearMap.adjoint (weylOp u) = 1 := by
  rw [adjoint_weylOp, mul_smul_comm, weylOp_mul, smul_smul, ← AddChar.map_add_eq_mul]
  have h0 : u.2 ⬝ᵥ u.1 + (-u).2 ⬝ᵥ u.1 = 0 := by simp
  rw [h0, AddChar.map_zero_eq_one, one_smul, add_neg_cancel, weylOp_zero]

/-- Symplectic conjugation `weylOp u * (weylOp w * adjoint (weylOp u)) = χ(ω(u, w)) • weylOp w`. -/
theorem weylOp_conj (u w : (ι → F) × (ι → F)) :
    weylOp u * (weylOp w * LinearMap.adjoint (weylOp u)) =
      AddChar.FiniteField.stdAddChar F (symplecticForm u w) • weylOp w := by
  rw [adjoint_weylOp, mul_smul_comm, mul_smul_comm, weylOp_mul, mul_smul_comm, weylOp_mul,
    smul_smul, smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have hadd : u + (w + -u) = w := by abel
  have hphase : u.2 ⬝ᵥ u.1 + (-u).2 ⬝ᵥ w.1 + (w + -u).2 ⬝ᵥ u.1 = symplecticForm u w := by
    simp only [symplecticForm_def, dotProduct, Prod.snd_add, Prod.snd_neg, Pi.add_apply,
      Pi.neg_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hadd, hphase]

/-- Symplectic-orthogonal elements give commuting Heisenberg–Weyl operators. -/
theorem commute_weylOp_of_symplecticForm_eq_zero {u v : (ι → F) × (ι → F)}
    (h : symplecticForm u v = 0) : Commute (weylOp u) (weylOp v) := by
  change weylOp u * weylOp v = weylOp v * weylOp u
  rw [weylOp_mul, weylOp_mul, add_comm u v]
  have hdot : v.2 ⬝ᵥ u.1 = u.2 ⬝ᵥ v.1 := by
    rw [symplecticForm_def] at h
    have h0 := sub_eq_zero.mp h
    rwa [dotProduct_comm u.1 v.2] at h0
  rw [hdot]

/-- Diagonal matrix trace of `weylOp w`: `q^n` at `w = 0`, and `0` for `w ≠ 0`. -/
theorem sum_diag_opMat_weylOp (w : (ι → F) × (ι → F)) :
    (∑ y : ι → F, opMat (weylOp w) y y) =
      if w = 0 then (Fintype.card F : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [weylOp]
  · simp only [hw, ↓reduceIte, weylOp, opMat_matOp]
    by_cases hw1 : w.1 = 0
    · have hw2 : w.2 ≠ 0 := fun h2 ↦ hw (Prod.ext hw1 h2)
      have hex : ∃ i₀ : ι, w.2 i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw2 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hsame : ∀ y : ι → F, (if y = y + w.1 then
          AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ y) else 0) =
          AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ y) := fun y ↦ by simp [hw1]
      simp_rw [hsame]
      let ψ : AddChar (ι → F) ℂ :=
        { toFun := fun y ↦ AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ y)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun y₁ y₂ ↦ by
            rw [dotProduct_add, AddChar.map_add_eq_mul] }
      have hψ_ne : ψ ≠ 1 := by
        intro h1
        have hshift : (AddChar.FiniteField.stdAddChar F).mulShift (w.2 i₀) = 1 := by
          ext a
          have heval := DFunLike.congr_fun h1 (Pi.single i₀ a)
          simpa only [ψ, AddChar.coe_mk, dotProduct_single, AddChar.mulShift_apply,
            one_apply] using heval
        exact (AddChar.FiniteField.isPrimitive_stdAddChar F hi₀) hshift
      exact AddChar.sum_eq_zero_of_ne_one hψ_ne
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : y ≠ y + w.1 := fun h ↦ hw1 (by ext i; simpa using (congrFun h i).symm)
      simp [hne]

/-- `weylOp w` is supported on any `T : Finset ι` containing `symplecticSupp w`. -/
theorem isSupportedOn_weylOp (w : (ι → F) × (ι → F)) {T : Finset ι}
    (hT : symplecticSupp w ⊆ T) :
    IsSupportedOn T (weylOp w) := by
  refine ⟨fun u v ↦ if ∀ i : T, v i = u i + w.1 i.val then
      AddChar.FiniteField.stdAddChar F (∑ i : T, w.2 i.val * u i) else 0, fun x y ↦ ?_⟩
  rw [weylOp, opMat_matOp]
  have hw_out : ∀ i ∉ T, w.1 i = 0 ∧ w.2 i = 0 := fun i hiT ↦ by
    have hnot : i ∉ symplecticSupp w := fun hs ↦ hiT (hT hs)
    simpa only [mem_symplecticSupp, not_or, not_ne_iff] using hnot
  by_cases hout : ∀ i ∉ T, x i = y i
  · simp only [eq_true hout, ↓reduceIte]
    by_cases hin : ∀ i : T, y i.val = x i.val + w.1 i.val
    · have hyx : y = x + w.1 := by
        ext i
        by_cases hiT : i ∈ T
        · exact hin ⟨i, hiT⟩
        · simp [(hw_out i hiT).1, hout i hiT]
      simp only [hyx, Pi.add_apply, implies_true, ↓reduceIte]
      congr 1
      rw [dotProduct, ← Finset.sum_subset T.subset_univ, ← Finset.sum_coe_sort]
      intro i _ hiT
      simp [(hw_out i hiT).2]
    · have hyx : y ≠ x + w.1 := fun h ↦ hin fun i ↦ congrFun h i.val
      simp only [hyx, eq_false hin, ↓reduceIte]
  · simp only [eq_false hout, ↓reduceIte]
    have hyx : y ≠ x + w.1 := by
      intro h
      apply hout
      intro i hiT
      have hi := congrFun h i
      simpa [(hw_out i hiT).1] using hi.symm
    simp [hyx]

/-- Zero-extension of `z_T : T → F` outside `T : Finset ι`. -/
def extZeroOn (T : Finset ι) (z : T → F) (i : ι) : F :=
  if hi : i ∈ T then z ⟨i, hi⟩ else 0

/-- Explicit character-average expansion of `localKetBra T u v` in terms of `weylOp` supported on
`T`. -/
theorem localKetBra_eq_sum_weylOp (T : Finset ι) (u v : T → F) :
    localKetBra T u v =
      ((Fintype.card F : ℂ) ^ T.card)⁻¹ •
        ∑ z : T → F,
          AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) •
            weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z) ∧
      ∀ z : T → F,
        symplecticSupp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z) ⊆ T := by
  refine ⟨opMat_ext fun x y ↦ ?_, fun z i hi ↦ ?_⟩
  · have hsum : opMat (((Fintype.card F : ℂ) ^ T.card)⁻¹ •
          ∑ z : T → F,
            AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) •
              weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x y =
        ((Fintype.card F : ℂ) ^ T.card)⁻¹ *
          ∑ z : T → F,
            AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
              opMat (weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x y := by
      simp only [opMat_smul, opMat_sum]
    rw [hsum, localKetBra_def, opMat_matOp]
    let x₀ := extZeroOn T (fun i ↦ v i - u i)
    by_cases hy : y = x + x₀
    · have hout : ∀ i ∉ T, x i = y i := fun i hiT ↦ by
        have hi := congrFun hy i
        simpa [x₀, extZeroOn, hiT] using hi.symm
      have hterm : ∀ z : T → F,
          AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
              opMat (weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x y =
            AddChar.FiniteField.stdAddChar F (∑ i : T, z i * (x i.val - u i)) := fun z ↦ by
        rw [weylOp, opMat_matOp]
        change AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
          (if y = x + x₀ then AddChar.FiniteField.stdAddChar F (extZeroOn T z ⬝ᵥ x) else 0) = _
        simp only [hy, ↓reduceIte, ← AddChar.map_add_eq_mul]
        congr 1
        have hdot : extZeroOn T z ⬝ᵥ x = ∑ i : T, z i * x i.val := by
          rw [dotProduct, ← Finset.sum_subset T.subset_univ,
            ← Finset.sum_coe_sort T (fun i ↦ extZeroOn T z i * x i)]
          · refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [extZeroOn, hi]
          · intro i _ hiT; simp [extZeroOn, hiT]
        rw [hdot, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hterm]
      by_cases hxu : (fun i : T ↦ x i.val) = u
      · have hyv : (fun i : T ↦ y i.val) = v := by
          ext ⟨i, hi⟩
          have h1 := congrFun hy i
          have h2 := congrFun hxu ⟨i, hi⟩
          dsimp only [Pi.add_apply, x₀, extZeroOn] at h1 h2 ⊢
          simp only [hi, ↓reduceDIte] at h1
          rw [h1, h2, add_sub_cancel]
        have hall : (∀ i ∉ T, x i = y i) ∧ (fun i : T ↦ x i.val) = u ∧
            (fun i : T ↦ y i.val) = v := ⟨hout, hxu, hyv⟩
        simp only [eq_true hall, ↓reduceIte]
        have hzero : ∀ z : T → F, (∑ i : T, z i * (x i.val - u i)) = 0 := fun z ↦ by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [congrFun hxu i, sub_self, mul_zero]
        simp_rw [hzero, AddChar.map_zero_eq_one]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          nsmul_eq_mul, mul_one, Nat.cast_pow]
        have hq_nz : ((Fintype.card F : ℂ) ^ T.card) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        exact (inv_mul_cancel₀ hq_nz).symm
      · have hnall : ¬ ((∀ i ∉ T, x i = y i) ∧ (fun i : T ↦ x i.val) = u ∧
            (fun i : T ↦ y i.val) = v) := fun h ↦ hxu h.2.1
        simp only [eq_false hnall, ↓reduceIte]
        have hex : ∃ i₀ : T, x i₀.val - u i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hxu (funext fun i ↦ sub_eq_zero.mp (hall i))
        obtain ⟨i₀, hi₀⟩ := hex
        let ψ : AddChar (T → F) ℂ :=
          { toFun := fun z ↦ AddChar.FiniteField.stdAddChar F (∑ i : T, z i * (x i.val - u i))
            map_zero_eq_one' := by simp
            map_add_eq_mul' := fun z₁ z₂ ↦ by
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul] }
        have hψ_ne : ψ ≠ 1 := by
          intro h1
          have hshift : (AddChar.FiniteField.stdAddChar F).mulShift (x i₀.val - u i₀) = 1 := by
            ext a
            have heval := DFunLike.congr_fun h1 (Pi.single i₀ a)
            have hsingle : (∑ i : T, (Pi.single i₀ a : T → F) i * (x i.val - u i)) =
                (x i₀.val - u i₀) * a := by
              rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
              · simp [mul_comm]
              · intro i _ hne; simp [Pi.single_eq_of_ne hne]
            simpa only [ψ, AddChar.coe_mk, hsingle, AddChar.mulShift_apply, one_apply] using heval
          exact (AddChar.FiniteField.isPrimitive_stdAddChar F hi₀) hshift
        have hsum0 : (∑ z : T → F, ψ z) = 0 := AddChar.sum_eq_zero_of_ne_one hψ_ne
        change 0 = ((Fintype.card F : ℂ) ^ T.card)⁻¹ * ∑ z : T → F, ψ z
        rw [hsum0, mul_zero]
    · have hnall : ¬ ((∀ i ∉ T, x i = y i) ∧ (fun i : T ↦ x i.val) = u ∧
          (fun i : T ↦ y i.val) = v) := by
        rintro ⟨hout, hxu, hyv⟩
        apply hy
        ext i
        by_cases hi : i ∈ T
        · have h1 := congrFun hxu ⟨i, hi⟩
          have h2 := congrFun hyv ⟨i, hi⟩
          dsimp only at h1 h2
          simp [x₀, extZeroOn, hi, h1, h2]
        · simp [x₀, extZeroOn, hi, hout i hi]
      simp only [eq_false hnall, ↓reduceIte]
      have hzero_sum : (∑ z : T → F,
          AddChar.FiniteField.stdAddChar F (-(∑ i : T, z i * u i)) *
            opMat (weylOp (extZeroOn T (fun i ↦ v i - u i), extZeroOn T z)) x y) = 0 := by
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [weylOp, opMat_matOp]
        change _ * (if y = x + x₀ then _ else 0) = 0
        simp [hy]
      rw [hzero_sum, mul_zero]
  · by_contra hiT
    simp only [mem_symplecticSupp, extZeroOn, hiT, ↓reduceDIte, ne_eq, not_true_eq_false,
      or_self] at hi


/-- Triangular exponent identity `(t + 1).choose 2 = t.choose 2 + t`. -/
theorem choose_two_succ (t : ℕ) : (t + 1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ t 1, Nat.choose_one_right, add_comm]

/-- Power law `weylOp w ^ t = χ(t.choose 2 * (w.2 ⬝ᵥ w.1)) • weylOp (t • w)`. -/
theorem weylOp_pow (w : (ι → F) × (ι → F)) (t : ℕ) :
    weylOp w ^ t =
      AddChar.FiniteField.stdAddChar F ((t.choose 2 : F) * (w.2 ⬝ᵥ w.1)) • weylOp (t • w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ih, mul_smul_comm, weylOp_mul, smul_smul, ← AddChar.map_add_eq_mul,
      choose_two_succ]
    have hnsmul : w + t • w = (t + 1) • w := by rw [succ_nsmul']
    have hdot : (t.choose 2 : F) * (w.2 ⬝ᵥ w.1) + (t • w).2 ⬝ᵥ w.1 =
        (((t.choose 2 + t : ℕ) : F) * (w.2 ⬝ᵥ w.1)) := by
      change (t.choose 2 : F) * (w.2 ⬝ᵥ w.1) + (t • w.2) ⬝ᵥ w.1 = _
      simp only [dotProduct, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, Nat.cast_add]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnsmul, hdot]

/-- Phase factor `±1, i` adjusting `weylOp w` to have exact order dividing `ringChar K`. -/
noncomputable def weylPhase {K J : Type*} [Field K] [Finite K] [Fintype J]
    (w : (J → K) × (J → K)) : ℂ :=
  if ringChar K = 2 ∧ AddChar.FiniteField.stdAddChar K (w.2 ⬝ᵥ w.1) ≠ 1 then Complex.I else 1

/-- `star (weylPhase w) * weylPhase w = 1`. -/
theorem star_mul_weylPhase {K J : Type*} [Field K] [Finite K] [Fintype J]
    (w : (J → K) × (J → K)) :
    star (weylPhase w) * weylPhase w = 1 := by
  dsimp only [weylPhase]
  split_ifs
  · rw [RCLike.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  · simp

/-- `weylPhase w ≠ 0`. -/
theorem weylPhase_ne_zero {K J : Type*} [Field K] [Finite K] [Fintype J]
    (w : (J → K) × (J → K)) : weylPhase w ≠ 0 := by
  intro h0
  have h1 := star_mul_weylPhase w
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Phase-adjusted `p`-torsion Heisenberg–Weyl generator `stabilizerGen w`. -/
noncomputable def stabilizerGen (w : (ι → F) × (ι → F)) :
    QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  weylPhase w • weylOp w

/-- Definitional formula `stabilizerGen w = weylPhase w • weylOp w`. -/
theorem stabilizerGen_def (w : (ι → F) × (ι → F)) :
    stabilizerGen w = weylPhase w • weylOp w :=
  rfl

/-- Unitarity `adjoint (stabilizerGen w) * stabilizerGen w = 1`. -/
@[simp]
theorem adjoint_mul_stabilizerGen (w : (ι → F) × (ι → F)) :
    LinearMap.adjoint (stabilizerGen w) * stabilizerGen w = 1 := by
  rw [stabilizerGen, map_smulₛₗ, RCLike.star_def.symm, smul_mul_assoc, mul_smul_comm, smul_smul,
    star_mul_weylPhase, one_smul, adjoint_mul_weylOp]

/-- Unitarity `stabilizerGen w * adjoint (stabilizerGen w) = 1`. -/
@[simp]
theorem stabilizerGen_mul_adjoint (w : (ι → F) × (ι → F)) :
    stabilizerGen w * LinearMap.adjoint (stabilizerGen w) = 1 := by
  rw [stabilizerGen, map_smulₛₗ, RCLike.star_def.symm, mul_smul_comm, smul_mul_assoc, smul_smul,
    star_mul_weylPhase, one_smul, weylOp_mul_adjoint]

/-- Symplectic-orthogonal elements give commuting `stabilizerGen` operators. -/
theorem commute_stabilizerGen_of_symplecticForm_eq_zero {u v : (ι → F) × (ι → F)}
    (h : symplecticForm u v = 0) : Commute (stabilizerGen u) (stabilizerGen v) := by
  change stabilizerGen u * stabilizerGen v = stabilizerGen v * stabilizerGen u
  rw [stabilizerGen, stabilizerGen, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (weylPhase u),
    (commute_weylOp_of_symplecticForm_eq_zero h).eq]

/-- Symplectic conjugation by `stabilizerGen u`:
`stabilizerGen u * (weylOp w * adjoint (stabilizerGen u)) = χ(ω(u, w)) • weylOp w`. -/
theorem stabilizerGen_conj (u w : (ι → F) × (ι → F)) :
    stabilizerGen u * (weylOp w * LinearMap.adjoint (stabilizerGen u)) =
      AddChar.FiniteField.stdAddChar F (symplecticForm u w) • weylOp w := by
  rw [stabilizerGen, map_smulₛₗ, RCLike.star_def.symm, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_smul, star_mul_weylPhase, one_smul, weylOp_conj]

/-- Every `stabilizerGen w` satisfies `stabilizerGen w ^ ringChar F = 1`. -/
theorem stabilizerGen_pow_ringChar (w : (ι → F) × (ι → F)) :
    stabilizerGen w ^ ringChar F = 1 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hp_cast : (ringChar F : F) = 0 := ringChar.Nat.cast_ringChar
  have hpw : ringChar F • w = 0 := by
    ext i <;> simp [nsmul_eq_mul]
  rw [stabilizerGen, smul_pow, weylOp_pow, smul_smul, hpw, weylOp_zero]
  suffices h1 : weylPhase w ^ ringChar F *
      AddChar.FiniteField.stdAddChar F (((ringChar F).choose 2 : F) * (w.2 ⬝ᵥ w.1)) = 1 by
    change (weylPhase w ^ ringChar F *
      AddChar.FiniteField.stdAddChar F (((ringChar F).choose 2 : F) * (w.2 ⬝ᵥ w.1))) •
      (1 : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) = 1
    rw [h1, one_smul]
  by_cases hp2 : ringChar F = 2
  · have h2 : (2 : F) = 0 := by simpa [hp2] using hp_cast
    have hsq : (AddChar.FiniteField.stdAddChar F (w.2 ⬝ᵥ w.1)) ^ 2 = 1 := by
      rw [sq, ← AddChar.map_add_eq_mul, ← two_mul, h2, zero_mul, AddChar.map_zero_eq_one]
    dsimp only [weylPhase]
    rw [hp2]
    have hch2 : (2 : ℕ).choose 2 = 1 := by decide
    rw [hch2, Nat.cast_one, one_mul]
    rcases sq_eq_one_iff.mp hsq with hval1 | hval_neg1
    · simp [hval1]
    · simp [hval_neg1]; norm_num
  · obtain ⟨u, hu⟩ := hp.even_sub_one hp2
    have htwo : ∀ n : ℕ, n.choose 2 * 2 = n * (n - 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [choose_two_succ, add_mul, ih]
        cases n with
        | zero => rfl
        | succ m => simp only [Nat.add_sub_cancel]; ring
    have hch_eq : (ringChar F).choose 2 = ringChar F * u := by
      refine Nat.mul_right_cancel (by omega : 0 < 2) ?_
      rw [htwo (ringChar F), hu]
      ring
    have hcast0 : ((ringChar F).choose 2 : F) = 0 := by
      rw [hch_eq, Nat.cast_mul, hp_cast, zero_mul]
    dsimp only [weylPhase]
    simp [hp2, hcast0]


end HeisenbergWeylAlgebra

end QuantumInformation
