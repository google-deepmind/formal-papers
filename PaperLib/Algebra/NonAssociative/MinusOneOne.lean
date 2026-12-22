module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Algebra.Jordan.AlbertNilpotency
import PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Nilpotency of Finite-Dimensional $(-1, 1)$-Algebras with Invertible Left Leibniz Derivations

This module proves the Kaygorodov--Popov nilpotency theorem for finite-dimensional
$(-1, 1)$-algebras over fields of characteristic zero admitting an invertible left Leibniz
derivation, together with the underlying right-alternative structure theory:

1. **Symmetrized Jordan algebra $A^+$**: Over a ring with $2$ invertible, the normalized
   symmetrized algebra `NormSymAlg R A` (with product $x \circ y = \frac{1}{2}(xy + yx)$) of any
   right-alternative algebra $A$ is a commutative Jordan algebra (equivalently, $A$ is
   Jordan-admissible).
2. **Trace vanishing implies nilpotency of $A^+$**: In characteristic zero, if every right
   multiplication operator on a finite-dimensional right-alternative algebra has trace zero, then
   `NormSymAlg K A` has no nonzero idempotents and is therefore nilpotent by Albert's theorem.
3. **Clifford-filtration right-nilpotency**: If $A$ is a finite-dimensional right-alternative
   algebra over a field with $2$ invertible whose normalized symmetrized algebra `NormSymAlg K A`
   is nilpotent, then $A$ is right-nilpotent.
4. **Right-nilpotency implies nilpotency for $(-1, 1)$-algebras**: Every finite-dimensional
   right-nilpotent $(-1, 1)$-algebra over a field with $2$ invertible is nilpotent.
5. **Kaygorodov--Popov characterization**: Combining universal trace vanishing for invertible left
   Leibniz derivations with Steps 2--4 yields nilpotency for finite-dimensional $(-1, 1)$-algebras
   over fields of characteristic zero.

## Main definitions

None; all results are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(including `NormSymAlg`, `IsJordanAdmissible`, `IsRightAlternative`, and
`NonAssocRing.IsMinusOneOne`).

## Main results

- `PaperLib.NonAssocRing.associator_right_sq_self`: $(y, x^2, x) = 0$ in a right-alternative
  algebra with $2$ invertible.
- `PaperLib.NonAssocRing.associator_right_self_sq`: $(y, x, x^2) = 0$ in a right-alternative
  algebra with $2$ invertible.
- `PaperLib.NonAssocRing.isCommJordan_normSymAlg_of_isRightAlternative`: `NormSymAlg R A` is a
  commutative Jordan algebra whenever `A` is right-alternative and `Invertible (2 : R)`.
- `PaperLib.NonAssocRing.isJordanAdmissible_of_isRightAlternative`: every right-alternative
  algebra over a ring with `2` invertible is Jordan-admissible.
- `PaperLib.NonAssocRing.isNilpotent_normSymAlg_of_forall_trace_mulRight_eq_zero`: trace
  vanishing of right multiplications implies nilpotency of `NormSymAlg K A`.
- `PaperLib.NonAssocRing.isRightNilpotent_of_isNilpotent_normSymAlg`: nilpotency of
  `NormSymAlg K A` implies right-nilpotency of $A$ for finite-dimensional right-alternative
  algebras.
- `PaperLib.NonAssocRing.isRightNilpotent_of_forall_trace_mulRight_eq_zero`: trace vanishing of
  right multiplications implies right-nilpotency of $A$.
- `PaperLib.NonAssocRing.isNilpotent_of_isMinusOneOne_of_isRightNilpotent`: every
  finite-dimensional right-nilpotent $(-1, 1)$-algebra over a field with $2$ invertible is
  nilpotent.
- `PaperLib.NonAssocRing.isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne`:
  Kaygorodov--Popov nilpotency theorem for $(-1, 1)$-algebras in characteristic zero.
- `PaperLib.NonAssocRing.isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne`:
  equivalence between nilpotency and the existence of an invertible left Leibniz derivation.

## References

- A. A. Albert, *On right alternative algebras*, Ann. of Math. (2) 50 (1949), 318--328.
- I. R. Hentzel, *Nil semi-simple $(-1, 1)$ rings*, J. Algebra 22 (1972), 442--450.
- K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov,
  *Rings That Are Nearly Associative*, Academic Press, 1982.
- I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras by
  invertible Leibniz-derivations*, J. Algebra 456 (2016), 323--347.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

namespace PaperLib.NonAssocRing

universe u v

/-! ### 1. Symmetrized Jordan algebra $A^+$ for right-alternative algebras -/

section RightAlternativeJordan

private theorem two_smul_ofNormSym_mul {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x y : NormSymAlg R A) :
    (2 : R) • NormSymAlg.ofNormSym (x * y) =
      NormSymAlg.ofNormSym x * NormSymAlg.ofNormSym y +
        NormSymAlg.ofNormSym y * NormSymAlg.ofNormSym x := by
  simp only [NormSymAlg.ofNormSym_mul, smul_smul, mul_invOf_self, one_smul]

/-- In a right-alternative algebra over a ring with $2$ invertible, $(y, x^2, x) = 0$. -/
theorem associator_right_sq_self (R : Type*) {A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsRightAlternative A] (y x : A) :
    associator y (x * x) x = 0 := by
  have hT : associator (y * x) x x - associator y (x * x) x + associator y x (x * x) =
      y * associator x x x + associator y x x * x := by
    simp only [associator_apply, mul_sub, sub_mul]; abel
  rw [associator_self_right (y * x) x, associator_self_right x x, associator_self_right y x,
    mul_zero, zero_mul, add_zero, zero_sub] at hT
  have hswap := associator_add_swap_right y (x * x) x
  have htwo : (2 : R) • associator y (x * x) x = 0 := by
    rw [two_smul]
    calc
      associator y (x * x) x + associator y (x * x) x
          = (associator y (x * x) x + associator y x (x * x))
            - (-associator y (x * x) x + associator y x (x * x)) := by abel
      _ = 0 := by rw [hswap, hT, sub_zero]
  calc
    associator y (x * x) x = (⅟2 : R) • ((2 : R) • associator y (x * x) x) := by
      rw [smul_smul, invOf_mul_self, one_smul]
    _ = 0 := by rw [htwo, smul_zero]

/-- In a right-alternative algebra over a ring with $2$ invertible, $(y, x, x^2) = 0$. -/
theorem associator_right_self_sq (R : Type*) {A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsRightAlternative A] (y x : A) :
    associator y x (x * x) = 0 := by
  have hswap := associator_add_swap_right y (x * x) x
  rwa [associator_right_sq_self R y x, zero_add] at hswap

private theorem four_smul_jordan_diff_eq_zero {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsRightAlternative A] (x y : A) :
    x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x
      - ((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x)) = 0 := by
  have hxxx : x * x * x = x * (x * x) := IsRightAlternative.right_alt x x
  have hid :
      x * (y * (x * x) + (x * x) * y) + (y * (x * x) + (x * x) * y) * x
        - ((x * y + y * x) * (x * x) + (x * x) * (x * y + y * x))
      = -(associator x y (x * x) + associator x (x * x) y)
        + (associator (x * x) y x + associator (x * x) x y)
        + associator y (x * x) x - associator y x (x * x) := by
    simp only [associator_apply, mul_add, add_mul, hxxx]; abel
  rw [hid, associator_add_swap_right x y (x * x), associator_add_swap_right (x * x) y x,
    associator_right_sq_self R y x, associator_right_self_sq R y x]
  abel

/-- The normalized symmetrized algebra `NormSymAlg R A` of a right-alternative algebra over a ring
with $2$ invertible is a commutative Jordan algebra. -/
theorem isCommJordan_normSymAlg_of_isRightAlternative {R A : Type*} [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [IsRightAlternative A] :
    IsCommJordan (NormSymAlg R A) where
  lmul_comm_rmul_rmul a b := by
    apply NormSymAlg.ext
    symm
    have h4 : (4 : R) •
        (NormSymAlg.ofNormSym (a * (b * (a * a))) -
          NormSymAlg.ofNormSym (a * b * (a * a))) = 0 := by
      have h22 : (4 : R) = 2 * 2 := by norm_num
      rw [h22, smul_sub, mul_smul, mul_smul, two_smul_ofNormSym_mul,
        two_smul_ofNormSym_mul, smul_add, smul_add,
        ← mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm,
        two_smul_ofNormSym_mul, two_smul_ofNormSym_mul, NormSymAlg.ofNormSym_mul_self]
      exact four_smul_jordan_diff_eq_zero (R := R)
        (NormSymAlg.ofNormSym a) (NormSymAlg.ofNormSym b)
    have hinv : (⅟2 : R) * (⅟2 : R) * (4 : R) = 1 := by
      have h22 : (4 : R) = 2 * 2 := by norm_num
      rw [h22]
      calc (⅟2 : R) * (⅟2 : R) * (2 * 2) = (⅟2 : R) * ((⅟2 : R) * 2) * 2 := by ring
        _ = 1 := by rw [invOf_mul_self, mul_one, invOf_mul_self]
    refine sub_eq_zero.mp ?_
    calc
      NormSymAlg.ofNormSym (a * (b * (a * a))) - NormSymAlg.ofNormSym (a * b * (a * a))
          = ((⅟2 : R) * (⅟2 : R))
            • ((4 : R) • (NormSymAlg.ofNormSym (a * (b * (a * a)))
              - NormSymAlg.ofNormSym (a * b * (a * a)))) := by
          rw [← mul_smul, hinv, one_smul]
      _ = 0 := by rw [h4, smul_zero]

/-- Every right-alternative algebra over a commutative ring with $2$ invertible is
Jordan-admissible. -/
theorem isJordanAdmissible_of_isRightAlternative (R : Type*) {A : Type*} [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [IsRightAlternative A] :
    IsJordanAdmissible A :=
  (isJordanAdmissible_iff_isCommJordan_normSymAlg R).mpr
    isCommJordan_normSymAlg_of_isRightAlternative

end RightAlternativeJordan

/-! ### 2. Trace vanishing implies nilpotency of `NormSymAlg K A` -/

section NormSymAlgNilpotency

/-- In a finite-dimensional right-alternative algebra over a field of characteristic zero whose
right multiplication operators all have trace zero, every idempotent of `NormSymAlg K A` vanishes,
and hence `NormSymAlg K A` is nilpotent. -/
theorem isNilpotent_normSymAlg_of_forall_trace_mulRight_eq_zero
    {K A : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [IsRightAlternative A] [FiniteDimensional K A]
    (htr : ∀ x : A, LinearMap.trace K A (LinearMap.mulRight K x) = 0) :
    NonAssocAlgebra.IsNilpotent K (NormSymAlg K A) := by
  let : IsCommJordan (NormSymAlg K A) := isCommJordan_normSymAlg_of_isRightAlternative
  have : FiniteDimensional K (NormSymAlg K A) := Module.Finite.equiv (NormSymAlg.linearEquiv K)
  refine PaperLib.CommJordan.isNilpotent_of_forall_isIdempotentElem_eq_zero fun e he ↦ ?_
  have hesq : NormSymAlg.ofNormSym e * NormSymAlg.ofNormSym e = NormSymAlg.ofNormSym e := by
    have h := congrArg NormSymAlg.ofNormSym he
    rwa [NormSymAlg.ofNormSym_mul_self] at h
  have hidemR : IsIdempotentElem (LinearMap.mulRight K (NormSymAlg.ofNormSym e)) := by
    change LinearMap.mulRight K (NormSymAlg.ofNormSym e) *
        LinearMap.mulRight K (NormSymAlg.ofNormSym e) =
      LinearMap.mulRight K (NormSymAlg.ofNormSym e)
    ext y
    simp only [mul_apply_eq_comp, LinearMap.mulRight_apply]
    have hra := IsRightAlternative.right_alt y (NormSymAlg.ofNormSym e)
    rwa [hesq] at hra
  have htr_rank := LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidemR
  rw [htr (NormSymAlg.ofNormSym e)] at htr_rank
  have hbot : LinearMap.range (LinearMap.mulRight K (NormSymAlg.ofNormSym e)) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp htr_rank.symm)
  have hmem : NormSymAlg.ofNormSym e ∈
      LinearMap.range (LinearMap.mulRight K (NormSymAlg.ofNormSym e)) :=
    ⟨NormSymAlg.ofNormSym e, hesq⟩
  rw [hbot, Submodule.mem_bot] at hmem
  apply NormSymAlg.ext
  rw [NormSymAlg.ofNormSym_zero]
  exact hmem

end NormSymAlgNilpotency

/-! ### 3. Clifford-filtration right-nilpotency -/

section CliffordRightNilpotency

private theorem mulRight_zero {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] :
    LinearMap.mulRight R (0 : A) = 0 := by
  ext z; simp

private theorem mulRight_add {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] (x y : A) :
    LinearMap.mulRight R (x + y) = LinearMap.mulRight R x + LinearMap.mulRight R y := by
  ext z; simp [mul_add]

private theorem mulRight_smul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (s : R) (x : A) :
    LinearMap.mulRight R (s • x) = s • LinearMap.mulRight R x := by
  ext z; simp [mul_smul_comm]

private theorem mulRight_mul_add_swap {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [IsRightAlternative A] (x y : A) :
    LinearMap.mulRight R y * LinearMap.mulRight R x
      + LinearMap.mulRight R x * LinearMap.mulRight R y
      = (2 : R) • LinearMap.mulRight R
          (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R y)) := by
  ext z
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    LinearMap.mulRight_apply, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym,
    mul_smul_comm, smul_smul, mul_invOf_self, one_smul, mul_add]
  have h := associator_add_swap_right z x y
  simp only [associator_apply] at h
  refine sub_eq_zero.mp ?_
  calc
    z * x * y + z * y * x - (z * (x * y) + z * (y * x))
        = (z * x * y - z * (x * y)) + (z * y * x - z * (y * x)) := by abel
    _ = 0 := h

private theorem mulRight_mul_self {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [IsRightAlternative A] (x : A) :
    LinearMap.mulRight R x * LinearMap.mulRight R x
      = LinearMap.mulRight R
          (NormSymAlg.ofNormSym (NormSymAlg.toNormSym R x * NormSymAlg.toNormSym R x)) := by
  ext z
  simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, NormSymAlg.ofNormSym_mul_self,
    NormSymAlg.ofNormSym_toNormSym]
  exact IsRightAlternative.right_alt z x

private theorem exists_adapted_basis {K : Type u} [Field K] :
    ∀ (k : ℕ) {B : Type v} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      (F : ℕ → Submodule K B),
      F 0 = ⊤ → (∀ j, F (j + 1) ≤ F j) → F k = ⊥ →
      ∃ (d : ℕ) (b : Module.Basis (Fin d) K B) (ℓ : Fin d → ℕ),
        (∀ i, ℓ i < k) ∧
        (∀ j, F j = Submodule.span K {x : B | ∃ i, j ≤ ℓ i ∧ x = b i}) := by
  intro k
  induction k with
  | zero =>
    intro B _ _ _ F h0 _ hk
    have hsub : Subsingleton B := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Submodule K B) := (h0.symm.trans hk) ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule K B) := (h0.symm.trans hk) ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy; rw [hx, hy]
    refine ⟨0, Module.Basis.empty B, Fin.elim0, fun i ↦ i.elim0, fun j ↦ ?_⟩
    rw [Subsingleton.elim (F j) ⊥]
    symm; rw [Submodule.span_eq_bot]; rintro _ ⟨i, _⟩; exact i.elim0
  | succ k ih =>
    intro B _ _ _ F h0 hanti hsucc
    let G : ℕ → Submodule K (F 1) := fun j ↦ (F (j + 1)).comap (F 1).subtype
    have hG0 : G 0 = ⊤ := by ext ⟨x, hx⟩; simp [G]
    have hGanti : ∀ j, G (j + 1) ≤ G j := fun j _ hx ↦ hanti (j + 1) hx
    have hGk : G k = ⊥ := by ext ⟨x, _⟩; simp [G, hsucc]
    obtain ⟨d₁, b₁, ℓ₁, hℓ₁, hspan₁⟩ := ih G hG0 hGanti hGk
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (F 1)
    let d₂ := Module.finrank K C
    let b₂ : Module.Basis (Fin d₂) K C := Module.finBasis K C
    let eProd : (F 1 × C) ≃ₗ[K] B := Submodule.prodEquivOfIsCompl (F 1) C hC
    let eFin : Fin (d₁ + d₂) ≃ Fin d₁ ⊕ Fin d₂ := finSumFinEquiv.symm
    let b : Module.Basis (Fin (d₁ + d₂)) K B := ((b₁.prod b₂).map eProd).reindex eFin.symm
    let ℓSum : Fin d₁ ⊕ Fin d₂ → ℕ := Sum.elim (fun i ↦ ℓ₁ i + 1) (fun _ ↦ 0)
    let ℓ : Fin (d₁ + d₂) → ℕ := fun i ↦ ℓSum (eFin i)
    refine ⟨d₁ + d₂, b, ℓ, fun i ↦ ?_, fun j ↦ ?_⟩
    · cases h : eFin i with
      | inl i₁ => simp only [ℓ, h, ℓSum, Sum.elim_inl]; exact Nat.succ_lt_succ (hℓ₁ i₁)
      | inr _ => simp only [ℓ, h, ℓSum, Sum.elim_inr]; exact Nat.zero_lt_succ k
    · have hb_inl : ∀ i₁ : Fin d₁, b (eFin.symm (Sum.inl i₁)) = (b₁ i₁ : B) := fun i₁ ↦ by
        simp [b, eProd]
      cases j with
      | zero =>
        rw [h0]; symm; rw [eq_top_iff, ← b.span_eq]
        exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨i, Nat.zero_le _, hi.symm⟩
      | succ j =>
        have hFmap : F (j + 1) = (G j).map (F 1).subtype := by
          ext x
          simp only [Submodule.mem_map, Submodule.coe_subtype, G, Submodule.mem_comap]
          refine ⟨fun hx ↦ ⟨⟨x, ?_⟩, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
          have hle : ∀ n, F (n + 1) ≤ F 1 := by
            intro n; induction n with
            | zero => exact le_rfl
            | succ n ihn => exact le_trans (hanti (n + 1)) ihn
          exact hle j hx
        rw [hFmap, hspan₁ j, Submodule.map_span]
        congr 1; ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨i₁, hi₁, rfl⟩, rfl⟩
          refine ⟨eFin.symm (Sum.inl i₁), ?_, (hb_inl i₁).symm⟩
          simp only [ℓ, Equiv.apply_symm_apply, ℓSum, Sum.elim_inl]; omega
        · rintro ⟨i, hi, rfl⟩
          cases h : eFin i with
          | inl i₁ =>
            have hℓi : ℓ i = ℓ₁ i₁ + 1 := by simp [ℓ, h, ℓSum]
            refine ⟨b₁ i₁, ⟨i₁, by omega, rfl⟩, ?_⟩
            rw [show i = eFin.symm (Sum.inl i₁) by rw [← h, Equiv.symm_apply_apply], hb_inl]
          | inr _ =>
            have hℓi : ℓ i = 0 := by simp [ℓ, h, ℓSum]
            omega

private def invCount {d : ℕ} : List (Fin d) → ℕ
  | [] => 0
  | a :: t => (t.filter (fun b ↦ decide (b < a))).length + invCount t

private theorem invCount_append_swap {d : ℕ} (u v : List (Fin d)) {a b : Fin d} (hab : b < a) :
    invCount (u ++ b :: a :: v) < invCount (u ++ a :: b :: v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, invCount]
    have hna : ¬ a < b := not_lt.mpr (le_of_lt hab)
    simp [hab, hna]
    omega
  | cons x u ih =>
    simp only [List.cons_append, invCount]
    have hlen :
        ((u ++ b :: a :: v).filter (fun c ↦ decide (c < x))).length
        = ((u ++ a :: b :: v).filter (fun c ↦ decide (c < x))).length := by
      simp only [List.filter_append, List.filter_cons, List.length_append]
      split_ifs <;> simp
    omega

private theorem exists_adjacent_inversion {d : ℕ} :
    ∀ (w : List (Fin d)), ¬ w.Pairwise (· ≤ ·) →
      ∃ u v a b, b < a ∧ w = u ++ a :: b :: v := by
  intro w; induction w with
  | nil => exact fun h ↦ (h List.Pairwise.nil).elim
  | cons x t ih =>
    intro h
    by_cases ht : t.Pairwise (· ≤ ·)
    · cases t with
      | nil => exact (h (List.pairwise_singleton _ _)).elim
      | cons y t' =>
        by_cases hxy : x ≤ y
        · exfalso; apply h; rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, ht⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxy
          · exact le_trans hxy ((List.pairwise_cons.mp ht).1 z hz')
        · exact ⟨[], t', x, y, lt_of_not_ge hxy, rfl⟩
    · obtain ⟨u, v, a, b, hab, rfl⟩ := ih ht
      exact ⟨x :: u, v, a, b, hab, rfl⟩

private theorem exists_adjacent_eq_of_pairwise_le_not_lt {d : ℕ} :
    ∀ (w : List (Fin d)), w.Pairwise (· ≤ ·) → ¬ w.Pairwise (· < ·) →
      ∃ u v a, w = u ++ a :: a :: v := by
  intro w; induction w with
  | nil => exact fun _ h ↦ (h List.Pairwise.nil).elim
  | cons x t ih =>
    intro hle hnotlt
    have ht_le : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hle).2
    by_cases ht_lt : t.Pairwise (· < ·)
    · cases t with
      | nil => exact (hnotlt (List.pairwise_singleton _ _)).elim
      | cons y t' =>
        have hxy_le : x ≤ y := (List.pairwise_cons.mp hle).1 y (List.mem_cons_self ..)
        by_cases hxy_eq : x = y
        · subst hxy_eq; exact ⟨[], t', x, rfl⟩
        · exfalso; apply hnotlt
          have hxy_lt : x < y := lt_of_le_of_ne hxy_le hxy_eq
          rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, ht_lt⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxy_lt
          · exact lt_trans hxy_lt ((List.pairwise_cons.mp ht_lt).1 z hz')
    · obtain ⟨u, v, a, rfl⟩ := ih ht_le ht_lt
      exact ⟨x :: u, v, a, rfl⟩

private theorem word_weight_le_of_pairwise_lt {d m : ℕ} {ℓ : Fin d → ℕ}
    (hℓ : ∀ i, ℓ i ≤ m) {w : List (Fin d)} (hw : w.Pairwise (· < ·)) :
    (w.map ℓ).sum ≤ d * m := by
  have h1 : (w.map ℓ).sum ≤ w.length * m := by
    induction w with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hℓ a; have ht := ih (List.pairwise_cons.mp hw).2; nlinarith
  have h2 : w.length ≤ d := by
    calc w.length = w.toFinset.card := (List.toFinset_card_of_nodup (hw.imp ne_of_lt)).symm
      _ ≤ Fintype.card (Fin d) := Finset.card_le_univ _
      _ = d := Fintype.card_fin d
  exact le_trans h1 (Nat.mul_le_mul_right m h2)

private theorem mulRight_basis_word_eq_zero {K A : Type*} [Field K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [IsRightAlternative A] {d m : ℕ} (b : Module.Basis (Fin d) K A) (ℓ : Fin d → ℕ)
    (hℓ_le : ∀ i, ℓ i ≤ m)
    (hprod : ∀ i j : Fin d,
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (b i) * NormSymAlg.toNormSym K (b j)) ∈
        Submodule.span K {x : A | ∃ r, ℓ i + ℓ j ≤ ℓ r ∧ x = b r}) :
    ∀ (L : ℕ) (w : List (Fin d)), w.length = L → d * m < (w.map ℓ).sum →
      (w.map (fun i ↦ LinearMap.mulRight K (b i))).prod = 0 := by
  intro L; induction L using Nat.strong_induction_on with
  | ind L ihL =>
    suffices hinv : ∀ (c : ℕ) (w : List (Fin d)),
        w.length = L → invCount w = c → d * m < (w.map ℓ).sum →
        (w.map (fun i ↦ LinearMap.mulRight K (b i))).prod = 0 by
      exact fun w hlen hwt ↦ hinv (invCount w) w hlen rfl hwt
    intro c; induction c using Nat.strong_induction_on with
    | ind c ihc =>
      intro w hlen hinv hwt
      let R : Fin d → Module.End K A := fun i ↦ LinearMap.mulRight K (b i)
      have hspan_zero :
          ∀ (u v : List (Fin d)) (wt : ℕ) (z : A),
            u.length + 1 + v.length < L →
            d * m < (u.map ℓ).sum + wt + (v.map ℓ).sum →
            z ∈ Submodule.span K {x : A | ∃ r, wt ≤ ℓ r ∧ x = b r} →
            (u.map R).prod * LinearMap.mulRight K z * (v.map R).prod = 0 := by
        intro u v wt z hlt hwtz hz
        refine Submodule.span_induction
          (p := fun z _ ↦ (u.map R).prod * LinearMap.mulRight K z * (v.map R).prod = 0)
          ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨r, hr, rfl⟩
          let w' := u ++ r :: v
          have hzero := ihL w'.length (by simp [w']; omega) w' rfl (by simp [w']; omega)
          simpa only [w', R, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            mul_assoc] using hzero
        · simp only [mulRight_zero, mul_zero, zero_mul]
        · intro x y _ _ hx hy; rw [mulRight_add, mul_add, add_mul, hx, hy, add_zero]
        · intro s x _ hx; rw [mulRight_smul, mul_smul_comm, smul_mul_assoc, hx, smul_zero]
      by_cases hpair : w.Pairwise (· ≤ ·)
      · by_cases hlt : w.Pairwise (· < ·)
        · exact absurd (word_weight_le_of_pairwise_lt hℓ_le hlt) (not_le.mpr hwt)
        · obtain ⟨u, v, a, rfl⟩ := exists_adjacent_eq_of_pairwise_le_not_lt w hpair hlt
          have hrew : ((u ++ a :: a :: v).map R).prod
              = (u.map R).prod * (R a * R a) * (v.map R).prod := by
            simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
          change ((u ++ a :: a :: v).map R).prod = 0
          rw [hrew, mulRight_mul_self (R := K) (b a)]
          refine hspan_zero u v (ℓ a + ℓ a) _ ?_ ?_ (hprod a a)
          · simp only [List.length_append, List.length_cons] at hlen; omega
          · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hwt; omega
      · obtain ⟨u, v, a, bIdx, hba, rfl⟩ := exists_adjacent_inversion w hpair
        have hswap : R a * R bIdx
            = -(R bIdx * R a)
              + (2 : K) • LinearMap.mulRight K
                  (NormSymAlg.ofNormSym
                    (NormSymAlg.toNormSym K (b bIdx) * NormSymAlg.toNormSym K (b a))) := by
          have h := mulRight_mul_add_swap (R := K) (b bIdx) (b a)
          rw [add_comm] at h
          exact eq_neg_add_of_add_eq h
        have hrew : ((u ++ a :: bIdx :: v).map R).prod
            = (u.map R).prod * (R a * R bIdx) * (v.map R).prod := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
        have hrew2 : ((u ++ bIdx :: a :: v).map R).prod
            = (u.map R).prod * (R bIdx * R a) * (v.map R).prod := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
        have hterm1 : ((u ++ bIdx :: a :: v).map R).prod = 0 := by
          refine ihc (invCount (u ++ bIdx :: a :: v))
            (hinv ▸ invCount_append_swap u v hba) (u ++ bIdx :: a :: v) ?_ rfl ?_
          · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hwt ⊢
            omega
        have hterm2 :
            (u.map R).prod
              * LinearMap.mulRight K
                  (NormSymAlg.ofNormSym
                    (NormSymAlg.toNormSym K (b bIdx) * NormSymAlg.toNormSym K (b a)))
              * (v.map R).prod = 0 := by
          refine hspan_zero u v (ℓ bIdx + ℓ a) _ ?_ ?_ (hprod bIdx a)
          · simp only [List.length_append, List.length_cons] at hlen; omega
          · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hwt; omega
        change ((u ++ a :: bIdx :: v).map R).prod = 0
        rw [hrew, hswap, mul_add, add_mul, mul_neg, neg_mul, ← hrew2, hterm1, neg_zero, zero_add,
          mul_smul_comm, smul_mul_assoc, hterm2, smul_zero]

private theorem mulRight_list_prod_eq_zero_of_basis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    {d N : ℕ} (b : Module.Basis (Fin d) K A)
    (hbasis : ∀ w : List (Fin d), w.length = N →
      (w.map (fun i ↦ LinearMap.mulRight K (b i))).prod = 0) :
    ∀ xs : List A, xs.length = N → (xs.map (LinearMap.mulRight K)).prod = 0 := by
  suffices hmix : ∀ (n : ℕ) (u : List (Fin d)) (ys : List A),
      ys.length = n → u.length + ys.length = N →
      (u.map (fun i ↦ LinearMap.mulRight K (b i))).prod * (ys.map (LinearMap.mulRight K)).prod =
        0 by
    intro xs hxs
    simpa only [List.map_nil, List.prod_nil, one_mul] using hmix N [] xs hxs (by simpa using hxs)
  intro n; induction n with
  | zero =>
    intro u ys hys hsum
    cases ys with
    | nil => simpa only [List.map_nil, List.prod_nil, mul_one] using hbasis u (by simpa using hsum)
    | cons _ _ => simp at hys
  | succ n ihn =>
    intro u ys hys hsum
    cases ys with
    | nil => simp at hys
    | cons y ys' =>
      have hy_mem : y ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
      refine Submodule.span_induction
        (p := fun z _ ↦
          (u.map (fun i ↦ LinearMap.mulRight K (b i))).prod
            * ((z :: ys').map (LinearMap.mulRight K)).prod = 0)
        ?_ ?_ ?_ ?_ hy_mem
      · rintro _ ⟨i, rfl⟩
        have hstep := ihn (u ++ [i]) ys' (by simpa using hys) (by simp at hsum ⊢; omega)
        simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, mul_assoc] using hstep
      · simp only [List.map_cons, List.prod_cons, mulRight_zero, zero_mul, mul_zero]
      · intro x₁ x₂ _ _ hx₁ hx₂
        simp only [List.map_cons, List.prod_cons, mulRight_add, add_mul, mul_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂, add_zero]
      · intro s x _ hx
        simp only [List.map_cons, List.prod_cons, mulRight_smul, smul_mul_assoc,
          mul_smul_comm] at hx ⊢
        rw [hx, smul_zero]

private theorem rightPower_succ_le_of_mulRight_prod_zero {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    {N : ℕ} (h : ∀ xs : List A, xs.length = N → (xs.map (LinearMap.mulRight K)).prod = 0) :
    NonAssocAlgebra.rightPower K A (N + 1) = ⊥ := by
  suffices hmem : ∀ (n : ℕ),
      NonAssocAlgebra.rightPower K A (n + 1) ≤
        Submodule.span K {z : A | ∃ (xs : List A) (y : A),
          xs.length = n ∧ z = (xs.map (LinearMap.mulRight K)).prod y} by
    rw [eq_bot_iff]
    refine le_trans (hmem N) (Submodule.span_le.mpr ?_)
    rintro _ ⟨xs, y, hxs, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot, h xs hxs, LinearMap.zero_apply]
  intro n; induction n with
  | zero =>
    rw [NonAssocAlgebra.rightPower_one]
    exact fun y _ ↦ Submodule.subset_span ⟨[], y, rfl, rfl⟩
  | succ n ih =>
    rw [NonAssocAlgebra.rightPower_succ K A (by omega), NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx a _
    refine Submodule.span_induction
      (p := fun z _ ↦
        z * a ∈ Submodule.span K {w : A | ∃ (xs : List A) (y : A),
          xs.length = n + 1 ∧ w = (xs.map (LinearMap.mulRight K)).prod y})
      ?_ ?_ ?_ ?_ (ih hx)
    · rintro _ ⟨xs, y, hxs, rfl⟩
      refine Submodule.subset_span ⟨a :: xs, y, by simp [hxs], ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.mulRight_apply]
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro _ _ _ _ hx₁ hx₂; rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
    · intro s _ _ hx₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ s hx₁

/-- If $A$ is a finite-dimensional right-alternative algebra over a field with $2$ invertible whose
normalized symmetrized algebra `NormSymAlg K A` is nilpotent, then $A$ is right-nilpotent. -/
theorem isRightNilpotent_of_isNilpotent_normSymAlg
    {K A : Type*} [Field K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [IsRightAlternative A] [FiniteDimensional K A]
    (hplus : NonAssocAlgebra.IsNilpotent K (NormSymAlg K A)) :
    NonAssocAlgebra.IsRightNilpotent K A := by
  obtain ⟨k, hk, hbot⟩ := hplus
  let e : NormSymAlg K A ≃ₗ[K] A := (NormSymAlg.linearEquiv K).symm
  let F : ℕ → Submodule K A :=
    fun j ↦ (NonAssocAlgebra.lowerPower K (NormSymAlg K A) (j + 1)).map e.toLinearMap
  have hF0 : F 0 = ⊤ := by
    simp only [F, zero_add, NonAssocAlgebra.lowerPower_one, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  have hFanti : ∀ j, F (j + 1) ≤ F j := fun j ↦
    Submodule.map_mono (NonAssocAlgebra.lowerPower_antitone K (NormSymAlg K A) (by omega)
      (by omega))
  have hFk : F (k - 1) = ⊥ := by
    simp only [F, Nat.sub_add_cancel hk, hbot, Submodule.map_bot]
  obtain ⟨d, b, ℓ0, hℓ0_lt, hspan0⟩ := exists_adapted_basis (k - 1) F hF0 hFanti hFk
  let ℓ : Fin d → ℕ := fun i ↦ ℓ0 i + 1
  have hℓ_pos : ∀ i, 1 ≤ ℓ i := fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)
  have hℓ_le : ∀ i, ℓ i ≤ k - 1 := fun i ↦ hℓ0_lt i
  have hmem_F : ∀ i : Fin d, NormSymAlg.toNormSym K (b i) ∈
      NonAssocAlgebra.lowerPower K (NormSymAlg K A) (ℓ i) := by
    intro i
    have hbi : b i ∈ F (ℓ0 i) := by rw [hspan0 (ℓ0 i)]; exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
    rcases hbi with ⟨y, hy, hyb⟩
    have hy_eq : y = NormSymAlg.toNormSym K (b i) := by
      apply NormSymAlg.ext
      rw [NormSymAlg.ofNormSym_toNormSym]
      exact hyb
    simpa only [ℓ, hy_eq, SetLike.mem_coe] using hy
  have hprod : ∀ i j : Fin d,
      NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (b i) * NormSymAlg.toNormSym K (b j)) ∈
        Submodule.span K {x : A | ∃ r, ℓ i + ℓ j ≤ ℓ r ∧ x = b r} := by
    intro i j
    have hij := NonAssocAlgebra.mul_mem_lowerPower (hℓ_pos i) (hℓ_pos j) (hmem_F i) (hmem_F j)
    have hFij :
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym K (b i) * NormSymAlg.toNormSym K (b j)) ∈
          F (ℓ i + ℓ j - 1) := by
      refine ⟨NormSymAlg.toNormSym K (b i) * NormSymAlg.toNormSym K (b j), ?_, rfl⟩
      rwa [show ℓ i + ℓ j - 1 + 1 = ℓ i + ℓ j by have := hℓ_pos i; omega]
    rw [hspan0 (ℓ i + ℓ j - 1)] at hFij
    refine Submodule.span_mono ?_ hFij
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, by have := hℓ_pos i; simp only [ℓ] at hr ⊢; omega, rfl⟩
  let N := d * (k - 1) + 1
  have hbasis_zero : ∀ w : List (Fin d), w.length = N →
      (w.map (fun i ↦ LinearMap.mulRight K (b i))).prod = 0 := by
    intro w hw
    have hsum_ge : ∀ l : List (Fin d), l.length ≤ (l.map ℓ).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hℓ_pos a; omega
    have hw_ge := hsum_ge w
    exact mulRight_basis_word_eq_zero b ℓ hℓ_le hprod N w hw (by omega)
  exact ⟨N + 1, by omega,
    rightPower_succ_le_of_mulRight_prod_zero (mulRight_list_prod_eq_zero_of_basis b hbasis_zero)⟩

/-- If $A$ is a finite-dimensional right-alternative algebra over a field of characteristic zero
whose right multiplication operators all have trace zero, then $A$ is right-nilpotent. -/
theorem isRightNilpotent_of_forall_trace_mulRight_eq_zero
    {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [IsRightAlternative A] [FiniteDimensional K A]
    (htr : ∀ x : A, LinearMap.trace K A (LinearMap.mulRight K x) = 0) :
    NonAssocAlgebra.IsRightNilpotent K A := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact isRightNilpotent_of_isNilpotent_normSymAlg
    (isNilpotent_normSymAlg_of_forall_trace_mulRight_eq_zero htr)

end CliffordRightNilpotency

/-! ### 4. Right-nilpotent $(-1, 1)$-algebras are nilpotent -/

section MinusOneOneNilpotency

private theorem squareSubmodule_ne_top_of_isRightNilpotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Nontrivial A]
    (hrn : NonAssocAlgebra.IsRightNilpotent R A) :
    NonAssocAlgebra.squareSubmodule R A ≠ ⊤ := by
  intro htop
  have hpow : ∀ m, NonAssocAlgebra.rightPower R A (m + 1) = ⊤ := by
    intro m; induction m with
    | zero => exact NonAssocAlgebra.rightPower_one R A
    | succ m ih =>
      rw [NonAssocAlgebra.rightPower_succ R A (by omega), ih, ← NonAssocAlgebra.squareSubmodule_def]
      exact htop
  obtain ⟨k, hk, hbot⟩ := hrn
  have hkt : NonAssocAlgebra.rightPower R A k = ⊤ := by
    rw [← Nat.sub_add_cancel hk]; exact hpow (k - 1)
  exact top_ne_bot (hkt.symm.trans hbot)

private theorem exists_codim_one_sup {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {S : Submodule K A} (hS : S ≠ ⊤) :
    ∃ (B : Submodule K A) (a : A),
      S ≤ B ∧ Module.finrank K B < Module.finrank K A ∧
      ∀ x : A, ∃ (c : K) (b : A), b ∈ B ∧ x = c • a + b := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot] at hC
    exact hS (by simpa using hC.sup_eq_top)
  obtain ⟨a, haC, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  let L : Submodule K C := K ∙ (⟨a, haC⟩ : C)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl L
  let B : Submodule K A := S ⊔ C'.map C.subtype
  have haB : a ∉ B := by
    intro ha
    rw [Submodule.mem_sup] at ha
    obtain ⟨s, hs, _, ⟨⟨c', hc'C⟩, hc'mem, rfl⟩, hsy⟩ := ha
    have hsc : s ∈ C := by
      have : s = a - c' := eq_sub_of_add_eq hsy
      rw [this]; exact C.sub_mem haC hc'C
    have hs0 : s = 0 := by
      have : s ∈ S ⊓ C := ⟨hs, hsc⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at this
    rw [hs0, zero_add] at hsy
    have ha_in : (⟨a, haC⟩ : C) ∈ L ⊓ C' :=
      ⟨Submodule.mem_span_singleton_self _, by convert hc'mem; exact hsy.symm⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at ha_in
    exact ha0 (congrArg Subtype.val ha_in)
  have hB_ne : B ≠ ⊤ := fun htop ↦ haB (htop ▸ Submodule.mem_top)
  refine ⟨B, a, le_sup_left, Submodule.finrank_lt hB_ne, fun x ↦ ?_⟩
  have hx_sup : x ∈ S ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hc_sup : (⟨c, hc⟩ : C) ∈ L ⊔ C' := hC'.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨⟨l, _⟩, hl, ⟨c', hc'C⟩, hc', hlc⟩ := Submodule.mem_sup.mp hc_sup
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hl
  have hl_eq : l = k • a := congrArg Subtype.val hk.symm
  have hc_eq : c = l + c' := (congrArg Subtype.val hlc).symm
  refine ⟨k, s + c', Submodule.add_mem_sup hs ⟨⟨c', hc'C⟩, hc', rfl⟩, ?_⟩
  rw [hc_eq, hl_eq]; abel

private def idealSubring {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B) :
    NonUnitalSubalgebra K A where
  toSubmodule := B
  mul_mem' {_ _} _ _ := hsq (NonAssocAlgebra.mul_mem_squareSubmodule _ _)

private def idealSubringVal {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B) :
    idealSubring B hsq →ₗ[K] A where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def idealSubringEquiv {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B) :
    idealSubring B hsq ≃ₗ[K] B where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem idealSubring_isMinusOneOne {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B)
    (hA : NonAssocRing.IsMinusOneOne A) :
    NonAssocRing.IsMinusOneOne (idealSubring B hsq) := by
  rw [NonAssocRing.isMinusOneOne_iff] at hA ⊢
  exact ⟨⟨fun x y ↦ Subtype.ext (hA.1.right_alt x.val y.val)⟩,
    fun x y z ↦ Subtype.ext (hA.2 x.val y.val z.val)⟩

private theorem idealSubring_isRightNilpotent {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B)
    (hrn : NonAssocAlgebra.IsRightNilpotent K A) :
    NonAssocAlgebra.IsRightNilpotent K (idealSubring B hsq) := by
  obtain ⟨k, hk, hbot⟩ := hrn
  refine ⟨k, hk, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hle : ∀ m,
      (NonAssocAlgebra.rightPower K (idealSubring B hsq) (m + 1)).map (idealSubringVal B hsq) ≤
      NonAssocAlgebra.rightPower K A (m + 1) := by
    intro m; induction m with
    | zero => simp only [Nat.reduceAdd, NonAssocAlgebra.rightPower_one]; exact le_top
    | succ m ih =>
      rw [NonAssocAlgebra.rightPower_succ K _ (by omega),
        NonAssocAlgebra.rightPower_succ K A (by omega), Submodule.map_le_iff_le_comap,
        NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu _ _
      exact NonAssocAlgebra.mul_mem_mulSubmodule (ih ⟨u, hu, rfl⟩) Submodule.mem_top
  have hxA : (x : A) ∈ NonAssocAlgebra.rightPower K A k := by
    rw [← Nat.sub_add_cancel hk] at hx ⊢
    exact hle (k - 1) ⟨x, hx, rfl⟩
  rw [hbot, Submodule.mem_bot] at hxA
  rw [Submodule.mem_bot]
  exact Subtype.ext hxA

private theorem lowerPower_ideal_mem_mul {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    (hA : NonAssocRing.IsMinusOneOne A)
    (B : Submodule K A) (hsq : NonAssocAlgebra.squareSubmodule K A ≤ B) :
    ∀ r ≥ 1, ∀ x : A,
      ∀ y ∈ (NonAssocAlgebra.lowerPower K (idealSubring B hsq) r).map (idealSubringVal B hsq),
        x * y ∈ (NonAssocAlgebra.lowerPower K (idealSubring B hsq) r).map (idealSubringVal B hsq) ∧
        y * x ∈ (NonAssocAlgebra.lowerPower K (idealSubring B hsq) r).map (idealSubringVal B hsq)
          := by
  have ⟨hRA, hCyc⟩ := NonAssocRing.isMinusOneOne_iff.mp hA
  let BSub := idealSubring B hsq
  let val : BSub →ₗ[K] A := idealSubringVal B hsq
  let Bp : ℕ → Submodule K A := fun r ↦ (NonAssocAlgebra.lowerPower K BSub r).map val
  have hmulBp : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j → ∀ {u v : A}, u ∈ Bp i → v ∈ Bp j →
      u * v ∈ Bp (i + j) := by
    rintro i j hi hj _ _ ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩
    exact ⟨u' * v', NonAssocAlgebra.mul_mem_lowerPower hi hj hu' hv', rfl⟩
  intro r; induction r using Nat.strong_induction_on with
  | ind r ihr =>
    intro hr x y hy
    rcases r with _ | _ | r'
    · omega
    · have hB1 : Bp 1 = B := by
        ext z
        simp only [Bp, val, idealSubringVal, NonAssocAlgebra.lowerPower_one, Submodule.mem_map,
          Submodule.mem_top, true_and, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
      change x * y ∈ Bp 1 ∧ y * x ∈ Bp 1; rw [hB1]
      exact ⟨hsq (NonAssocAlgebra.mul_mem_squareSubmodule x y),
        hsq (NonAssocAlgebra.mul_mem_squareSubmodule y x)⟩
    · change x * y ∈ Bp (r' + 2) ∧ y * x ∈ Bp (r' + 2)
      set T : Submodule K A :=
        (Bp (r' + 2)).comap (LinearMap.mulLeft K x) ⊓
        (Bp (r' + 2)).comap (LinearMap.mulRight K x)
      have hBp_le : Bp (r' + 2) ≤ T := by
        dsimp only [Bp]
        rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.lowerPower_eq_iSup K BSub (by omega)]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro b₁ hb₁ b₂ hb₂
        have hb₁' : (b₁ : A) ∈ Bp i := ⟨b₁, hb₁, rfl⟩
        have hb₂' : (b₂ : A) ∈ Bp (r' + 2 - i) := ⟨b₂, hb₂, rfl⟩
        have h1 := ihr i hi.2 hi.1 x (b₁ : A) hb₁'
        have h2 := ihr (r' + 2 - i) (by omega) (by omega) x (b₂ : A) hb₂'
        have hprod1 : ∀ {u v : A}, u ∈ Bp i → v ∈ Bp (r' + 2 - i) → u * v ∈ Bp (r' + 2) :=
          fun hu hv ↦ (by omega : i + (r' + 2 - i) = r' + 2) ▸ hmulBp hi.1 (by omega) hu hv
        have hprod2 : ∀ {u v : A}, u ∈ Bp (r' + 2 - i) → v ∈ Bp i → u * v ∈ Bp (r' + 2) :=
          fun hu hv ↦ (by omega : (r' + 2 - i) + i = r' + 2) ▸ hmulBp (by omega) hi.1 hu hv
        have hright_id :
            ((b₁ : A) * b₂) * x
              = (b₁ : A) * ((b₂ : A) * x) - ((b₁ : A) * x) * (b₂ : A)
                + (b₁ : A) * (x * (b₂ : A)) := by
          have hswap := associator_add_swap_right (b₁ : A) (b₂ : A) x
          simp only [associator_apply] at hswap
          refine sub_eq_zero.mp ?_
          calc
            ((b₁ : A) * b₂) * x - ((b₁ : A) * ((b₂ : A) * x) - ((b₁ : A) * x) * (b₂ : A)
                + (b₁ : A) * (x * (b₂ : A)))
                = ((b₁ : A) * b₂ * x - b₁ * (b₂ * x))
                  + ((b₁ : A) * x * b₂ - b₁ * (x * b₂)) := by abel
            _ = 0 := hswap
        have hleft_id :
            x * ((b₁ : A) * b₂)
              = (x * (b₁ : A)) * (b₂ : A) - ((b₁ : A) * x) * (b₂ : A)
                + (b₁ : A) * (x * (b₂ : A)) + ((b₂ : A) * x) * (b₁ : A)
                - (b₂ : A) * (x * (b₁ : A)) := by
          have hc := hCyc x (b₁ : A) (b₂ : A)
          have hswap := associator_add_swap_right (b₁ : A) (b₂ : A) x
          simp only [associator_apply] at hc hswap
          refine sub_eq_zero.mp ?_
          calc
            x * ((b₁ : A) * b₂) - ((x * (b₁ : A)) * (b₂ : A) - ((b₁ : A) * x) * (b₂ : A)
                + (b₁ : A) * (x * (b₂ : A)) + ((b₂ : A) * x) * (b₁ : A)
                - (b₂ : A) * (x * (b₁ : A)))
                = -((x * (b₁ : A) * b₂ - x * (b₁ * b₂))
                    + ((b₁ : A) * b₂ * x - b₁ * (b₂ * x))
                    + ((b₂ : A) * x * b₁ - b₂ * (x * b₁)))
                  + (((b₁ : A) * b₂ * x - b₁ * (b₂ * x))
                    + ((b₁ : A) * x * b₂ - b₁ * (x * b₂))) := by abel
            _ = 0 := by rw [hc, hswap]; simp
        refine ⟨?_, ?_⟩
        · change x * ((b₁ : A) * b₂) ∈ Bp (r' + 2); rw [hleft_id]
          exact Submodule.sub_mem _
            (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.sub_mem _ (hprod1 h1.1 hb₂') (hprod1 h1.2 hb₂'))
              (hprod1 hb₁' h2.1)) (hprod2 h2.2 hb₁')) (hprod2 hb₂' h1.1)
        · change ((b₁ : A) * b₂) * x ∈ Bp (r' + 2); rw [hright_id]
          exact Submodule.add_mem _
            (Submodule.sub_mem _ (hprod1 hb₁' h2.2) (hprod1 h1.2 hb₂')) (hprod1 hb₁' h2.1)
      exact hBp_le hy

private theorem word_four_eq_zero_of_sq_relations {K E : Type*} [Field K] [Invertible (2 : K)]
    [Ring E] [Module K E] [SMulCommClass K E E] [IsScalarTower K E E]
    {L R : E} (hR2 : R * R = 0) (hL2 : L * L = R * L - L * R) :
    ∀ (f₁ f₂ f₃ f₄ : E),
      (f₁ = L ∨ f₁ = R) → (f₂ = L ∨ f₂ = R) → (f₃ = L ∨ f₃ = R) → (f₄ = L ∨ f₄ = R) →
      f₁ * f₂ * f₃ * f₄ = 0 := by
  have hN2 : (L + R) * (L + R) = (2 : K) • (R * L) := by
    calc (L + R) * (L + R) = L * L + L * R + R * L + R * R := by noncomm_ring
      _ = (R * L - L * R) + L * R + R * L + 0 := by rw [hL2, hR2]
      _ = R * L + R * L := by abel
      _ = (2 : K) • (R * L) := (two_smul K (R * L)).symm
  have hN3_right : (L + R) * (L + R) * (L + R) = 0 := by
    rw [hN2, smul_mul_assoc]
    have hinner : R * L * (L + R) = 0 := by
      calc R * L * (L + R) = R * (L * L) + R * L * R := by noncomm_ring
        _ = R * (R * L - L * R) + R * L * R := by rw [hL2]
        _ = (R * R) * L - R * L * R + R * L * R := by noncomm_ring
        _ = 0 := by rw [hR2]; simp
    rw [hinner, smul_zero]
  have hN3_left : (L + R) * ((L + R) * (L + R)) = (2 : K) • (L * R * L) := by
    rw [hN2, mul_smul_comm]
    congr 1
    calc (L + R) * (R * L) = L * R * L + (R * R) * L := by noncomm_ring
      _ = L * R * L := by rw [hR2]; simp
  have hLRL : L * R * L = 0 := by
    have h2 : (2 : K) • (L * R * L) = 0 := by rw [← hN3_left, ← mul_assoc, hN3_right]
    calc L * R * L = (⅟2 : K) • ((2 : K) • (L * R * L)) := by
          rw [smul_smul, invOf_mul_self, one_smul]
      _ = 0 := by rw [h2, smul_zero]
  have hRLL : R * L * L = -(R * L * R) := by
    calc R * L * L = R * (R * L - L * R) := by rw [mul_assoc, hL2]
      _ = (R * R) * L - R * L * R := by noncomm_ring
      _ = -(R * L * R) := by rw [hR2]; simp
  have hRLRR : R * L * R * R = 0 := by
    calc R * L * R * R = R * L * (R * R) := by noncomm_ring
      _ = 0 := by rw [hR2, mul_zero]
  have hRLRL : R * L * R * L = 0 := by
    calc R * L * R * L = R * (L * R * L) := by noncomm_ring
      _ = 0 := by rw [hLRL, mul_zero]
  have hLLR : L * L * R = R * L * R := by
    calc L * L * R = (R * L - L * R) * R := by rw [hL2]
      _ = R * L * R - L * (R * R) := by noncomm_ring
      _ = R * L * R := by rw [hR2]; simp
  have hLLL : L * L * L = -(R * L * R) := by
    calc L * L * L = (R * L - L * R) * L := by rw [hL2]
      _ = R * L * L - L * R * L := by noncomm_ring
      _ = -(R * L * R) := by rw [hRLL, hLRL]; simp
  have hLRR : L * R * R = 0 := by rw [mul_assoc, hR2, mul_zero]
  have hRRL : R * R * L = 0 := by rw [hR2, zero_mul]
  have hRRR : R * R * R = 0 := by rw [hR2, zero_mul]
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl
  · rw [hLLL, neg_mul, hRLRL, neg_zero]
  · rw [hLLL, neg_mul, hRLRR, neg_zero]
  · rw [hLLR, hRLRL]
  · rw [hLLR, hRLRR]
  · rw [hLRL, zero_mul]
  · rw [hLRL, zero_mul]
  · rw [hLRR, zero_mul]
  · rw [hLRR, zero_mul]
  · rw [hRLL, neg_mul, hRLRL, neg_zero]
  · rw [hRLL, neg_mul, hRLRR, neg_zero]
  · exact hRLRL
  · exact hRLRR
  · rw [hRRL, zero_mul]
  · rw [hRRL, zero_mul]
  · rw [hRRR, zero_mul]
  · rw [hRRR, zero_mul]

/-- Every finite-dimensional right-nilpotent $(-1, 1)$-algebra over a field with $2$ invertible is
nilpotent. -/
theorem isNilpotent_of_isMinusOneOne_of_isRightNilpotent
    {K A : Type*} [Field K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (hA : NonAssocRing.IsMinusOneOne A)
    (hrn : NonAssocAlgebra.IsRightNilpotent K A) :
    NonAssocAlgebra.IsNilpotent K A := by
  suffices hmain : ∀ (n : ℕ) (B : Type _) [NonUnitalNonAssocRing B] [Module K B]
      [SMulCommClass K B B] [IsScalarTower K B B] [FiniteDimensional K B],
      Module.finrank K B = n → NonAssocRing.IsMinusOneOne B →
      NonAssocAlgebra.IsRightNilpotent K B → NonAssocAlgebra.IsNilpotent K B by
    exact hmain (Module.finrank K A) A rfl hA hrn
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ _ hdim hA hrn
    by_cases hnt : Nontrivial A
    · obtain ⟨B, a, hsq, hBdim, hdecomp⟩ :=
        exists_codim_one_sup (squareSubmodule_ne_top_of_isRightNilpotent hrn)
      let BSub := idealSubring B hsq
      let eB : BSub ≃ₗ[K] B := idealSubringEquiv B hsq
      let : FiniteDimensional K BSub := Module.Finite.equiv eB.symm
      have hB_fin : Module.finrank K BSub < n := by
        rw [eB.finrank_eq, ← hdim]; exact hBdim
      obtain ⟨k, hk, hBk⟩ := ih (Module.finrank K BSub) hB_fin BSub rfl
        (idealSubring_isMinusOneOne B hsq hA) (idealSubring_isRightNilpotent B hsq hrn)
      let val : BSub →ₗ[K] A := idealSubringVal B hsq
      let Bp : ℕ → Submodule K A := fun r ↦ (NonAssocAlgebra.lowerPower K BSub r).map val
      have hBp1 : Bp 1 = B := by
        ext z
        simp only [Bp, val, idealSubringVal, NonAssocAlgebra.lowerPower_one, Submodule.mem_map,
          Submodule.mem_top, true_and, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
      have hBpk : Bp k = ⊥ := by dsimp only [Bp]; rw [hBk, Submodule.map_bot]
      have hBp_ideal := lowerPower_ideal_mem_mul hA B hsq
      have hBp_mul : ∀ r ≥ 1, ∀ b ∈ B, ∀ v ∈ Bp r,
          b * v ∈ Bp (r + 1) ∧ v * b ∈ Bp (r + 1) := by
        rintro r hr b hb _ ⟨v', hv', rfl⟩
        have hb' : (⟨b, hb⟩ : BSub) ∈ NonAssocAlgebra.lowerPower K BSub 1 := by
          rw [NonAssocAlgebra.lowerPower_one]; exact Submodule.mem_top
        exact ⟨⟨(⟨b, hb⟩ : BSub) * v', by
            simpa [Nat.add_comm] using NonAssocAlgebra.mul_mem_lowerPower (by omega) hr hb' hv',
            rfl⟩,
          ⟨v' * (⟨b, hb⟩ : BSub), NonAssocAlgebra.mul_mem_lowerPower hr (by omega) hv' hb', rfl⟩⟩
      have hstep4 : ∀ r ≥ 1,
          ∀ (T₁ T₂ T₃ T₄ : Module.End K A),
            (∃ x, T₁ = LinearMap.mulLeft K x ∨ T₁ = LinearMap.mulRight K x) →
            (∃ x, T₂ = LinearMap.mulLeft K x ∨ T₂ = LinearMap.mulRight K x) →
            (∃ x, T₃ = LinearMap.mulLeft K x ∨ T₃ = LinearMap.mulRight K x) →
            (∃ x, T₄ = LinearMap.mulLeft K x ∨ T₄ = LinearMap.mulRight K x) →
            ∀ v ∈ Bp r, (T₁ * T₂ * T₃ * T₄) v ∈ Bp (r + 1) := by
        intro r hr
        have ⟨hRA, hCyc⟩ := NonAssocRing.isMinusOneOne_iff.mp hA
        let Q : Submodule K (Bp r) := (Bp (r + 1)).comap (Bp r).subtype
        let V := Bp r ⧸ Q
        let liftOp : ∀ (T : Module.End K A),
            (∀ v ∈ Bp r, T v ∈ Bp r) → (∀ v ∈ Bp (r + 1), T v ∈ Bp (r + 1)) →
            Module.End K V := fun T hTr hTr1 ↦
          Submodule.mapQ Q Q (T.restrict hTr) (fun u hu ↦ hTr1 u.val hu)
        have hlift_apply : ∀ (T : Module.End K A) (hTr) (hTr1) (u : Bp r),
            liftOp T hTr hTr1 (Submodule.Quotient.mk u)
              = Submodule.Quotient.mk ⟨T u.val, hTr u.val u.property⟩ := fun _ _ _ _ ↦ rfl
        have hL_pres : ∀ x : A, ∀ r' ≥ 1, ∀ v ∈ Bp r', LinearMap.mulLeft K x v ∈ Bp r' :=
          fun x r' hr' v hv ↦ (hBp_ideal r' hr' x v hv).1
        have hR_pres : ∀ x : A, ∀ r' ≥ 1, ∀ v ∈ Bp r', LinearMap.mulRight K x v ∈ Bp r' :=
          fun x r' hr' v hv ↦ (hBp_ideal r' hr' x v hv).2
        let La : Module.End K V :=
          liftOp (LinearMap.mulLeft K a) (hL_pres a r hr) (hL_pres a (r + 1) (by omega))
        let Ra : Module.End K V :=
          liftOp (LinearMap.mulRight K a) (hR_pres a r hr) (hR_pres a (r + 1) (by omega))
        have hRa2 : Ra * Ra = 0 := by
          ext u
          simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mul_apply_eq_comp,
            LinearMap.zero_apply, Ra, hlift_apply]
          rw [Submodule.Quotient.mk_eq_zero]
          change (u.val * a) * a ∈ Bp (r + 1)
          rw [hRA.right_alt u.val a]
          exact (hBp_mul r hr (a * a) (hsq
              (NonAssocAlgebra.mul_mem_squareSubmodule a a)) u.val u.property).2
        have hLa2 : La * La = Ra * La - La * Ra := by
          ext u
          simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mul_apply_eq_comp,
            LinearMap.sub_apply, La, Ra, hlift_apply]
          rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
            ← map_sub Q.mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          change a * (a * u.val) - ((a * u.val) * a - a * (u.val * a)) ∈ Bp (r + 1)
          have hid : a * (a * u.val) - ((a * u.val) * a - a * (u.val * a)) = (a * a) * u.val := by
            have hc := hCyc a a u.val
            have hra := associator_self_right u.val a
            simp only [associator_apply] at hc hra
            refine sub_eq_zero.mp ?_
            calc
              a * (a * u.val) - ((a * u.val) * a - a * (u.val * a)) - (a * a) * u.val
                  = -(((a * a) * u.val - a * (a * u.val)) + ((a * u.val) * a - a * (u.val * a))
                      + ((u.val * a) * a - u.val * (a * a)))
                    + ((u.val * a) * a - u.val * (a * a)) := by abel
              _ = 0 := by rw [hc, hra]; simp
          rw [hid]
          exact (hBp_mul r hr (a * a) (hsq
              (NonAssocAlgebra.mul_mem_squareSubmodule a a)) u.val u.property).1
        have hlift_mul : ∀ (T : Module.End K A),
            (∃ x, T = LinearMap.mulLeft K x ∨ T = LinearMap.mulRight K x) →
            ∃ (hTr : ∀ v ∈ Bp r, T v ∈ Bp r) (hTr1 : ∀ v ∈ Bp (r + 1), T v ∈ Bp (r + 1))
              (c : K) (f : Module.End K V),
              (f = La ∨ f = Ra) ∧ liftOp T hTr hTr1 = c • f := by
          rintro T ⟨x, rfl | rfl⟩
          · obtain ⟨c, b, hb, rfl⟩ := hdecomp x
            refine ⟨hL_pres _ r hr, hL_pres _ (r + 1) (by omega), c, La, Or.inl rfl, ?_⟩
            ext u
            simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply, La,
              hlift_apply]
            rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← map_smul Q.mkQ,
              Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
            change (c • a + b) * u.val - c • (a * u.val) ∈ Bp (r + 1)
            rw [add_mul, smul_mul_assoc, add_sub_cancel_left]
            exact (hBp_mul r hr b hb u.val u.property).1
          · obtain ⟨c, b, hb, rfl⟩ := hdecomp x
            refine ⟨hR_pres _ r hr, hR_pres _ (r + 1) (by omega), c, Ra, Or.inr rfl, ?_⟩
            ext u
            simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply, Ra,
              hlift_apply]
            rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← map_smul Q.mkQ,
              Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
            change u.val * (c • a + b) - c • (u.val * a) ∈ Bp (r + 1)
            rw [mul_add, mul_smul_comm, add_sub_cancel_left]
            exact (hBp_mul r hr b hb u.val u.property).2
        intro T₁ T₂ T₃ T₄ h₁ h₂ h₃ h₄ v hv
        obtain ⟨h₁r, h₁r1, c₁, f₁, hf₁, heq₁⟩ := hlift_mul T₁ h₁
        obtain ⟨h₂r, h₂r1, c₂, f₂, hf₂, heq₂⟩ := hlift_mul T₂ h₂
        obtain ⟨h₃r, h₃r1, c₃, f₃, hf₃, heq₃⟩ := hlift_mul T₃ h₃
        obtain ⟨h₄r, h₄r1, c₄, f₄, hf₄, heq₄⟩ := hlift_mul T₄ h₄
        have hzero_op :
            liftOp T₁ h₁r h₁r1 * liftOp T₂ h₂r h₂r1 * liftOp T₃ h₃r h₃r1 * liftOp T₄ h₄r h₄r1
              = 0 := by
          rw [heq₁, heq₂, heq₃, heq₄]
          simp only [smul_mul_assoc (α := K), mul_smul_comm (α := K)]
          rw [word_four_eq_zero_of_sq_relations (K := K) hRa2 hLa2 f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄]
          simp only [smul_zero]
        have hval := LinearMap.congr_fun hzero_op (Submodule.Quotient.mk ⟨v, hv⟩)
        simp only [mul_apply_eq_comp, LinearMap.zero_apply, hlift_apply] at hval
        exact (Submodule.Quotient.mk_eq_zero Q).mp hval
      have hiter : ∀ (j : ℕ) (T : Fin (4 * j) → Module.End K A),
          (∀ i, ∃ x : A, T i = LinearMap.mulLeft K x ∨ T i = LinearMap.mulRight K x) →
          ∀ v ∈ Bp 1, (List.ofFn T).prod v ∈ Bp (j + 1) := by
        intro j; induction j with
        | zero =>
          intro T _ v hv
          simpa only [Nat.mul_zero, List.ofFn_zero, List.prod_nil, one_apply_eq_self] using hv
        | succ j ihj =>
          intro T hT v hv
          let Ttail : Fin (4 * j) → Module.End K A := fun i ↦ T ⟨i.val + 4, by omega⟩
          have htail := ihj Ttail (fun i ↦ hT ⟨i.val + 4, by omega⟩) v hv
          have hsplit :
              (List.ofFn T).prod
                = (T ⟨0, by omega⟩ * T ⟨1, by omega⟩ * T ⟨2, by omega⟩ * T ⟨3, by omega⟩)
                  * (List.ofFn Ttail).prod := by
            have hof : List.ofFn T
                = T ⟨0, by omega⟩ :: T ⟨1, by omega⟩ :: T ⟨2, by omega⟩ :: T ⟨3, by omega⟩
                  :: List.ofFn Ttail := by
              refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
              rcases i with _ | _ | _ | _ | i'
              · simp only [List.getElem_ofFn, List.getElem_cons_zero]
              · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
              · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
              · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
              · simp only [List.getElem_ofFn, List.getElem_cons_succ, Ttail]
            rw [hof]; simp only [List.prod_cons, mul_assoc]
          rw [hsplit, mul_apply_eq_comp]
          exact hstep4 (j + 1) (by omega)
            (T ⟨0, by omega⟩) (T ⟨1, by omega⟩) (T ⟨2, by omega⟩) (T ⟨3, by omega⟩)
            (hT ⟨0, by omega⟩) (hT ⟨1, by omega⟩) (hT ⟨2, by omega⟩) (hT ⟨3, by omega⟩) _ htail
      refine isNilpotent_of_forall_mulOp_prod_eq_zero (m := 4 * (k - 1) + 1) fun T hT ↦ ?_
      ext v
      let Tinit : Fin (4 * (k - 1)) → Module.End K A := fun i ↦ T ⟨i.val, by omega⟩
      let Tlast : Module.End K A := T ⟨4 * (k - 1), by omega⟩
      have hsplit : (List.ofFn T).prod = (List.ofFn Tinit).prod * Tlast := by
        have hof : List.ofFn T = List.ofFn Tinit ++ [Tlast] := by
          refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
          simp only [List.getElem_ofFn]
          by_cases hi : i < 4 * (k - 1)
          · rw [List.getElem_append_left (by simpa using hi)]; simp [Tinit]
          · have hi_eq : i = 4 * (k - 1) := by simp at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]; simp [Tlast, hi_eq]
        rw [hof, List.prod_append, List.prod_singleton]
      rw [hsplit, mul_apply_eq_comp, LinearMap.zero_apply]
      have hlast_mem : Tlast v ∈ Bp 1 := by
        rw [hBp1]
        obtain ⟨x, hx | hx⟩ := hT ⟨4 * (k - 1), by omega⟩
        · dsimp only [Tlast]; rw [hx, LinearMap.mulLeft_apply]
          exact hsq (NonAssocAlgebra.mul_mem_squareSubmodule x v)
        · dsimp only [Tlast]; rw [hx, LinearMap.mulRight_apply]
          exact hsq (NonAssocAlgebra.mul_mem_squareSubmodule v x)
      have hmemk := hiter (k - 1) Tinit (fun i ↦ hT ⟨i.val, by omega⟩) (Tlast v) hlast_mem
      rw [Nat.sub_add_cancel hk, hBpk, Submodule.mem_bot] at hmemk
      exact hmemk
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨1, le_rfl, Subsingleton.elim _ _⟩

end MinusOneOneNilpotency

/-! ### 5. Kaygorodov--Popov nilpotency theorem for $(-1, 1)$-algebras -/

section KaygorodovPopov

/-- **Kaygorodov--Popov nilpotency theorem for $(-1, 1)$-algebras.** A finite-dimensional
$(-1, 1)$-algebra over a field of characteristic zero that admits an invertible left Leibniz
derivation of some order $n \ge 2$ is nilpotent. -/
theorem isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne
    {K : Type u} {A : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (hA : NonAssocRing.IsMinusOneOne A)
    (h : ∃ D ∈ NonAssocRing.leftLeibnizDerSet K A, IsUnit D) :
    NonAssocAlgebra.IsNilpotent K A := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : IsRightAlternative A := (NonAssocRing.isMinusOneOne_iff.mp hA).1
  exact isNilpotent_of_isMinusOneOne_of_isRightNilpotent hA
    (isRightNilpotent_of_forall_trace_mulRight_eq_zero
      (trace_mulRight_eq_zero_of_exists_isUnit_leftLeibnizDer h))

/-- **Kaygorodov--Popov characterization of nilpotent $(-1, 1)$-algebras.** A finite-dimensional
$(-1, 1)$-algebra over a field of characteristic zero is nilpotent if and only if it admits an
invertible left Leibniz derivation. -/
theorem isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne
    {K : Type u} {A : Type v} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (hA : NonAssocRing.IsMinusOneOne A) :
    NonAssocAlgebra.IsNilpotent K A ↔
      ∃ D ∈ NonAssocRing.leftLeibnizDerSet K A, IsUnit D :=
  ⟨NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent,
   isNilpotent_of_exists_isUnit_leftLeibnizDer_of_isMinusOneOne hA⟩

end KaygorodovPopov

end PaperLib.NonAssocRing
