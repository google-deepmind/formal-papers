module

public import PaperLib.Algebra.Lie.FreeMetabelian.CyclicTrace
public import PaperLib.Algebra.Lie.FreeMetabelian.FoxDeriv
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame

import TauCeti.Algebra.DirectSum.Internal

/-!
# Free Lie Fox Jacobian, Tame-IAut Factorization, and Cancellation Witnesses

This module develops the Fox Jacobian calculus for automorphisms of `FreeLieAlgebra R X` inside
`FreeAlgebra R X`:

1. **Universal enveloping endomorphisms and Jacobian matrix**:
   `FreeLieAlgebra.toFreeAlgebraAlgHom`, compatibility with `toFreeAlgebra`, composition,
   augmentation, and the Jacobian of `FreeLieAlgebra.linearLieEquiv`.
2. **Tame-`IAut` factorization into rank-1 shear Jacobians**:
   `FreeLieAlgebra.exists_jacobian_eq_prod_rankOne_of_mem_TAut_inter_IAut_one`, showing that over
   any field `K`, every `φ ∈ FreeLieAlgebra.TAut K (Fin n) ∩ LieEquiv.IAut K _ 1` has Fox
   Jacobian factoring as a product of rank-1 matrices `1 + φ ⊗ ψ` with `ε(ψ_j) = 0` and
   `ψ ⬝ᵥ φ = 0`.
3. **Explicit left Fox derivative formulas and non-commutator witnesses**:
   exact left Fox derivative formulas for nested Lie brackets up to degree 4, including
   `leftFoxDeriv_toFreeAlgebra_lie_lie_of_lie_of` (`⁅⁅of a, ⁅of b, of c⁆⁆, of d⁆`),
   `leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_of` (`⁅of a, ⁅of b, ⁅of c, of d⁆⁆⁆`), and
   non-commutator witnesses in `FreeAlgebra.commutatorSubspace`.

## Main declarations

* `FreeLieAlgebra.toFreeAlgebraAlgHom`, `FreeLieAlgebra.jacobian_linearLieEquiv`.
* `FreeLieAlgebra.exists_jacobian_eq_prod_rankOne_of_mem_TAut_inter_IAut_one`.
* `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_of`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_of_of`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_of`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_lie_of_lie_of`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_of`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_lie_of`.
* `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_of_lie_not_mem`,
  `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_lie_not_mem`,
  `FreeLieAlgebra.add_leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_not_mem`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open LieAlgebra
open scoped DirectSum Matrix

noncomputable section

namespace FreeLieAlgebra

/-! ### 1. Universal Enveloping Endomorphisms and Rank-1 Tame-IAut Factorization -/

section ShearFactorization

private def dropGen {R X : Type*} [CommRing R] [DecidableEq X] (i : X) :
    FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R fun j ↦ if j = i then 0 else of R j

private lemma dropGen_homogeneous {R X : Type*} [CommRing R] [DecidableEq X] (i : X) (d : ℕ)
    {y : FreeLieAlgebra R X} (hy : y ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) :
    dropGen (R := R) i y ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h; subst hw
    induction w with
    | ih1 s =>
      rw [TauCeti.FreeLieAlgebra.word_of, FreeMagma.length.eq_1]
      by_cases hs : s = i
      · subst hs; simp [dropGen]
      · simp only [dropGen, lift_of_apply, ite_eq_right hs]
        have hs' := TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R (FreeMagma.of s)
        simpa [TauCeti.FreeLieAlgebra.word_of] using hs'
    | ih2 u v hu hv =>
      rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie,
        show (u * v).length = u.length + v.length from rfl]
      exact SetLike.GradedBracket.bracket_mem hu hv
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

private lemma mem_lieSpan_ne_iff_dropGen {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) {f : FreeLieAlgebra R X} :
    f ∈ LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i}) ↔
      dropGen (R := R) i f = f := by
  constructor
  · intro hf
    let K : LieSubalgebra R (FreeLieAlgebra R X) :=
      { carrier := {y | dropGen (R := R) i y = y}, zero_mem' := map_zero _
        add_mem' := fun {a b} ha hb ↦ by
          change dropGen (R := R) i (a + b) = a + b; rw [map_add, ha, hb]
        smul_mem' := fun r {a} ha ↦ by
          change dropGen (R := R) i (r • a) = r • a; rw [map_smul, ha]
        lie_mem' := fun {a b} ha hb ↦ by
          change dropGen (R := R) i ⁅a, b⁆ = ⁅a, b⁆; rw [LieHom.map_lie, ha, hb] }
    exact (LieSubalgebra.lieSpan_le (K := K).2 (by
      rintro _ ⟨j, hj, rfl⟩; change dropGen (R := R) i (of R j) = of R j
      have hne : j ≠ i := hj; simp [dropGen, hne])) hf
  · intro hfix; rw [← hfix]
    let S := LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})
    let K : LieSubalgebra R (FreeLieAlgebra R X) :=
      { carrier := {y | dropGen (R := R) i y ∈ S}, zero_mem' := by simp [S]
        add_mem' := fun {a b} ha hb ↦ by
          change dropGen (R := R) i (a + b) ∈ S; rw [map_add]; exact add_mem ha hb
        smul_mem' := fun r {a} ha ↦ by
          change dropGen (R := R) i (r • a) ∈ S; rw [map_smul]; exact Submodule.smul_mem _ r ha
        lie_mem' := fun {a b} ha hb ↦ by
          change dropGen (R := R) i ⁅a, b⁆ ∈ S; rw [LieHom.map_lie]; exact S.lie_mem ha hb }
    have htop : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (Set.range (of R)) ≤ K := by
      rw [LieSubalgebra.lieSpan_le]; rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; change dropGen (R := R) j (of R j) ∈ S; simp [dropGen, S]
      · change dropGen (R := R) i (of R j) ∈ S
        simp only [dropGen, lift_of_apply, ite_eq_right hj]
        exact LieSubalgebra.subset_lieSpan ⟨j, hj, rfl⟩
    rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top] at htop
    exact htop (LieSubalgebra.mem_top f)

private lemma freeLieEquiv_ext {R X : Type*} [CommRing R]
    {φ ψ : FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X}
    (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ :=
  LieEquiv.ext fun y ↦ DFunLike.congr_fun (hom_ext h) y

private abbrev ShearElem (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) :=
  ↥((LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 :
      LieSubalgebra R (FreeLieAlgebra R (Fin n))) ⊓
    LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ i}))

private def shearAutAt {R : Type*} [CommRing R] {n : ℕ} {i : Fin n}
    (f : ShearElem R n i) : FreeLieAlgebra R (Fin n) ≃ₗ⁅R⁆ FreeLieAlgebra R (Fin n) :=
  elemLieEquiv i 1 ⟨(f : FreeLieAlgebra R (Fin n)), f.property.2⟩

private lemma shearAutAt_inv {R : Type*} [CommRing R] {n : ℕ} {i : Fin n}
    (f : ShearElem R n i) : (shearAutAt f)⁻¹ = shearAutAt (-f) := by
  rw [inv_eq_iff_mul_eq_one]; apply freeLieEquiv_ext; intro k
  change (shearAutAt f) ((shearAutAt (-f)) (of R k)) = of R k
  by_cases hk : k = i
  · subst hk
    have hneg : (shearAutAt (-f)) (of R k) = of R k - (f : FreeLieAlgebra R (Fin n)) := by
      simp only [shearAutAt, elemLieEquiv_apply_same, Units.val_one, one_smul]
      rw [NegMemClass.coe_neg, sub_eq_add_neg]
    have hpos : (shearAutAt f) (of R k) = of R k + (f : FreeLieAlgebra R (Fin n)) := by
      simp only [shearAutAt, elemLieEquiv_apply_same, Units.val_one, one_smul]
    have hfix : (shearAutAt f) (f : FreeLieAlgebra R (Fin n)) = f := by
      let K : LieSubalgebra R (FreeLieAlgebra R (Fin n)) :=
        { carrier := {y | shearAutAt f y = y}, zero_mem' := map_zero _
          add_mem' := fun {a b} ha hb ↦ by
            change shearAutAt f (a + b) = a + b; rw [map_add, ha, hb]
          smul_mem' := fun r {a} ha ↦ by
            change shearAutAt f (r • a) = r • a; rw [map_smul, ha]
          lie_mem' := fun {a b} ha hb ↦ by
            change shearAutAt f ⁅a, b⁆ = ⁅a, b⁆; rw [LieEquiv.map_lie, ha, hb] }
      exact (LieSubalgebra.lieSpan_le (K := K).2 (by
        rintro _ ⟨j, hj, rfl⟩; change shearAutAt f (of R j) = of R j
        exact elemLieEquiv_apply_ne (show j ≠ k from hj) 1 _)) f.property.2
    rw [hneg, map_sub, hpos, hfix, add_sub_cancel_right]
  · simp [shearAutAt, elemLieEquiv_apply_ne hk]

private lemma elemLieEquiv_eq_shear_mul_linear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ i})) :
    ∃ (g : ShearElem R n i) (M : GL (Fin n) R),
      elemLieEquiv i α f = shearAutAt g * linearLieEquiv R (Fin n) M := by
  classical
  let π := dropGen (R := R) i
  have hπf : π f = f := (mem_lieSpan_ne_iff_dropGen i).1 f.property
  let f₁ : FreeLieAlgebra R (Fin n) :=
    (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n))
      (f : FreeLieAlgebra R (Fin n)) 1 : _)
  let f' : FreeLieAlgebra R (Fin n) := (f : FreeLieAlgebra R (Fin n)) - f₁
  have hf₁_deg : f₁ ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n) 1 :=
    (DirectSum.decompose _ (f : FreeLieAlgebra R (Fin n)) 1).property
  have hπf₁ : π f₁ = f₁ := by
    have hcomp := DirectSum.map_decompose_shift
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n))
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n)) π.toAddMonoidHom id
      Function.injective_id (fun d _ hy ↦ dropGen_homogeneous i d hy) 1
      (f : FreeLieAlgebra R (Fin n))
    simpa [f₁, hπf] using hcomp
  have hf₁_span : f₁ ∈ LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n))
      (of R '' {j | j ≠ i}) := (mem_lieSpan_ne_iff_dropGen i).2 hπf₁
  have hf'_der : f' ∈ LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 := by
    rw [← tailSubmodule_one, mem_tailSubmodule_iff]
    intro d hd; rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simpa [TauCeti.FreeLieAlgebra.homogeneousSubmodule_zero] using
        (DirectSum.decompose
          (TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n)) f' 0).property
    · change (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n))
        ((f : FreeLieAlgebra R (Fin n)) - f₁) 1 : FreeLieAlgebra R (Fin n)) = 0
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_same _ hf₁_deg, sub_self]
  have hf₁_span_of : f₁ ∈ Submodule.span R (Set.range (of R)) := by
    simpa [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one] using hf₁_deg
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf₁_span_of
  have hci : c i = 0 := by
    let K : LieSubalgebra R (FreeLieAlgebra R (Fin n)) :=
      { carrier := {w | FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
          (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R (Fin n)) w) i = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
            (LieAlgebra.Abelianization.mk R _ (a + b)) i = 0
          simp only [map_add, add_apply]; rw [ha, hb, add_zero]
        smul_mem' := fun r {a} ha ↦ by
          change FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
            (LieAlgebra.Abelianization.mk R _ (r • a)) i = 0
          simp only [map_smul, smul_apply, smul_eq_mul]; rw [ha, mul_zero]
        lie_mem' := fun {a b} _ _ ↦ by
          change FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
            (LieAlgebra.Abelianization.mk R _ ⁅a, b⁆) i = 0
          rw [LieAlgebra.Abelianization.mk_lie, map_zero, zero_apply] }
    have h1 : FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
        (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R (Fin n)) f₁) i = 0 :=
      (LieSubalgebra.lieSpan_le (K := K).2 (by
        rintro _ ⟨j, hj, rfl⟩
        change FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
          (LieAlgebra.Abelianization.mk R _ (of R j)) i = 0
        simp [hj.symm])) hf₁_span
    have h1' : FreeLieAlgebra.abelianizationLinearEquiv R (Fin n)
        (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R (Fin n)) f₁) = c := by
      rw [← hc]; simp only [Finsupp.sum, map_sum, map_smul,
        FreeLieAlgebra.abelianizationLinearEquiv_mk_of, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.sum_single c
    rwa [h1'] at h1
  let A : Matrix (Fin n) (Fin n) R :=
    fun p q ↦ if q = i then (if p = i then (α : R) else c p) else if p = q then 1 else 0
  let B : Matrix (Fin n) (Fin n) R :=
    fun p q ↦ if q = i then (if p = i then (↑α⁻¹ : R) else -(↑α⁻¹ : R) * c p) else
      if p = q then 1 else 0
  have hAB : A * B = 1 := by
    ext p q; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hq : q = i
    · subst hq; by_cases hp : p = q
      · subst hp
        rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [A, B, hr, hr.symm])
          (fun h ↦ absurd (Finset.mem_univ p) h)]
        simp [A, B]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
        have hzero : (∑ r ∈ (Finset.univ.erase q).erase p, A p r * B r q) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hrp := (Finset.mem_erase.mp hr).1
            have hrq := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [A, B, hrp.symm, hrq]
        rw [hzero, add_zero]
        simp only [A, B, hp, ↓reduceIte, one_mul]
        ring
    · rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [B, hq, hr])
        (fun h ↦ absurd (Finset.mem_univ q) h)]
      simp [A, B, hq]
  have hBA : B * A = 1 := by
    ext p q; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hq : q = i
    · subst hq; by_cases hp : p = q
      · subst hp
        rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [A, B, hr, hr.symm])
          (fun h ↦ absurd (Finset.mem_univ p) h)]
        simp [A, B]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
        have hzero : (∑ r ∈ (Finset.univ.erase q).erase p, B p r * A r q) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hrp := (Finset.mem_erase.mp hr).1
            have hrq := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [A, B, hrp.symm, hrq]
        rw [hzero, add_zero]
        simp only [A, B, hp, ↓reduceIte, one_mul]
        have hinv : (↑α⁻¹ : R) * ↑α = 1 := Units.inv_mul α
        calc (-↑α⁻¹ * c p) * ↑α + c p
          _ = -(((↑α⁻¹ : R) * ↑α) * c p) + c p := by ring
          _ = 0 := by rw [hinv, one_mul, neg_add_cancel]
    · rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [A, hq, hr])
        (fun h ↦ absurd (Finset.mem_univ q) h)]
      simp [A, B, hq]
  let g : ShearElem R n i := ⟨(↑α⁻¹ : R) • f',
    (LieAlgebra.derivedSeries R _ 1).smul_mem _ hf'_der,
    Submodule.smul_mem _ _ (Submodule.sub_mem _ f.property hf₁_span)⟩
  refine ⟨g, ⟨A, B, hAB, hBA⟩, ?_⟩
  apply freeLieEquiv_ext; intro k
  rw [LieEquiv.aut_mul_apply, linearLieEquiv_apply_of]
  by_cases hk : k = i
  · subst hk
    have hsum : (∑ j : Fin n, A j k • of R j) = (α : R) • of R k + f₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [A, ↓reduceIte]
      congr 1; rw [← hc, Finsupp.sum_fintype c (fun j a ↦ a • of R j) (fun _ ↦ zero_smul _ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hci, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    have hfix : (shearAutAt g) f₁ = f₁ := by
      let K : LieSubalgebra R (FreeLieAlgebra R (Fin n)) :=
        { carrier := {y | shearAutAt g y = y}, zero_mem' := map_zero _
          add_mem' := fun {a b} ha hb ↦ by
            change shearAutAt g (a + b) = a + b; rw [map_add, ha, hb]
          smul_mem' := fun r {a} ha ↦ by
            change shearAutAt g (r • a) = r • a; rw [map_smul, ha]
          lie_mem' := fun {a b} ha hb ↦ by
            change shearAutAt g ⁅a, b⁆ = ⁅a, b⁆; rw [LieEquiv.map_lie, ha, hb] }
      exact (LieSubalgebra.lieSpan_le (K := K).2 (by
        rintro _ ⟨j, hj, rfl⟩; change shearAutAt g (of R j) = of R j
        exact elemLieEquiv_apply_ne (show j ≠ k from hj) 1 _)) hf₁_span
    rw [hsum, map_add, map_smul, hfix]
    simp only [shearAutAt, elemLieEquiv_apply_same, Units.val_one, one_smul, g, smul_add,
      smul_smul, Units.mul_inv, one_smul, f']; abel
  · have hsum : (∑ j : Fin n, A j k • of R j) = of R k := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [A, hk, hj])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp [A, hk]
    rw [hsum]; simp [shearAutAt, elemLieEquiv_apply_ne hk]

private abbrev ConjShear (R : Type*) [CommRing R] (n : ℕ) :=
  Σ (i : Fin n), GL (Fin n) R × ShearElem R n i

private def conjShearToAut {R : Type*} [CommRing R] {n : ℕ} (s : ConjShear R n) :
    FreeLieAlgebra R (Fin n) ≃ₗ⁅R⁆ FreeLieAlgebra R (Fin n) :=
  (linearLieEquiv R (Fin n) s.2.1)⁻¹ * shearAutAt s.2.2 * linearLieEquiv R (Fin n) s.2.1

private lemma conj_list_conjShears {R : Type*} [CommRing R] {n : ℕ} (M : GL (Fin n) R)
    (l : List (ConjShear R n)) :
    linearLieEquiv R (Fin n) M * (l.map conjShearToAut).prod * (linearLieEquiv R (Fin n) M)⁻¹ =
      ((l.map fun s ↦ ⟨s.1, s.2.1 * M⁻¹, s.2.2⟩).map conjShearToAut).prod := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    calc linearLieEquiv R (Fin n) M * (conjShearToAut s * (rest.map conjShearToAut).prod) *
          (linearLieEquiv R (Fin n) M)⁻¹
      _ = (linearLieEquiv R (Fin n) M * conjShearToAut s * (linearLieEquiv R (Fin n) M)⁻¹) *
            (linearLieEquiv R (Fin n) M * (rest.map conjShearToAut).prod *
              (linearLieEquiv R (Fin n) M)⁻¹) := by group
      _ = conjShearToAut ⟨s.1, s.2.1 * M⁻¹, s.2.2⟩ * _ := by
          rw [ih]; congr 1
          simp only [conjShearToAut, map_mul, map_inv, mul_inv_rev]
          group

private lemma inv_list_conjShears {R : Type*} [CommRing R] {n : ℕ} (M : GL (Fin n) R)
    (l : List (ConjShear R n)) :
    (linearLieEquiv R (Fin n) M)⁻¹ * (l.map conjShearToAut).prod⁻¹ * linearLieEquiv R (Fin n) M =
      ((l.reverse.map fun s ↦ ⟨s.1, s.2.1 * M, -s.2.2⟩).map conjShearToAut).prod := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    calc (linearLieEquiv R (Fin n) M)⁻¹ * ((rest.map conjShearToAut).prod⁻¹ *
            (conjShearToAut s)⁻¹) * linearLieEquiv R (Fin n) M
      _ = ((linearLieEquiv R (Fin n) M)⁻¹ * (rest.map conjShearToAut).prod⁻¹ *
            linearLieEquiv R (Fin n) M) *
            ((linearLieEquiv R (Fin n) M)⁻¹ * (conjShearToAut s)⁻¹ *
              linearLieEquiv R (Fin n) M) := by group
      _ = _ * conjShearToAut ⟨s.1, s.2.1 * M, -s.2.2⟩ := by
          rw [ih]; congr 1
          simp only [conjShearToAut, map_mul, mul_inv_rev, inv_inv, shearAutAt_inv]
          group

private lemma tame_eq_conjShears_mul_linear {K : Type*} [Field K] {n : ℕ}
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)} (hφ : φ ∈ TAut K (Fin n)) :
    ∃ (l : List (ConjShear K n)) (M : GL (Fin n) K),
      φ = (l.map conjShearToAut).prod * linearLieEquiv K (Fin n) M := by
  rw [TAut_def] at hφ
  induction hφ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, α, f, rfl⟩ := hx
    obtain ⟨g, M, hsplit⟩ := elemLieEquiv_eq_shear_mul_linear i α f
    refine ⟨[⟨i, 1, g⟩], M, ?_⟩; simpa [conjShearToAut] using hsplit
  | one => exact ⟨[], 1, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨lx, Mx, rfl⟩ := ihx; obtain ⟨ly, My, rfl⟩ := ihy
    refine ⟨lx ++ ly.map fun s ↦ ⟨s.1, s.2.1 * Mx⁻¹, s.2.2⟩, Mx * My, ?_⟩
    calc ((lx.map conjShearToAut).prod * linearLieEquiv K (Fin n) Mx) *
          ((ly.map conjShearToAut).prod * linearLieEquiv K (Fin n) My)
      _ = (lx.map conjShearToAut).prod *
            (linearLieEquiv K (Fin n) Mx * (ly.map conjShearToAut).prod *
              (linearLieEquiv K (Fin n) Mx)⁻¹) *
            (linearLieEquiv K (Fin n) Mx * linearLieEquiv K (Fin n) My) := by group
      _ = _ := by rw [conj_list_conjShears, List.map_append, List.prod_append, map_mul, mul_assoc]
  | inv x _ ihx =>
    obtain ⟨lx, Mx, rfl⟩ := ihx
    refine ⟨lx.reverse.map fun s ↦ ⟨s.1, s.2.1 * Mx, -s.2.2⟩, Mx⁻¹, ?_⟩
    rw [mul_inv_rev, ← map_inv]
    calc (linearLieEquiv K (Fin n) Mx)⁻¹ * (lx.map conjShearToAut).prod⁻¹
      _ = ((linearLieEquiv K (Fin n) Mx)⁻¹ * (lx.map conjShearToAut).prod⁻¹ *
            linearLieEquiv K (Fin n) Mx) * (linearLieEquiv K (Fin n) Mx)⁻¹ := by group
      _ = _ := by rw [inv_list_conjShears, map_inv]

private lemma tame_inter_IAut_eq_conjShears {K : Type*} [Field K] {n : ℕ}
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)}
    (hTame : φ ∈ TAut K (Fin n))
    (hIAut : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1) :
    ∃ l : List (ConjShear K n), φ = (l.map conjShearToAut).prod := by
  obtain ⟨l, M, rfl⟩ := tame_eq_conjShears_mul_linear hTame
  have hP : (l.map conjShearToAut).prod ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1 :=
    Subgroup.list_prod_mem _ fun s hs ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
      have hsc : shearAutAt c.2.2 ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1 := by
        rw [mem_IAut_iff_of]; intro k
        by_cases hk : k = c.1
        · subst hk; simp only [shearAutAt, elemLieEquiv_apply_same, Units.val_one, one_smul,
            add_sub_cancel_left]; rw [tailSubmodule_one]; exact c.2.2.property.1
        · simp [shearAutAt, elemLieEquiv_apply_ne hk]
      simpa [conjShearToAut, inv_inv] using
        (LieEquiv.instNormalIAut (R := K) (L := FreeLieAlgebra K (Fin n)) 1).conj_mem
          (shearAutAt c.2.2) hsc ((linearLieEquiv K (Fin n) c.2.1)⁻¹)
  have hL : linearLieEquiv K (Fin n) M ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1 := by
    simpa [mul_assoc] using mul_mem (inv_mem hP) hIAut
  have hM_mem : FreeMetabelianLie.linearLieEquiv K (Fin n) M ∈
      LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 := by
    rw [← toMetabelianAut_linearLieEquiv, FreeMetabelianLie.mem_IAut_iff_of]
    rw [mem_IAut_iff_of] at hL; intro x
    have hx := hL x; rw [FreeLieAlgebra.tailSubmodule_one] at hx
    rw [FreeMetabelianLie.tailSubmodule_one]
    have hmk : toMetabelianAut K (Fin n) (linearLieEquiv K (Fin n) M)
        (FreeMetabelianLie.of K x) - FreeMetabelianLie.of K x =
        FreeMetabelianLie.mk K (Fin n) (linearLieEquiv K (Fin n) M (of K x) - of K x) := by
      simp [FreeMetabelianLie.mk_of, map_sub]
    rw [hmk]
    exact LieIdeal.mem_comap.mp (by rw [FreeMetabelianLie.derivedSeries_one_comap]; exact hx)
  rw [← FreeMetabelianLie.ker_abelianizationGLHom, MonoidHom.mem_ker,
    FreeMetabelianLie.abelianizationGLHom_linearLieEquiv] at hM_mem
  exact ⟨l, by simp [hM_mem]⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The `R`-algebra endomorphism of `FreeAlgebra R X` induced by a Lie endomorphism of
`FreeLieAlgebra R X`. -/
def toFreeAlgebraAlgHom {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
  FreeAlgebra.lift R fun x ↦ toFreeAlgebra R X (φ (of R x))

theorem toFreeAlgebraAlgHom_def {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) :
    toFreeAlgebraAlgHom φ = FreeAlgebra.lift R fun x ↦ toFreeAlgebra R X (φ (of R x)) := rfl

@[simp]
theorem toFreeAlgebraAlgHom_ι {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) (x : X) :
    toFreeAlgebraAlgHom φ (FreeAlgebra.ι R x) = toFreeAlgebra R X (φ (of R x)) := by
  simp [toFreeAlgebraAlgHom]

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem toFreeAlgebraAlgHom_toFreeAlgebra {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) (u : FreeLieAlgebra R X) :
    toFreeAlgebraAlgHom φ (toFreeAlgebra R X u) = toFreeAlgebra R X (φ u) := by
  have hcomp : (toFreeAlgebraAlgHom φ).toLieHom.comp (toFreeAlgebra R X) =
      (toFreeAlgebra R X).comp φ := by
    ext x
    change toFreeAlgebraAlgHom φ (toFreeAlgebra R X (of R x)) = toFreeAlgebra R X (φ (of R x))
    rw [toFreeAlgebra_of, toFreeAlgebraAlgHom_ι]
  exact LieHom.congr_fun hcomp u

@[simp]
theorem toFreeAlgebraAlgHom_comp {R X : Type*} [CommRing R]
    (φ ψ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) :
    toFreeAlgebraAlgHom (φ.comp ψ) =
      (toFreeAlgebraAlgHom φ).comp (toFreeAlgebraAlgHom ψ) := by
  apply FreeAlgebra.hom_ext; ext x
  simp only [Function.comp_apply, AlgHom.comp_apply, toFreeAlgebraAlgHom_ι, LieHom.comp_apply]
  exact (toFreeAlgebraAlgHom_toFreeAlgebra φ (ψ (of R x))).symm

@[simp]
theorem toFreeAlgebraAlgHom_id {R X : Type*} [CommRing R] :
    toFreeAlgebraAlgHom (LieHom.id : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) =
      AlgHom.id R (FreeAlgebra R X) := by
  ext x; simp [toFreeAlgebraAlgHom]

theorem algebraMapInv_toFreeAlgebraAlgHom {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) (x : X) :
    FreeAlgebra.algebraMapInv (toFreeAlgebraAlgHom φ (FreeAlgebra.ι R x)) = 0 := by
  simp [toFreeAlgebraAlgHom_ι, FreeLieAlgebra.algebraMapInv_toFreeAlgebra]

@[simp]
theorem toFreeAlgebraAlgHom_preserves_algebraMapInv {R X : Type*} [CommRing R]
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) (f : FreeAlgebra R X) :
    FreeAlgebra.algebraMapInv (toFreeAlgebraAlgHom φ f) = FreeAlgebra.algebraMapInv f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [AlgHom.commutes]
  | grade1 x => rw [algebraMapInv_toFreeAlgebraAlgHom]; simp [FreeAlgebra.algebraMapInv]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma leftFoxDeriv_toFreeAlgebra_dropGen {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) (u : FreeLieAlgebra R X) :
    FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X (dropGen (R := R) i u)) = 0 := by
  rw [← toFreeAlgebraAlgHom_toFreeAlgebra]
  have h0 : ∀ f : FreeAlgebra R X,
      FreeAlgebra.leftFoxDeriv R i (toFreeAlgebraAlgHom (dropGen (R := R) i) f) = 0 := by
    intro f; induction f using FreeAlgebra.induction with
    | grade0 r => simp [AlgHom.commutes]
    | grade1 x =>
      simp only [toFreeAlgebraAlgHom_ι, dropGen, FreeLieAlgebra.lift_of_apply]
      split_ifs with hx
      · simp
      · rw [toFreeAlgebra_of, FreeAlgebra.leftFoxDeriv_ι, ite_eq_right (fun h ↦ hx h.symm)]
    | mul a b ha hb => simp [FreeAlgebra.leftFoxDeriv_mul, ha, hb]
    | add a b ha hb => simp [map_add, ha, hb]
  exact h0 _

/-- The Fox Jacobian of `linearLieEquiv R X M` equals the transpose of `M`. -/
theorem jacobian_linearLieEquiv {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (M : GL X R) :
    FreeAlgebra.jacobian (toFreeAlgebraAlgHom (linearLieEquiv R X M).toLieHom) =
      ((M : Matrix X X R)ᵀ).map (algebraMap R (FreeAlgebra R X)) := by
  ext i j
  rw [FreeAlgebra.jacobian_apply, toFreeAlgebraAlgHom_ι]
  change FreeAlgebra.leftFoxDeriv R j (toFreeAlgebra R X (linearLieEquiv R X M (of R i))) =
    algebraMap R (FreeAlgebra R X) (M j i)
  rw [linearLieEquiv_apply_of, map_sum, map_sum]; simp [Algebra.smul_def]

private lemma jacobian_conjShearToAut {R : Type*} [CommRing R] {n : ℕ} (s : ConjShear R n) :
    ∃ (φ : Fin n → R) (ψ : Fin n → FreeAlgebra R (Fin n)),
      (∀ j, FreeAlgebra.algebraMapInv (ψ j) = 0) ∧
      ψ ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ φ) = 0 ∧
      FreeAlgebra.jacobian (toFreeAlgebraAlgHom (conjShearToAut s).toLieHom) =
        1 + Matrix.vecMulVec (algebraMap R (FreeAlgebra R (Fin n)) ∘ φ) ψ := by
  obtain ⟨i, A, g⟩ := s
  let τ := shearAutAt g; let α := linearLieEquiv R (Fin n) A
  have hcomp : (conjShearToAut ⟨i, A, g⟩).toLieHom =
      α⁻¹.toLieHom.comp (τ.toLieHom.comp α.toLieHom) := rfl
  have hJ : FreeAlgebra.jacobian (toFreeAlgebraAlgHom (conjShearToAut ⟨i, A, g⟩).toLieHom) =
      (toFreeAlgebraAlgHom α⁻¹.toLieHom).mapMatrix
        ((toFreeAlgebraAlgHom τ.toLieHom).mapMatrix
          (FreeAlgebra.jacobian (toFreeAlgebraAlgHom α.toLieHom)) *
        FreeAlgebra.jacobian (toFreeAlgebraAlgHom τ.toLieHom)) *
      FreeAlgebra.jacobian (toFreeAlgebraAlgHom α⁻¹.toLieHom) := by
    rw [hcomp, toFreeAlgebraAlgHom_comp,
      FreeAlgebra.jacobian_comp _ _ (algebraMapInv_toFreeAlgebraAlgHom _),
      toFreeAlgebraAlgHom_comp, FreeAlgebra.jacobian_comp _ _ (algebraMapInv_toFreeAlgebraAlgHom _)]
  have hmap_scalar : ∀ (f : FreeAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Fin n))
      (C : Matrix (Fin n) (Fin n) R),
      f.mapMatrix (C.map (algebraMap R (FreeAlgebra R (Fin n)))) =
        C.map (algebraMap R (FreeAlgebra R (Fin n))) := fun f C ↦ by
    ext p q; simp [AlgHom.commutes]
  let row : Fin n → FreeAlgebra R (Fin n) :=
    fun j ↦ FreeAlgebra.leftFoxDeriv R j (toFreeAlgebra R (Fin n) g.val)
  have hrow_i : row i = 0 := by
    have hfix : dropGen (R := R) i g.val = g.val :=
      (mem_lieSpan_ne_iff_dropGen i).1 g.property.2
    simpa [row, hfix] using leftFoxDeriv_toFreeAlgebra_dropGen i g.val
  have hrow_aug : ∀ j, FreeAlgebra.algebraMapInv (row j) = 0 := fun j ↦ by
    have hg_der : g.val ∈ tailSubmodule R (Fin n) 1 := by
      rw [tailSubmodule_one]; exact g.property.1
    have hg_ge := toFreeAlgebra_mem_wordGeIdeal hg_der
    refine FreeAlgebra.algebraMapInv_eq_zero_iff_mem_wordGeIdeal_one.mpr fun w hw ↦ ?_
    rw [FreeAlgebra.coeff_leftFoxDeriv]
    exact hg_ge (w * FreeMonoid.of j) (by simpa [FreeMonoid.toList_mul] using hw)
  have hJτ : FreeAlgebra.jacobian (toFreeAlgebraAlgHom τ.toLieHom) =
      1 + Matrix.vecMulVec (Pi.single i (1 : FreeAlgebra R (Fin n))) row := by
    ext p q; rw [FreeAlgebra.jacobian_apply, toFreeAlgebraAlgHom_ι]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases hp : p = i
    · subst hp; change FreeAlgebra.leftFoxDeriv R q (toFreeAlgebra R (Fin n) (τ (of R p))) = _
      simp only [τ, shearAutAt, elemLieEquiv_apply_same, Units.val_one, one_smul, map_add,
        toFreeAlgebra_of, FreeAlgebra.leftFoxDeriv_ι, row]
      by_cases hq : q = p
      · subst hq; simp
      · have hqp : p ≠ q := Ne.symm hq
        simp only [ite_eq_right hq, ite_eq_right hqp, ↓reduceIte, zero_add, one_mul]
    · change FreeAlgebra.leftFoxDeriv R q (toFreeAlgebra R (Fin n) (τ (of R p))) = _
      by_cases hq : q = p
      · subst hq; simp [τ, shearAutAt, elemLieEquiv_apply_ne hp, hp]
      · have hqp : p ≠ q := Ne.symm hq
        simp only [τ, shearAutAt, elemLieEquiv_apply_ne hp, toFreeAlgebra_of,
          FreeAlgebra.leftFoxDeriv_ι, ite_eq_right hp, ite_eq_right hq, ite_eq_right hqp,
          zero_mul, add_zero]
  let C : Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)) :=
    ((A : Matrix (Fin n) (Fin n) R)ᵀ).map (algebraMap R (FreeAlgebra R (Fin n)))
  let Cinv : Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n)) :=
    (((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ).map
      (algebraMap R (FreeAlgebra R (Fin n)))
  have hCCinv : C * Cinv = 1 := by
    have hmul : ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (A : Matrix (Fin n) (Fin n) R) = 1 := by simp
    ext p q
    have h1 : ((((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        (A : Matrix (Fin n) (Fin n) R))ᵀ) p q = (1 : Matrix (Fin n) (Fin n) R)ᵀ p q :=
      congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ Mᵀ p q) hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    have h2 := congrArg (algebraMap R (FreeAlgebra R (Fin n))) h1
    rw [map_sum] at h2
    have h2' : ∑ x : Fin n, algebraMap R (FreeAlgebra R (Fin n))
        ((A : Matrix (Fin n) (Fin n) R) x p *
          ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) q x) =
        if p = q then 1 else 0 := by
      rw [h2]; by_cases hpq : p = q <;> simp [hpq]
    simp only [C, Cinv, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.one_apply]
    rw [← h2']; refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (map_mul _ _ _).symm
  let φ : Fin n → R := fun p ↦ (A : Matrix (Fin n) (Fin n) R) i p
  let ψ : Fin n → FreeAlgebra R (Fin n) := fun q ↦
    ∑ j : Fin n, toFreeAlgebraAlgHom α⁻¹.toLieHom (row j) *
      algebraMap R (FreeAlgebra R (Fin n)) ((A⁻¹ : GL (Fin n) R) q j)
  refine ⟨φ, ψ, fun q ↦ ?_, ?_, ?_⟩
  · rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul, toFreeAlgebraAlgHom_preserves_algebraMapInv, hrow_aug j, zero_mul]
  · calc ψ ⬝ᵥ (algebraMap R (FreeAlgebra R (Fin n)) ∘ φ)
      _ = ∑ j : Fin n, toFreeAlgebraAlgHom α⁻¹.toLieHom (row j) *
            algebraMap R (FreeAlgebra R (Fin n))
              (∑ q : Fin n, (A⁻¹ : GL (Fin n) R) q j * A i q) := by
          simp only [dotProduct, ψ, φ, Function.comp_apply, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, map_sum]; congr 1
          exact Finset.sum_congr rfl fun q _ ↦ (map_mul _ _ _).symm
      _ = ∑ j : Fin n, toFreeAlgebraAlgHom α⁻¹.toLieHom (row j) *
            algebraMap R (FreeAlgebra R (Fin n)) (if i = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
          have hmul : (A : Matrix (Fin n) (Fin n) R) *
              ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by simp
          have hent := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i j) hmul
          rw [Matrix.mul_apply, Matrix.one_apply] at hent
          rw [← hent]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      _ = 0 := by simp [apply_ite, hrow_i]
  · rw [hJ, jacobian_linearLieEquiv, show (α⁻¹ : _).toLieHom =
        (linearLieEquiv R (Fin n) A⁻¹).toLieHom from
        congrArg LieEquiv.toLieHom (map_inv (linearLieEquiv R (Fin n)) A),
      jacobian_linearLieEquiv, hmap_scalar, hJτ]
    change (toFreeAlgebraAlgHom α⁻¹.toLieHom).mapMatrix
        (C * (1 + Matrix.vecMulVec (Pi.single i (1 : FreeAlgebra R (Fin n))) row)) * Cinv = _
    rw [Matrix.mul_add, Matrix.mul_one, map_add, map_mul, hmap_scalar, add_mul, hCCinv]
    congr 1; ext p q
    rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Function.comp_apply]
    let f_inv := toFreeAlgebraAlgHom α⁻¹.toLieHom
    calc ∑ s : Fin n,
          (C * f_inv.mapMatrix
            (Matrix.vecMulVec (Pi.single i (1 : FreeAlgebra R (Fin n))) row)) p s * Cinv s q
      _ = ∑ s : Fin n, (C p i * f_inv (row s)) * Cinv s q := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * Cinv s q) ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single i
            (fun b _ hb ↦ by simp [Matrix.vecMulVec_apply, hb])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))]
          simp [Matrix.vecMulVec_apply]
      _ = C p i * ∑ s : Fin n, f_inv (row s) * Cinv s q := by
          simp only [mul_assoc, Finset.mul_sum]
      _ = algebraMap R (FreeAlgebra R (Fin n)) (φ p) * ψ q := rfl

private lemma mapMatrix_list_prod {R S : Type*} [Semiring R] [Semiring S] {n : Type*}
    [Fintype n] [DecidableEq n] (f : R →+* S) (l : List (Matrix n n R)) :
    f.mapMatrix l.prod = (l.map f.mapMatrix).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [map_mul, ih]

private lemma jacobian_prod_conjShears {K : Type*} [Field K] {n : ℕ}
    (l : List (ConjShear K n)) :
    ∃ factors : List ((Fin n → K) × (Fin n → FreeAlgebra K (Fin n))),
      (∀ p ∈ factors, (∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) ∧
        p.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1) = 0) ∧
      FreeAlgebra.jacobian (toFreeAlgebraAlgHom (l.map conjShearToAut).prod.toLieHom) =
        (factors.map fun p ↦
          1 + Matrix.vecMulVec (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1) p.2).prod := by
  induction l with
  | nil =>
    refine ⟨[], fun _ h ↦ by simp at h, ?_⟩
    simp only [List.map_nil, List.prod_nil]
    change FreeAlgebra.jacobian (toFreeAlgebraAlgHom LieHom.id) = 1
    rw [toFreeAlgebraAlgHom_id]; ext i j
    simp [FreeAlgebra.jacobian_apply, Matrix.one_apply, eq_comm]
  | cons s rest ih =>
    obtain ⟨factors, hfactors, hJrest⟩ := ih
    obtain ⟨φ, ψ, hψ_aug, hψ_dot, hJs⟩ := jacobian_conjShearToAut s
    let f_s := toFreeAlgebraAlgHom (conjShearToAut s).toLieHom
    let f_rest := toFreeAlgebraAlgHom (rest.map conjShearToAut).prod.toLieHom
    refine ⟨(factors.map fun q ↦ (q.1, fun j ↦ f_s (q.2 j))) ++ [(φ, ψ)], ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hmem | hmem
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        refine ⟨fun j ↦ ?_, ?_⟩
        · rw [toFreeAlgebraAlgHom_preserves_algebraMapInv, (hfactors p hp).1 j]
        · calc (fun j ↦ f_s (p.2 j)) ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1)
            _ = f_s (p.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1)) := by
                simp only [dotProduct, map_sum, map_mul, Function.comp_apply, AlgHom.commutes]
            _ = 0 := by rw [(hfactors p hp).2, map_zero]
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hψ_aug, hψ_dot⟩
    · have hcomp : ((s :: rest).map conjShearToAut).prod.toLieHom =
          (conjShearToAut s).toLieHom.comp (rest.map conjShearToAut).prod.toLieHom := rfl
      rw [hcomp, toFreeAlgebraAlgHom_comp,
        FreeAlgebra.jacobian_comp f_s f_rest (fun x ↦ algebraMapInv_toFreeAlgebraAlgHom _ x),
        hJrest, hJs, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1; change f_s.toRingHom.mapMatrix _ = _
      rw [mapMatrix_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun q _ ↦ ?_)
      ext a b
      simp only [f_s, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Function.comp_apply]
      rw [map_add, map_mul]
      congr 1
      · by_cases hab : a = b <;> simp [hab]
      · simp [RingHom.coe_coe, AlgHom.commutes]

/-- Every `φ ∈ FreeLieAlgebra.TAut K (Fin n) ∩ LieEquiv.IAut K _ 1` over a field `K` has Fox
Jacobian factoring as a product of rank-1 matrices `1 + φ_s ⊗ ψ_s` with `ε(ψ_{s,j}) = 0` and
`ψ_s ⬝ᵥ φ_s = 0`. -/
theorem exists_jacobian_eq_prod_rankOne_of_mem_TAut_inter_IAut_one
    {K : Type*} [Field K] {n : ℕ}
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)}
    (hTame : φ ∈ TAut K (Fin n))
    (hIAut : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 1) :
    ∃ factors : List ((Fin n → K) × (Fin n → FreeAlgebra K (Fin n))),
      (∀ p ∈ factors, (∀ j, FreeAlgebra.algebraMapInv (p.2 j) = 0) ∧
        p.2 ⬝ᵥ (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1) = 0) ∧
      FreeAlgebra.jacobian (toFreeAlgebraAlgHom φ.toLieHom) =
        (factors.map fun p ↦
          1 + Matrix.vecMulVec (algebraMap K (FreeAlgebra K (Fin n)) ∘ p.1) p.2).prod := by
  obtain ⟨l, rfl⟩ := tame_inter_IAut_eq_conjShears hTame hIAut
  exact jacobian_prod_conjShears l

end ShearFactorization

/-! ### 2. Left Fox Derivative Calculus and Non-Commutator Witnesses -/

section FoxCalculusWitnesses

theorem leftFoxDeriv_toFreeAlgebra_of {R X : Type*} [CommRing R] [DecidableEq X] (i j : X) :
    FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X (of R j)) = if i = j then 1 else 0 := by
  rw [toFreeAlgebra_of, FreeAlgebra.leftFoxDeriv_ι]

/-- Left Fox derivative of a degree-2 Lie bracket `⁅of R j, of R k⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_of_of {R X : Type*} [CommRing R] [DecidableEq X]
    (i j k : X) :
    FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X ⁅of R j, of R k⁆) =
      (if i = k then FreeAlgebra.ι R j else 0) -
        (if i = j then FreeAlgebra.ι R k else 0) := by
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of, map_sub,
    FreeAlgebra.leftFoxDeriv_mul_ι, FreeAlgebra.leftFoxDeriv_mul_ι]

/-- Left Fox derivative of the degree-3 Lie bracket `⁅of R a, ⁅of R b, of R c⁆⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_of {R X : Type*} [CommRing R] [DecidableEq X]
    (i a b c : X) :
    FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X ⁅of R a, ⁅of R b, of R c⁆⁆) =
      (if i = c then FreeAlgebra.ι R a * FreeAlgebra.ι R b else 0) -
        (if i = b then FreeAlgebra.ι R a * FreeAlgebra.ι R c else 0) -
        (if i = a then FreeAlgebra.ι R b * FreeAlgebra.ι R c -
          FreeAlgebra.ι R c * FreeAlgebra.ι R b else 0) := by
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, map_sub, FreeAlgebra.leftFoxDeriv_mul,
    FreeAlgebra.leftFoxDeriv_mul_ι, algebraMapInv_toFreeAlgebra,
    map_zero, mul_zero, zero_add, leftFoxDeriv_toFreeAlgebra_lie_of_of,
    toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of]
  split_ifs <;> simp only [mul_sub, mul_zero, mul_neg, sub_zero, zero_sub]

/-- Left Fox derivative of the degree-4 Lie bracket `⁅⁅of R a, ⁅of R b, of R c⁆⁆, of R d⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_lie_of_lie_of {R X : Type*} [CommRing R] [DecidableEq X]
    (i a b c d : X) :
    FreeAlgebra.leftFoxDeriv R i
        (toFreeAlgebra R X ⁅⁅of R a, ⁅of R b, of R c⁆⁆, of R d⁆) =
      (if i = d then
        FreeAlgebra.ι R a * (FreeAlgebra.ι R b * FreeAlgebra.ι R c -
          FreeAlgebra.ι R c * FreeAlgebra.ι R b) -
        (FreeAlgebra.ι R b * FreeAlgebra.ι R c -
          FreeAlgebra.ι R c * FreeAlgebra.ι R b) * FreeAlgebra.ι R a else 0) -
      (if i = c then FreeAlgebra.ι R d * (FreeAlgebra.ι R a * FreeAlgebra.ι R b) else 0) +
      (if i = b then FreeAlgebra.ι R d * (FreeAlgebra.ι R a * FreeAlgebra.ι R c) else 0) +
      (if i = a then FreeAlgebra.ι R d *
        (FreeAlgebra.ι R b * FreeAlgebra.ι R c -
          FreeAlgebra.ι R c * FreeAlgebra.ι R b) else 0) := by
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, map_sub, FreeAlgebra.leftFoxDeriv_mul_ι,
    FreeAlgebra.leftFoxDeriv_mul, algebraMapInv_toFreeAlgebra, map_zero, mul_zero,
    zero_add, leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_of, toFreeAlgebra_lie, toFreeAlgebra_lie,
    toFreeAlgebra_of, toFreeAlgebra_of, toFreeAlgebra_of]
  split_ifs <;> simp only [mul_sub, mul_zero, mul_neg, sub_zero, zero_sub] <;> abel

/-- Left Fox derivative of the degree-4 Lie bracket `⁅of R a, ⁅of R b, ⁅of R c, of R d⁆⁆⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_of {R X : Type*} [CommRing R] [DecidableEq X]
    (i a b c d : X) :
    FreeAlgebra.leftFoxDeriv R i
        (toFreeAlgebra R X ⁅of R a, ⁅of R b, ⁅of R c, of R d⁆⁆⁆) =
      (if i = d then FreeAlgebra.ι R a * (FreeAlgebra.ι R b * FreeAlgebra.ι R c) else 0) -
        (if i = c then FreeAlgebra.ι R a * (FreeAlgebra.ι R b * FreeAlgebra.ι R d) else 0) -
        (if i = b then FreeAlgebra.ι R a *
          (FreeAlgebra.ι R c * FreeAlgebra.ι R d - FreeAlgebra.ι R d * FreeAlgebra.ι R c) else 0) -
        (if i = a then FreeAlgebra.ι R b *
            (FreeAlgebra.ι R c * FreeAlgebra.ι R d - FreeAlgebra.ι R d * FreeAlgebra.ι R c) -
          (FreeAlgebra.ι R c * FreeAlgebra.ι R d - FreeAlgebra.ι R d * FreeAlgebra.ι R c) *
            FreeAlgebra.ι R b else 0) := by
  rw [toFreeAlgebra_lie, toFreeAlgebra_of, map_sub, FreeAlgebra.leftFoxDeriv_mul,
    FreeAlgebra.leftFoxDeriv_mul_ι, algebraMapInv_toFreeAlgebra,
    map_zero, mul_zero, zero_add, leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_of,
    toFreeAlgebra_lie, toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of, toFreeAlgebra_of]
  split_ifs <;> simp only [mul_sub, mul_zero, mul_neg, sub_zero, zero_sub]

/-- Left Fox derivative of the degree-4 metabelian-ideal generator
`⁅⁅of R a, of R b⁆, ⁅of R c, of R d⁆⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_lie_of {R X : Type*} [CommRing R] [DecidableEq X]
    (i a b c d : X) :
    FreeAlgebra.leftFoxDeriv R i
        (toFreeAlgebra R X ⁅⁅of R a, of R b⁆, ⁅of R c, of R d⁆⁆) =
      (if i = d then
        (FreeAlgebra.ι R a * FreeAlgebra.ι R b - FreeAlgebra.ι R b * FreeAlgebra.ι R a) *
          FreeAlgebra.ι R c else 0) -
        (if i = c then
          (FreeAlgebra.ι R a * FreeAlgebra.ι R b - FreeAlgebra.ι R b * FreeAlgebra.ι R a) *
            FreeAlgebra.ι R d else 0) -
        (if i = b then
          (FreeAlgebra.ι R c * FreeAlgebra.ι R d - FreeAlgebra.ι R d * FreeAlgebra.ι R c) *
            FreeAlgebra.ι R a else 0) +
        (if i = a then
          (FreeAlgebra.ι R c * FreeAlgebra.ι R d - FreeAlgebra.ι R d * FreeAlgebra.ι R c) *
            FreeAlgebra.ι R b else 0) := by
  rw [toFreeAlgebra_lie, map_sub, FreeAlgebra.leftFoxDeriv_mul, FreeAlgebra.leftFoxDeriv_mul]
  simp only [algebraMapInv_toFreeAlgebra, map_zero, mul_zero, zero_add]
  rw [leftFoxDeriv_toFreeAlgebra_lie_of_of, leftFoxDeriv_toFreeAlgebra_lie_of_of,
    toFreeAlgebra_lie, toFreeAlgebra_lie, toFreeAlgebra_of, toFreeAlgebra_of, toFreeAlgebra_of,
    toFreeAlgebra_of]
  split_ifs <;> simp only [mul_sub, sub_mul, mul_zero, mul_neg, sub_zero, zero_sub] <;> abel

/-- Non-commutator witness for the degree-3 bracket `c • ⁅of R x₁, ⁅of R x₀, of R x₂⁆⁆`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_of_lie_not_mem {R X : Type*} [CommRing R] [DecidableEq X]
    {x₀ x₁ x₂ : X} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) {c : R} (hc : c ≠ 0) :
    FreeAlgebra.leftFoxDeriv R x₀ (toFreeAlgebra R X (c • ⁅of R x₁, ⁅of R x₀, of R x₂⁆⁆)) ∉
      FreeAlgebra.commutatorSubspace R X := by
  rw [map_smul, map_smul, leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_of, ite_eq_right h02,
    ite_eq_left rfl, ite_eq_right h01, zero_sub, sub_zero, smul_neg, ← neg_smul]
  exact FreeAlgebra.ι_mul_ι_not_mem_commutatorSubspace x₁ x₂ (neg_ne_zero.mpr hc)

/-- Non-commutator witness for the degree-4 metabelian-ideal generator
`c • ⁅⁅of R x₀, of R x₁⁆, ⁅of R x₀, of R x₂⁆⁆` when `2 * c ≠ 0`. -/
theorem leftFoxDeriv_toFreeAlgebra_lie_lie_not_mem {R X : Type*} [CommRing R] [DecidableEq X]
    {x₀ x₁ x₂ : X} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    {c : R} (hc2 : (2 : R) * c ≠ 0) :
    FreeAlgebra.leftFoxDeriv R x₀
        (toFreeAlgebra R X (c • ⁅⁅of R x₀, of R x₁⁆, ⁅of R x₀, of R x₂⁆⁆)) ∉
      FreeAlgebra.commutatorSubspace R X := by
  rw [map_smul, map_smul, leftFoxDeriv_toFreeAlgebra_lie_lie_of]
  simp only [h02, h01, ↓reduceIte, zero_sub, sub_zero]
  let w₁ := FreeAlgebra.ι R x₀ * (FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₁) -
    FreeAlgebra.ι R x₁ * (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₂)
  let w₂ := FreeAlgebra.ι R x₂ * (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₁) -
    FreeAlgebra.ι R x₀ * (FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₂)
  have hw1 : w₁ ∈ FreeAlgebra.commutatorSubspace R X := by
    simpa [w₁, mul_assoc] using FreeAlgebra.lie_mem_commutatorSubspace
      (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₂) (FreeAlgebra.ι R x₁)
  have hw2 : w₂ ∈ FreeAlgebra.commutatorSubspace R X := by
    simpa [w₂, mul_assoc] using FreeAlgebra.lie_mem_commutatorSubspace
      (FreeAlgebra.ι R x₂) (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₁)
  have hdiff : c • (-((FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₁ -
        FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₀) * FreeAlgebra.ι R x₂) +
        (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₂ -
          FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₀) * FreeAlgebra.ι R x₁) +
      c • w₁ + c • w₂ =
      ((2 : R) * c) • (FreeAlgebra.ι R x₀ *
        (FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₁ - FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₂)) := by
    rw [two_mul, add_smul]
    simp only [w₁, w₂, mul_sub, sub_mul, mul_assoc, smul_sub, smul_add, smul_neg]
    abel
  intro hmem
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ hmem
    (Submodule.smul_mem _ c hw1)) (Submodule.smul_mem _ c hw2)
  rw [hdiff] at hsum
  exact FreeAlgebra.mul_commutator_not_mem_commutatorSubspace h02 h01 h12.symm hc2 hsum

/-- Non-commutator witness for the sum of two degree-4 left Fox derivatives arising from
`⁅of R xᵢ, ⁅of R x₀, ⁅of R x₁, of R x₂⁆⁆⁆`. -/
theorem add_leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_not_mem
    {R X : Type*} [CommRing R] [DecidableEq X]
    {x₀ x₁ x₂ : X} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    {c : R} (hc : c ≠ 0) :
    FreeAlgebra.leftFoxDeriv R x₁
        (toFreeAlgebra R X (c • ⁅of R x₁, ⁅of R x₀, ⁅of R x₁, of R x₂⁆⁆⁆)) +
      FreeAlgebra.leftFoxDeriv R x₂
        (toFreeAlgebra R X (c • ⁅of R x₂, ⁅of R x₀, ⁅of R x₁, of R x₂⁆⁆⁆)) ∉
      FreeAlgebra.commutatorSubspace R X := by
  let z := FreeAlgebra.ι R x₀ * (FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₂ -
      FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₁) -
    (FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₂ -
      FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₁) * FreeAlgebra.ι R x₀
  have hz : z ∈ FreeAlgebra.commutatorSubspace R X :=
    FreeAlgebra.lie_mem_commutatorSubspace (FreeAlgebra.ι R x₀)
      (FreeAlgebra.ι R x₁ * FreeAlgebra.ι R x₂ - FreeAlgebra.ι R x₂ * FreeAlgebra.ι R x₁)
  let w₁ : FreeMonoid X := FreeMonoid.ofList [x₂, x₀, x₁]
  let w₂ : FreeMonoid X := FreeMonoid.ofList [x₁, x₀, x₂]
  have hw1 : FreeAlgebra.ι R x₂ * (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₁) =
      FreeAlgebra.freeWord (R := R) w₁ := by
    rw [FreeAlgebra.freeWord_ofList_cons, FreeAlgebra.freeWord_ofList_cons,
      FreeAlgebra.freeWord_ofList_cons, show FreeMonoid.ofList ([] : List X) = 1 from rfl,
      FreeAlgebra.freeWord_one, mul_one]
  have hw2 : FreeAlgebra.ι R x₁ * (FreeAlgebra.ι R x₀ * FreeAlgebra.ι R x₂) =
      FreeAlgebra.freeWord (R := R) w₂ := by
    rw [FreeAlgebra.freeWord_ofList_cons, FreeAlgebra.freeWord_ofList_cons,
      FreeAlgebra.freeWord_ofList_cons, show FreeMonoid.ofList ([] : List X) = 1 from rfl,
      FreeAlgebra.freeWord_one, mul_one]
  have hd1 : FreeAlgebra.leftFoxDeriv R x₁
      (toFreeAlgebra R X (c • ⁅of R x₁, ⁅of R x₀, ⁅of R x₁, of R x₂⁆⁆⁆)) =
      -(c • FreeAlgebra.freeWord (R := R) w₂) - c • z := by
    rw [map_smul, map_smul, leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_of]
    simp only [h12, h01.symm, ↓reduceIte, zero_sub, sub_zero, hw2]
    dsimp only [z]; rw [smul_sub, smul_neg]
  have hd2 : FreeAlgebra.leftFoxDeriv R x₂
      (toFreeAlgebra R X (c • ⁅of R x₂, ⁅of R x₀, ⁅of R x₁, of R x₂⁆⁆⁆)) =
      c • FreeAlgebra.freeWord (R := R) w₁ - c • z := by
    rw [map_smul, map_smul, leftFoxDeriv_toFreeAlgebra_lie_of_lie_of_lie_of]
    simp only [h12.symm, h02.symm, ↓reduceIte, sub_zero, hw1]
    dsimp only [z]; rw [smul_sub]
  have hne : w₁ ≠ w₂ := fun h ↦ by
    have := congrArg FreeMonoid.toList h; simp [w₁, w₂, h12.symm] at this
  have hnot_cyc : ¬ FreeAlgebra.CyclicRel w₂ w₁ := by
    intro hcyc
    have h1 : FreeAlgebra.CyclicRel (FreeMonoid.ofList [x₀, x₂, x₁]) w₂ :=
      ⟨FreeMonoid.of x₀ * FreeMonoid.of x₂, FreeMonoid.of x₁, rfl, rfl⟩
    have h2 : FreeAlgebra.CyclicRel w₁ (FreeMonoid.ofList [x₀, x₁, x₂]) :=
      ⟨FreeMonoid.of x₂, FreeMonoid.of x₀ * FreeMonoid.of x₁, rfl, rfl⟩
    have heq := FreeAlgebra.cyclicRel_equivalence X
    exact FreeAlgebra.not_cyclicRel_triple h01 h02 h12 (heq.trans (heq.trans h1 hcyc) h2)
  intro hmem
  have hadd := Submodule.add_mem _ (Submodule.add_mem _ hmem (Submodule.smul_mem _ c hz))
    (Submodule.smul_mem _ c hz)
  rw [hd1, hd2] at hadd
  have hsimp : (-(c • FreeAlgebra.freeWord (R := R) w₂) - c • z) +
      (c • FreeAlgebra.freeWord (R := R) w₁ - c • z) + c • z + c • z =
      c • FreeAlgebra.freeWord (R := R) w₁ - c • FreeAlgebra.freeWord (R := R) w₂ := by
    abel
  rw [hsimp] at hadd
  exact FreeAlgebra.coeff_freeWord_diff_not_mem hne hnot_cyc hc rfl hadd

end FoxCalculusWitnesses

end FreeLieAlgebra

end
