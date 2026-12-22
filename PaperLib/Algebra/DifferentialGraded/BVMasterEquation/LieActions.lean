module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Bracket
public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Algebra.Lie.Basic

/-!
# BV Actions and the Classical Master Equation for Lie Algebras and Lie Modules

Constructs the BV master actions `bvActionLieUnscaled`, `bvActionLie`, and `bvActionLieModule`
on `BVAlgebra R ι₀ ι₁`, proves exact equivalences between the Classical Master Equation
`IsClassicalMasterEquation` and the Jacobi / Lie-representation equations, and connects them to
Mathlib `LieAlgebra` / `LieModule` bases and `TauCeti.IsGradedLieAlgebra` /
`TauCeti.IsGradedLieModule` on `trivialGrading`.

## Main declarations

- `DifferentialGraded.bvActionLieUnscaled`, `DifferentialGraded.bvActionLie`,
  `DifferentialGraded.bvBracket_bvActionLieUnscaled`,
  `DifferentialGraded.bvBracket_bvActionLie`:
  BV Lie-algebra action and bracket expansion.
- `DifferentialGraded.isClassicalMasterEquation_bvActionLie_iff`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieUnscaled_iff_of_invertible`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieUnscaled_iff`:
  equivalence of `{S_L, S_L} = 0` with the structure-constant Jacobi identity.
- `DifferentialGraded.bvModuleAction`, `DifferentialGraded.bvActionLieModule`,
  `DifferentialGraded.bvBracket_bvActionLieModule`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieModule_iff`:
  BV Lie-module action and equivalence of `{S_M, S_M} = 0` with Jacobi plus `[T_a, T_b] = f T`.
- `DifferentialGraded.lieStructConst`, `DifferentialGraded.lieModuleMatrix`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLie_of_lieAlgebra`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieModule_of_lieModule`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLie_iff_isGradedLieAlgebra`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieModule_iff_isGradedLieModule`:
  bridges to `LieAlgebra`, `LieModule`, `IsGradedLieAlgebra`, and `IsGradedLieModule`.

## References

* Andrey Losev, Dmitrii Sheptunov, Xin Geng, *On induced L-infinity action of diffeomorphisms on
  Cochains*, arXiv:2406.17922 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DifferentialGraded

open TauCeti Superalgebra

section BVLieHelpers

variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}

private lemma bvDerivFieldOdd_sum_single [Fintype ι₁] (z : ι₁) (D : ι₁ → R) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) z (∑ v : ι₁, D v • bvOddField v) =
      D z • (1 : BVAlgebra R ι₀ ι₁) := by
  classical
  simp only [map_sum, map_smul]
  exact (Finset.sum_eq_single z (fun v _ hv ↦ by rw [bvDerivFieldOdd_oddField_of_ne hv, smul_zero])
    (fun hz ↦ absurd (Finset.mem_univ z) hz)).trans (by rw [bvDerivFieldOdd_oddField_self])

private lemma bvDerivFieldOdd_sum_pair [Fintype ι₁] (y : ι₁) (D : ι₁ → ι₁ → R) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) y
        (∑ u : ι₁, ∑ v : ι₁, D u v • (bvOddField u * bvOddField v)) =
      ∑ v : ι₁, (D y v - D v y) • bvOddField v := by
  classical
  have hsd := isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) y
  have h1 : ∀ u v : ι₁, bvDerivFieldOdd (R := R) (ι₀ := ι₀) y (bvOddField u * bvOddField v) =
      (if u = y then (1 : R) else 0) • bvOddField v -
        (if v = y then (1 : R) else 0) • bvOddField u := fun u v ↦ by
    rw [hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)]
    by_cases hu : u = y <;> by_cases hv : v = y <;>
      simp [hu, hv, koszulSign_one_one, sub_eq_add_neg]
  simp only [map_sum, map_smul, h1, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have s1 : (∑ u : ι₁, ∑ v : ι₁, (D u v * if u = y then 1 else 0) •
      bvOddField (R := R) (ι₀ := ι₀) v) = ∑ v : ι₁, D y v • bvOddField v := by simp
  have s2 : (∑ u : ι₁, ∑ v : ι₁, (D u v * if v = y then 1 else 0) •
      bvOddField (R := R) (ι₀ := ι₀) u) = ∑ u : ι₁, D u y • bvOddField u :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [s1, s2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ (sub_smul _ _ _).symm

private lemma bvDerivFieldOdd_sum_triple [Fintype ι₁] (x : ι₁) (C : ι₁ → ι₁ → ι₁ → R) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) x
        (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, C a b r • (bvOddField a * bvOddField b * bvOddField r)) =
      ∑ u : ι₁, ∑ v : ι₁, (C x u v - C u x v + C u v x) • (bvOddField u * bvOddField v) := by
  classical
  have hsd := isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) x
  have h1 : ∀ a b r : ι₁,
      bvDerivFieldOdd (R := R) (ι₀ := ι₀) x (bvOddField a * bvOddField b * bvOddField r) =
        (if a = x then (1 : R) else 0) • (bvOddField b * bvOddField r) -
          (if b = x then (1 : R) else 0) • (bvOddField a * bvOddField r) +
          (if r = x then (1 : R) else 0) • (bvOddField a * bvOddField b) := fun a b r ↦ by
    rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvOddField_mem_one b)),
      hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
    by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hr : r = x <;>
      simp [ha, hb, hr, koszulSign_one_one]
  simp only [map_sum, map_smul, h1, smul_add, smul_sub, smul_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have s1 : (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, (C a b r * if a = x then 1 else 0) •
      (bvOddField (R := R) (ι₀ := ι₀) b * bvOddField r)) =
      ∑ u : ι₁, ∑ v : ι₁, C x u v • (bvOddField u * bvOddField v) := by simp
  have s2 : (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, (C a b r * if b = x then 1 else 0) •
      (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField r)) =
      ∑ u : ι₁, ∑ v : ι₁, C u x v • (bvOddField u * bvOddField v) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  have s3 : (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, (C a b r * if r = x then 1 else 0) •
      (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b)) =
      ∑ u : ι₁, ∑ v : ι₁, C u v x • (bvOddField u * bvOddField v) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [s1, s2, s3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← sub_smul, ← add_smul]

private lemma sum_bvOddTriple_eq_zero_of_jacobi [Fintype ι₁]
    (C : ι₁ → ι₁ → ι₁ → R) (hskew : ∀ a b r, C a b r = -C b a r)
    (hjac : ∀ a b r, C a b r + C b r a + C r a b = 0) :
    ∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        C a b r • (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvOddField r) = 0 := by
  classical
  induction Fintype.truncEquivFin ι₁ using Trunc.ind with
  | _ e =>
    have hre : ∀ f : ι₁ → BVAlgebra R ι₀ ι₁, ∑ a : ι₁, f a = ∑ i : Fin _, f (e.symm i) :=
      fun f ↦ (Fintype.sum_equiv e.symm (fun i ↦ f (e.symm i)) f (fun _ ↦ rfl)).symm
    simp_rw [hre]
    set c : Fin (Fintype.card ι₁) → BVAlgebra R ι₀ ι₁ := fun k ↦ bvOddField (e.symm k)
    set D : Fin (Fintype.card ι₁) → Fin (Fintype.card ι₁) → Fin (Fintype.card ι₁) → R :=
      fun a b r ↦ C (e.symm a) (e.symm b) (e.symm r)
    have hsq : ∀ k, c k * c k = 0 := fun k ↦ by rw [← sq, bvOddField_sq]
    have hanti : ∀ a b, c a * c b = -(c b * c a) := fun a b ↦
      odd_mul_odd_comm (bvOddField_mem_one _) (bvOddField_mem_one _)
    have hrep : ∀ a b r, (a = b ∨ b = r ∨ a = r) → c a * c b * c r = 0 := by
      rintro a b r (rfl | rfl | rfl)
      · rw [hsq, zero_mul]
      · rw [mul_assoc, hsq, mul_zero]
      · rw [mul_assoc, hanti b a, mul_neg, ← mul_assoc, hsq, zero_mul, neg_zero]
    let g (a b r : Fin (Fintype.card ι₁)) : BVAlgebra R ι₀ ι₁ := D a b r • (c a * c b * c r)
    have hsplit : ∀ a b r, g a b r =
        (if a < b ∧ b < r then g a b r else 0) + (if b < a ∧ a < r then g a b r else 0) +
        (if b < r ∧ r < a then g a b r else 0) + (if r < b ∧ b < a then g a b r else 0) +
        (if r < a ∧ a < b then g a b r else 0) + (if a < r ∧ r < b then g a b r else 0) :=
      fun a b r ↦ by
        rcases lt_trichotomy a b with hab | rfl | hab
        · rcases lt_trichotomy b r with hbr | rfl | hbr
          · simp [hab, hbr, hab.trans hbr, hab.not_gt, hbr.not_gt, (hab.trans hbr).not_gt]
          · simp [g, hrep a b b (Or.inr (Or.inl rfl))]
          · rcases lt_trichotomy a r with har | rfl | har
            · simp [hab, hbr, har, hab.not_gt, hbr.not_gt, har.not_gt]
            · simp [g, hrep a b a (Or.inr (Or.inr rfl))]
            · simp [hab, hbr, har, hab.not_gt, hbr.not_gt, har.not_gt]
        · simp [g, hrep a a r (Or.inl rfl)]
        · rcases lt_trichotomy b r with hbr | rfl | hbr
          · rcases lt_trichotomy a r with har | rfl | har
            · simp [hab, hbr, har, hab.not_gt, hbr.not_gt, har.not_gt]
            · simp [g, hrep a b a (Or.inr (Or.inr rfl))]
            · simp [hab, hbr, har, hab.not_gt, hbr.not_gt, har.not_gt]
          · simp [g, hrep a b b (Or.inr (Or.inl rfl))]
          · simp [hab, hbr, (hbr.trans hab).not_gt, hab.not_gt, hbr.not_gt, hbr.trans hab]
    change ∑ a, ∑ b, ∑ r, g a b r = 0
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun r _ ↦ hsplit a b r]
    simp only [Finset.sum_add_distrib]
    have s2 : (∑ a, ∑ b, ∑ r, if b < a ∧ a < r then g a b r else 0) =
        ∑ a, ∑ b, ∑ r, if a < b ∧ b < r then g b a r else 0 := Finset.sum_comm
    have s3 : (∑ a, ∑ b, ∑ r, if b < r ∧ r < a then g a b r else 0) =
        ∑ a, ∑ b, ∑ r, if a < b ∧ b < r then g r a b else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have s4 : (∑ a, ∑ b, ∑ r, if r < b ∧ b < a then g a b r else 0) =
        ∑ a, ∑ b, ∑ r, if a < b ∧ b < r then g r b a else 0 := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      exact Finset.sum_comm
    have s5 : (∑ a, ∑ b, ∑ r, if r < a ∧ a < b then g a b r else 0) =
        ∑ a, ∑ b, ∑ r, if a < b ∧ b < r then g b r a else 0 := by
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have s6 : (∑ a, ∑ b, ∑ r, if a < r ∧ r < b then g a b r else 0) =
        ∑ a, ∑ b, ∑ r, if a < b ∧ b < r then g a r b else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [s2, s3, s4, s5, s6]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs
    · dsimp only [g]
      have hc1 : c y * c x * c z = -(c x * c y * c z) := by rw [hanti y x, neg_mul]
      have hc2 : c y * c z * c x = c x * c y * c z := by
        rw [mul_assoc, hanti z x, mul_neg, ← mul_assoc, hanti y x, neg_mul, neg_neg]
      have hc3 : c z * c y * c x = -(c x * c y * c z) := by rw [hanti z y, neg_mul, hc2]
      have hc5 : c x * c z * c y = -(c x * c y * c z) := by
        rw [mul_assoc, hanti z y, mul_neg, ← mul_assoc]
      have hc4 : c z * c x * c y = c x * c y * c z := by rw [hanti z x, neg_mul, hc5, neg_neg]
      rw [hc1, hc2, hc3, hc4, hc5, smul_neg, smul_neg, smul_neg]
      have hj := hjac (e.symm x) (e.symm y) (e.symm z)
      have hD : D x y z + -D y x z + D y z x + -D z y x + D z x y + -D x z y = 0 := by
        dsimp [D]
        rw [hskew (e.symm y) (e.symm x) (e.symm z), hskew (e.symm z) (e.symm y) (e.symm x),
          hskew (e.symm x) (e.symm z) (e.symm y)]
        linear_combination 2 * hj
      have htot : D x y z • (c x * c y * c z) + -(D y x z • (c x * c y * c z)) +
          D y z x • (c x * c y * c z) + -(D z y x • (c x * c y * c z)) +
          D z x y • (c x * c y * c z) + -(D x z y • (c x * c y * c z)) = 0 := by
        rw [← neg_smul, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul,
          ← add_smul, hD, zero_smul]
      refine Eq.trans ?_ htot
      abel
    · simp

private lemma bvDerivAntifieldOdd_oddPair (e a b : ι₁) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e (bvOddField a * bvOddField b) = 0 := by
  have hsd := isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
  rw [hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]; simp

private lemma bvExtract_oddTriple_antifield [Fintype ι₁]
    (C : ι₁ → ι₁ → ι₁ → ι₁ → R) (hskew : ∀ a b r d, C a b r d = -C b a r d)
    (x y z e : ι₁) :
    semiFreeEval (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) 0
      (bvDerivFieldOdd z (bvDerivFieldOdd y (bvDerivFieldOdd x (bvDerivAntifieldOdd e
        (∑ e' : ι₁, (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
          C a b r e' • (bvOddField a * bvOddField b * bvOddField r)) * bvOddAntifield e'))))) =
      2 * (C x y z e + C y z x e + C z x y e) := by
  classical
  have hsd := isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
  have hder : ∀ e' : ι₁,
      bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
        ((∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
          C a b r e' • (bvOddField a * bvOddField b * bvOddField r)) * bvOddAntifield e') =
      (if e' = e then (1 : R) else 0) •
        ∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
          C a b r e' • (bvOddField a * bvOddField b * bvOddField r) := fun e' ↦ by
    have hkill : bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
        (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
          C a b r e' • (bvOddField a * bvOddField b * bvOddField r)) = 0 := by
      simp only [map_sum, map_smul]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
          (bvOddField_mem_one b)), bvDerivAntifieldOdd_oddPair]
      simp
    have hmem : (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        C a b r e' • (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvOddField r)) ∈
        bvGrading R ι₀ ι₁ 1 :=
      Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
        Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (by
          simpa using SetLike.mul_mem_graded
            (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
              (bvOddField_mem_one b))
            (bvOddField_mem_one r))
    rw [hsd.leibniz hmem, hkill, zero_mul, zero_add, koszulSign_zero_left, one_smul]
    by_cases he : e' = e <;> simp [he]
  rw [map_sum]
  simp_rw [hder]
  have hpick : (∑ e' : ι₁, (if e' = e then (1 : R) else 0) •
      ∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, C a b r e' •
        (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvOddField r)) =
      ∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, C a b r e • (bvOddField a * bvOddField b * bvOddField r) := by
    simp
  rw [hpick, bvDerivFieldOdd_sum_triple x (fun a b r ↦ C a b r e), bvDerivFieldOdd_sum_pair y,
    bvDerivFieldOdd_sum_single z, map_smul, map_one, smul_eq_mul, mul_one,
    hskew y x z e, hskew x z y e, hskew z y x e]
  ring

end BVLieHelpers

/-! ### 1. BV Lie algebra action and Jacobi equivalence -/

section BVLieAction

variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}

/-- Unscaled BV action `S_L = ∑_{a,b,d} f_{ab}^d c^a c^b c_d^*`. -/
noncomputable def bvActionLieUnscaled [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    BVAlgebra R ι₀ ι₁ :=
  ∑ a : ι₁, ∑ b : ι₁, ∑ d : ι₁, f a b d • (bvOddField a * bvOddField b * bvOddAntifield d)

theorem bvActionLieUnscaled_def [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    bvActionLieUnscaled (R := R) (ι₀ := ι₀) f =
      ∑ a : ι₁, ∑ b : ι₁, ∑ d : ι₁, f a b d • (bvOddField a * bvOddField b * bvOddAntifield d) :=
  rfl

@[simp, grind =] theorem bvActionLieUnscaled_zero [Fintype ι₁] :
    bvActionLieUnscaled (R := R) (ι₀ := ι₀) (0 : ι₁ → ι₁ → ι₁ → R) = 0 := by
  simp [bvActionLieUnscaled_def]

theorem bvActionLieUnscaled_mem_zero [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    bvActionLieUnscaled (R := R) (ι₀ := ι₀) f ∈ bvGrading R ι₀ ι₁ 0 := by
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
  simpa using SetLike.mul_mem_graded
    (odd_mul_odd_mem_zero (bvOddField_mem_one a) (bvOddField_mem_one b))
    (bvOddAntifield_mem_zero d)

/-- Normalized BV action `S_L = (1/2) ∑_{a,b,d} f_{ab}^d c^a c^b c_d^*` over
`[Invertible (2 : R)]`. -/
noncomputable def bvActionLie [Invertible (2 : R)] [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    BVAlgebra R ι₀ ι₁ :=
  ⅟(2 : R) • bvActionLieUnscaled f

theorem bvActionLie_def [Invertible (2 : R)] [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    bvActionLie (R := R) (ι₀ := ι₀) f = ⅟(2 : R) • bvActionLieUnscaled f := rfl

@[simp, grind =] theorem bvActionLie_zero [Invertible (2 : R)] [Fintype ι₁] :
    bvActionLie (R := R) (ι₀ := ι₀) (0 : ι₁ → ι₁ → ι₁ → R) = 0 := by
  simp [bvActionLie_def]

theorem bvActionLie_mem_zero [Invertible (2 : R)] [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) :
    bvActionLie (R := R) (ι₀ := ι₀) f ∈ bvGrading R ι₀ ι₁ 0 :=
  Submodule.smul_mem _ _ (bvActionLieUnscaled_mem_zero f)

private lemma bvDerivFieldEven_bvActionLieUnscaled [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R) (i : ι₀) :
    bvDerivFieldEven (R := R) i (bvActionLieUnscaled f) = 0 := by
  have hsd := isSuperderivation_bvDerivFieldEven (R := R) (ι₁ := ι₁) i
  simp only [bvActionLieUnscaled_def, map_sum, map_smul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
      (bvOddField_mem_one b)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
  simp

private lemma bvDerivAntifieldEven_bvActionLieUnscaled [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R)
    (i : ι₀) :
    bvDerivAntifieldEven (R := R) i (bvActionLieUnscaled f) = 0 := by
  have hsd := isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i
  simp only [bvActionLieUnscaled_def, map_sum, map_smul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
      (bvOddField_mem_one b)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
  simp

private lemma bvDerivAntifieldOdd_bvActionLieUnscaled [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R)
    (e : ι₁) :
    bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e (bvActionLieUnscaled f) =
      ∑ a : ι₁, ∑ b : ι₁, f a b e • (bvOddField a * bvOddField b) := by
  classical
  have hsd := isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
  simp only [bvActionLieUnscaled_def, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  refine (Finset.sum_eq_single e (fun d _ hde ↦ ?_)
    (fun he ↦ absurd (Finset.mem_univ e) he)).trans ?_
  · rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvOddField_mem_one b)), bvDerivAntifieldOdd_oddPair]
    simp [hde]
  · rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvOddField_mem_one b)), bvDerivAntifieldOdd_oddPair]
    simp

private lemma bvDerivFieldOdd_bvActionLieUnscaled [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R)
    (hf : ∀ a b d, f a b d = -f b a d) (e : ι₁) :
    bvDerivFieldOdd (R := R) (ι₀ := ι₀) e (bvActionLieUnscaled f) =
      (2 : R) • ∑ b : ι₁, ∑ d : ι₁, f e b d • (bvOddField b * bvOddAntifield d) := by
  have hrew : bvActionLieUnscaled (R := R) (ι₀ := ι₀) f =
      ∑ d : ι₁, (∑ a : ι₁, ∑ b : ι₁, f a b d • (bvOddField a * bvOddField b)) *
        bvOddAntifield d := by
    rw [bvActionLieUnscaled_def]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [← smul_mul_assoc, ← Finset.sum_mul]
  rw [hrew, map_sum]
  have hsd := isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) e
  have hterm : ∀ d : ι₁, bvDerivFieldOdd (R := R) (ι₀ := ι₀) e
      ((∑ a : ι₁, ∑ b : ι₁, f a b d • (bvOddField a * bvOddField b)) * bvOddAntifield d) =
      (2 : R) • ∑ b : ι₁, f e b d • (bvOddField b * bvOddAntifield d) := fun d ↦ by
    have hmem : (∑ a : ι₁, ∑ b : ι₁, f a b d • (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b)) ∈
        bvGrading R ι₀ ι₁ 0 := Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (odd_mul_odd_mem_zero (bvOddField_mem_one a) (bvOddField_mem_one b))
    rw [hsd.leibniz hmem, bvDerivFieldOdd_oddAntifield, mul_zero, smul_zero, add_zero,
      bvDerivFieldOdd_sum_pair e (fun a b ↦ f a b d), Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hf b e d, sub_neg_eq_add, add_smul, add_mul, ← two_smul R, smul_mul_assoc]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Explicit expansion of `{S_{L,\mathrm{unscaled}}, S_{L,\mathrm{unscaled}}}` for
antisymmetric structure constants `f`. -/
theorem bvBracket_bvActionLieUnscaled [Fintype ι₀] [Fintype ι₁] (f : ι₁ → ι₁ → ι₁ → R)
    (hf : ∀ a b d, f a b d = -f b a d) :
    bvBracket (bvActionLieUnscaled (R := R) (ι₀ := ι₀) f) (bvActionLieUnscaled f) =
      (-4 : R) • ∑ e : ι₁, (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        (∑ d : ι₁, f a b d * f d r e) •
          (bvOddField a * bvOddField b * bvOddField r)) * bvOddAntifield e := by
  rw [bvBracket_of_mem_zero_left (bvActionLieUnscaled_mem_zero f)]
  simp only [bvDerivFieldEven_bvActionLieUnscaled, bvDerivAntifieldEven_bvActionLieUnscaled,
    mul_zero, add_zero, Finset.sum_const_zero, zero_sub]
  have hterm : ∀ d : ι₁,
      bvDerivFieldOdd (R := R) (ι₀ := ι₀) d (bvActionLieUnscaled f) *
          bvDerivAntifieldOdd d (bvActionLieUnscaled f) +
        bvDerivAntifieldOdd d (bvActionLieUnscaled f) *
          bvDerivFieldOdd d (bvActionLieUnscaled f) =
      (4 : R) • ∑ e : ι₁, ∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        (f a b d * f d r e) •
          (bvOddField a * bvOddField b * bvOddField r * bvOddAntifield e) := fun d ↦ by
    have hF1 := (isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) d).map_mem
      (bvActionLieUnscaled_mem_zero f)
    have hF0 : bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) d (bvActionLieUnscaled f) ∈
        bvGrading R ι₀ ι₁ 0 := by
      simpa using (isSuperderivation_bvDerivAntifieldOdd d).map_mem (bvActionLieUnscaled_mem_zero f)
    have hcomm : bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) d (bvActionLieUnscaled f) *
        bvDerivFieldOdd d (bvActionLieUnscaled f) =
        bvDerivFieldOdd (R := R) (ι₀ := ι₀) d (bvActionLieUnscaled f) *
          bvDerivAntifieldOdd d (bvActionLieUnscaled f) := by
      simpa using IsSuperCommutative.mul_comm_koszul hF0 hF1
    rw [hcomm, ← two_smul R, bvDerivFieldOdd_bvActionLieUnscaled f hf d,
      bvDerivAntifieldOdd_bvActionLieUnscaled f d, smul_mul_assoc, ← smul_assoc,
      show (2 : R) • (2 : R) = (4 : R) by ring]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hab := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
      (bvOddField_mem_one b)
    have hec : (bvOddField (R := R) (ι₀ := ι₀) r * bvOddAntifield e) *
        (bvOddField a * bvOddField b) =
        bvOddField a * bvOddField b * bvOddField r * bvOddAntifield e := by
      rw [mul_assoc (bvOddField r), (commute_of_mem_zero hab _).symm.eq, ← mul_assoc,
        (commute_of_mem_zero hab (bvOddField r)).symm.eq]
    rw [hec, mul_comm (f d r e)]
  simp_rw [hterm, ← Finset.smul_sum, ← neg_smul]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [smul_mul_assoc, ← Finset.sum_smul]

/-- Explicit expansion of `{S_L, S_L}` for antisymmetric structure constants `f` over
`[Invertible (2 : R)]`. -/
theorem bvBracket_bvActionLie [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (hf : ∀ a b d, f a b d = -f b a d) :
    bvBracket (bvActionLie (R := R) (ι₀ := ι₀) f) (bvActionLie f) =
      - ∑ e : ι₁, (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        (∑ d : ι₁, f a b d * f d r e) •
          (bvOddField a * bvOddField b * bvOddField r)) * bvOddAntifield e := by
  simp only [bvActionLie_def, map_smul, LinearMap.smul_apply, smul_smul]
  rw [bvBracket_bvActionLieUnscaled f hf, smul_smul,
    show ⅟(2 : R) * ⅟(2 : R) * (-4 : R) = -(⅟(2 : R) * 2 * (⅟(2 : R) * 2)) by ring,
    invOf_mul_self, mul_one, neg_one_smul]

/-- **CME for a Lie algebra** (`bvActionLie`): when `f_{ab}^d = -f_{ba}^d` and `2` is invertible,
`bvActionLie f` satisfies the Classical Master Equation iff `f` satisfies the Jacobi identity. -/
theorem isClassicalMasterEquation_bvActionLie_iff [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    {f : ι₁ → ι₁ → ι₁ → R} (hf : ∀ a b d, f a b d = -f b a d) :
    IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := ι₀) f) ↔
      ∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
  rw [isClassicalMasterEquation_iff, bvBracket_bvActionLie f hf, neg_eq_zero]
  refine ⟨fun h a b c e ↦ ?_, fun hjac ↦ Finset.sum_eq_zero fun e _ ↦ ?_⟩
  · have h0 := congrArg (fun x ↦ semiFreeEval (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) 0
      (bvDerivFieldOdd c (bvDerivFieldOdd b (bvDerivFieldOdd a (bvDerivAntifieldOdd e x))))) h
    rw [map_zero, map_zero, map_zero, map_zero, map_zero,
      bvExtract_oddTriple_antifield (fun u v w e' ↦ ∑ d : ι₁, f u v d * f d w e')
        (fun u v w e' ↦ by simp_rw [hf u v _, neg_mul, Finset.sum_neg_distrib]) a b c e] at h0
    have h2 := congrArg (⅟(2 : R) * ·) h0
    rw [mul_zero, ← mul_assoc, invOf_mul_self, one_mul] at h2
    simpa only [Finset.sum_add_distrib] using h2
  · rw [sum_bvOddTriple_eq_zero_of_jacobi (fun a b r ↦ ∑ d : ι₁, f a b d * f d r e)
      (fun a b r ↦ by simp_rw [hf a b _, neg_mul, Finset.sum_neg_distrib])
      (fun a b r ↦ by simpa [Finset.sum_add_distrib] using hjac a b r e), zero_mul]

/-- **CME for unscaled Lie action** (`bvActionLieUnscaled`) over `[Invertible (2 : R)]`. -/
theorem isClassicalMasterEquation_bvActionLieUnscaled_iff_of_invertible [Invertible (2 : R)]
    [Fintype ι₀] [Fintype ι₁] {f : ι₁ → ι₁ → ι₁ → R} (hf : ∀ a b d, f a b d = -f b a d) :
    IsClassicalMasterEquation (bvActionLieUnscaled (R := R) (ι₀ := ι₀) f) ↔
      ∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
  have heq : IsClassicalMasterEquation (bvActionLieUnscaled (R := R) (ι₀ := ι₀) f) ↔
      IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := ι₀) f) := by
    simp only [isClassicalMasterEquation_iff, bvActionLie_def, map_smul, LinearMap.smul_apply,
      smul_smul]
    refine ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ ?_⟩
    have h4 := congrArg ((4 : R) • ·) h
    rwa [smul_zero, smul_smul, show (4 : R) * (⅟(2 : R) * ⅟(2 : R)) =
      (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) by ring, mul_invOf_self, mul_one, one_smul] at h4
  exact heq.trans (isClassicalMasterEquation_bvActionLie_iff hf)

/-- **CME for unscaled Lie action** (`bvActionLieUnscaled`) over `[IsDomain R] [CharZero R]`. -/
theorem isClassicalMasterEquation_bvActionLieUnscaled_iff [IsDomain R] [CharZero R]
    [Fintype ι₀] [Fintype ι₁] {f : ι₁ → ι₁ → ι₁ → R} (hf : ∀ a b d, f a b d = -f b a d) :
    IsClassicalMasterEquation (bvActionLieUnscaled (R := R) (ι₀ := ι₀) f) ↔
      ∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
  rw [isClassicalMasterEquation_iff, bvBracket_bvActionLieUnscaled f hf]
  refine ⟨fun h a b c e ↦ ?_, fun hjac ↦ ?_⟩
  · have h0 := congrArg (fun x ↦ semiFreeEval (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) 0
      (bvDerivFieldOdd c (bvDerivFieldOdd b (bvDerivFieldOdd a (bvDerivAntifieldOdd e x))))) h
    simp only [map_smul, smul_eq_mul] at h0
    rw [bvExtract_oddTriple_antifield (fun u v w e' ↦ ∑ d : ι₁, f u v d * f d w e')
        (fun u v w e' ↦ by simp_rw [hf u v _, neg_mul, Finset.sum_neg_distrib]) a b c e,
      map_zero, map_zero, map_zero, map_zero, map_zero] at h0
    have h8 : (-4 : R) * 2 ≠ 0 := by norm_num
    rw [← mul_assoc] at h0
    have hzero := (mul_eq_zero.mp h0).resolve_left h8
    simpa only [Finset.sum_add_distrib] using hzero
  · have hsum : (∑ e : ι₁, (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
        (∑ d : ι₁, f a b d * f d r e) • (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b *
          bvOddField r)) * bvOddAntifield e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rw [sum_bvOddTriple_eq_zero_of_jacobi (fun a b r ↦ ∑ d : ι₁, f a b d * f d r e)
          (fun a b r ↦ by simp_rw [hf a b _, neg_mul, Finset.sum_neg_distrib])
          (fun a b r ↦ by simpa [Finset.sum_add_distrib] using hjac a b r e), zero_mul]
    rw [hsum, smul_zero]

end BVLieAction

/-! ### 2. BV Lie module action and representation equivalence -/

section BVLieModuleAction

variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}

/-- Module coupling term `∑_{a,i,j} T_{aj}^i c^a φ_i^* φ^j` in `BVAlgebra R ι₀ ι₁`. -/
noncomputable def bvModuleAction [Fintype ι₀] [Fintype ι₁] (T : ι₁ → ι₀ → ι₀ → R) :
    BVAlgebra R ι₀ ι₁ :=
  ∑ a : ι₁, ∑ i : ι₀, ∑ j : ι₀, T a i j • (bvOddField a * bvEvenAntifield i * bvEvenField j)

theorem bvModuleAction_def [Fintype ι₀] [Fintype ι₁] (T : ι₁ → ι₀ → ι₀ → R) :
    bvModuleAction (R := R) T =
      ∑ a : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        T a i j • (bvOddField a * bvEvenAntifield i * bvEvenField j) := rfl

@[simp, grind =] theorem bvModuleAction_zero [Fintype ι₀] [Fintype ι₁] :
    bvModuleAction (R := R) (0 : ι₁ → ι₀ → ι₀ → R) = 0 := by
  simp [bvModuleAction_def]

theorem bvModuleAction_mem_zero [Fintype ι₀] [Fintype ι₁] (T : ι₁ → ι₀ → ι₀ → R) :
    bvModuleAction (R := R) T ∈ bvGrading R ι₀ ι₁ 0 := by
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  simpa using SetLike.mul_mem_graded
    (odd_mul_odd_mem_zero (bvOddField_mem_one a) (bvEvenAntifield_mem_one i))
    (bvEvenField_mem_zero j)

/-- BV action for a Lie module `(f, T)`:
`S_M = (1/2) ∑ f_{ab}^d c^a c^b c_d^* + ∑ T_{aj}^i c^a φ_i^* φ^j`. -/
noncomputable def bvActionLieModule [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (T : ι₁ → ι₀ → ι₀ → R) : BVAlgebra R ι₀ ι₁ :=
  bvActionLie f + bvModuleAction T

theorem bvActionLieModule_def [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (T : ι₁ → ι₀ → ι₀ → R) :
    bvActionLieModule (R := R) f T = bvActionLie f + bvModuleAction T := rfl

@[simp, grind =] theorem bvActionLieModule_zero [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁] :
    bvActionLieModule (R := R) (0 : ι₁ → ι₁ → ι₁ → R) (0 : ι₁ → ι₀ → ι₀ → R) = 0 := by
  simp [bvActionLieModule_def]

theorem bvActionLieModule_mem_zero [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (T : ι₁ → ι₀ → ι₀ → R) :
    bvActionLieModule (R := R) f T ∈ bvGrading R ι₀ ι₁ 0 :=
  add_mem (bvActionLie_mem_zero f) (bvModuleAction_mem_zero T)

private lemma bvDerivFieldEven_bvModuleAction [Fintype ι₀] [Fintype ι₁]
    (T : ι₁ → ι₀ → ι₀ → R) (k : ι₀) :
    bvDerivFieldEven (R := R) k (bvModuleAction T) =
      ∑ a : ι₁, ∑ i : ι₀, T a i k • (bvOddField a * bvEvenAntifield i) := by
  classical
  have hsd := isSuperderivation_bvDerivFieldEven (R := R) (ι₁ := ι₁) k
  simp only [bvModuleAction_def, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvEvenAntifield_mem_one i)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
    simp [hjk]
  · rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvEvenAntifield_mem_one i)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
    simp

private lemma bvDerivAntifieldEven_bvModuleAction [Fintype ι₀] [Fintype ι₁]
    (T : ι₁ → ι₀ → ι₀ → R) (k : ι₀) :
    bvDerivAntifieldEven (R := R) k (bvModuleAction T) =
      - ∑ b : ι₁, ∑ j : ι₀, T b k j • (bvOddField b * bvEvenField j) := by
  classical
  have hsd := isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) k
  simp only [bvModuleAction_def, map_sum, map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) b)
        (bvEvenAntifield_mem_one _)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) b)]
    simp [hik]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) b)
        (bvEvenAntifield_mem_one _)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) b)]
    simp [koszulSign_one_one]

private lemma bvDerivFieldOdd_bvModuleAction [Fintype ι₀] [Fintype ι₁]
    (T : ι₁ → ι₀ → ι₀ → R) (e : ι₁) :
    bvDerivFieldOdd (R := R) e (bvModuleAction T) =
      ∑ i : ι₀, ∑ j : ι₀, T e i j • (bvEvenAntifield i * bvEvenField j) := by
  classical
  have hsd := isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) e
  simp only [bvModuleAction_def, map_sum, map_smul]
  refine (Finset.sum_eq_single e (fun a _ hae ↦ ?_)
    (fun he ↦ absurd (Finset.mem_univ e) he)).trans ?_
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
        (bvEvenAntifield_mem_one i)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
    simp [hae]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) e)
        (bvEvenAntifield_mem_one i)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) e)]
    simp

private lemma bvDerivAntifieldOdd_bvModuleAction [Fintype ι₀] [Fintype ι₁]
    (T : ι₁ → ι₀ → ι₀ → R) (e : ι₁) :
    bvDerivAntifieldOdd (R := R) e (bvModuleAction T) = 0 := by
  have hsd := isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) e
  simp only [bvModuleAction_def, map_sum, map_smul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hsd.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
      (bvEvenAntifield_mem_one i)), hsd.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
  simp

private lemma bvBracket_bvModuleAction_self [Fintype ι₀] [Fintype ι₁]
    (T : ι₁ → ι₀ → ι₀ → R) :
    bvBracket (bvModuleAction (R := R) T) (bvModuleAction T) =
      ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j)) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
  rw [bvBracket_of_mem_zero_left (bvModuleAction_mem_zero T)]
  simp only [bvDerivFieldOdd_bvModuleAction, bvDerivAntifieldOdd_bvModuleAction, mul_zero,
    zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  have hterm : ∀ k : ι₀,
      bvDerivFieldEven (R := R) k (bvModuleAction T) * bvDerivAntifieldEven k (bvModuleAction T) +
        bvDerivAntifieldEven k (bvModuleAction T) * bvDerivFieldEven k (bvModuleAction T) =
      (2 : R) • ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (T a i k * T b k j) • (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) :=
      fun k ↦ by
    have hF0 : bvDerivFieldEven (R := R) k (bvModuleAction T) ∈ bvGrading R ι₀ ι₁ 0 := by
      simpa using (isSuperderivation_bvDerivFieldEven k).map_mem (bvModuleAction_mem_zero T)
    have hF1 := (isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) k).map_mem
      (bvModuleAction_mem_zero T)
    have hcomm : bvDerivAntifieldEven (R := R) k (bvModuleAction T) *
        bvDerivFieldEven k (bvModuleAction T) =
        bvDerivFieldEven (R := R) k (bvModuleAction T) *
          bvDerivAntifieldEven k (bvModuleAction T) := by
      simpa using IsSuperCommutative.mul_comm_koszul hF1 hF0
    rw [hcomm, ← two_smul R, bvDerivFieldEven_bvModuleAction, bvDerivAntifieldEven_bvModuleAction,
      mul_neg]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (bvOddField (R := R) (ι₀ := ι₀) a * bvEvenAntifield (R := R) (ι₁ := ι₁) i) *
        (bvOddField (R := R) (ι₀ := ι₀) b * bvEvenField (R := R) (ι₁ := ι₁) j) =
        -(bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
      conv_lhs => rw [mul_assoc]; rhs; rw [← mul_assoc]
      rw [odd_mul_odd_comm (bvEvenAntifield_mem_one (R := R) (ι₁ := ι₁) i)
          (bvOddField_mem_one (R := R) (ι₀ := ι₀) b),
        neg_mul, mul_neg, ← mul_assoc, ← mul_assoc]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, smul_neg, neg_neg]
  simp_rw [hterm, ← Finset.smul_sum]
  have hsumk : (∑ k : ι₀, ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
      (T a i k * T b k j) •
        (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i * bvEvenField j)) =
      ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀, (∑ k : ι₀, T a i k * T b k j) •
        (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
  rw [hsumk, two_smul R]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hba : bvOddField (R := R) (ι₀ := ι₀) b * bvOddField a * bvEvenAntifield i * bvEvenField j =
      -(bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
    rw [odd_mul_odd_comm (bvOddField_mem_one (R := R) (ι₀ := ι₀) b) (bvOddField_mem_one a),
      neg_mul, neg_mul]
  rw [hba, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← Finset.sum_sub_distrib]

private lemma bvBracket_bvModuleAction_bvActionLie [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (T : ι₁ → ι₀ → ι₀ → R) :
    bvBracket (bvModuleAction (R := R) T) (bvActionLie f) =
      (-⅟(2 : R)) • ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
  rw [bvBracket_of_mem_zero_left (bvModuleAction_mem_zero T), bvActionLie_def]
  simp only [LinearMap.map_smul, bvDerivFieldEven_bvActionLieUnscaled,
    bvDerivAntifieldEven_bvActionLieUnscaled, bvDerivAntifieldOdd_bvModuleAction, smul_zero,
    mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_sub]
  have hterm : ∀ d : ι₁,
      bvDerivFieldOdd (R := R) (ι₀ := ι₀) d (bvModuleAction T) *
          (⅟(2 : R) • bvDerivAntifieldOdd d (bvActionLieUnscaled f)) =
      ⅟(2 : R) • ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := fun d ↦ by
    rw [bvDerivFieldOdd_bvModuleAction, bvDerivAntifieldOdd_bvActionLieUnscaled, mul_smul_comm]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hab := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
      (bvOddField_mem_one b)
    have hcomm : (bvEvenAntifield (R := R) (ι₁ := ι₁) i * bvEvenField j) *
        (bvOddField a * bvOddField b) =
        bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j := by
      rw [← (commute_of_mem_zero hab _).eq, mul_assoc (bvOddField a * bvOddField b)]
    rw [hcomm, mul_comm (T d i j)]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [← neg_smul]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]

/-- Explicit expansion of `{S_M, S_M}` for `bvActionLieModule f T`. -/
theorem bvBracket_bvActionLieModule [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    (f : ι₁ → ι₁ → ι₁ → R) (T : ι₁ → ι₀ → ι₀ → R) :
    bvBracket (bvActionLieModule (R := R) f T) (bvActionLieModule f T) =
      (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) - ∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j)) +
        bvBracket (bvActionLie f) (bvActionLie f) := by
  simp only [bvActionLieModule_def, map_add, LinearMap.add_apply]
  rw [bvBracket_skew (bvModuleAction_mem_zero T) (bvActionLie_mem_zero f)]
  simp only [zero_add, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
  have htwo : (-⅟(2 : R)) • (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ d : ι₁, f a b d * T d i j) •
          (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i * bvEvenField j)) +
      (-⅟(2 : R)) • (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j)) =
      -(∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j)) := by
    rw [← add_smul, show (-⅟(2 : R)) + (-⅟(2 : R)) = -(2 * ⅟(2 : R)) by ring, mul_invOf_self,
      neg_one_smul]
  have hre : (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j)) •
          (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i * bvEvenField j)) +
      -(∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j)) =
      ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) - ∑ d : ι₁, f a b d * T d i j) •
          (bvOddField a * bvOddField b * bvEvenAntifield i * bvEvenField j) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  calc
    _ = bvBracket (bvModuleAction (R := R) T) (bvModuleAction T) +
        (bvBracket (bvModuleAction T) (bvActionLie f) +
          bvBracket (bvModuleAction T) (bvActionLie f)) +
        bvBracket (bvActionLie f) (bvActionLie f) := by abel
    _ = _ := by
      rw [bvBracket_bvModuleAction_self, bvBracket_bvModuleAction_bvActionLie, htwo, hre]

private lemma bvExtract_oddPair_evenMod [Fintype ι₀] [Fintype ι₁]
    (C : ι₁ → ι₁ → ι₀ → ι₀ → R) (hskew : ∀ a b i j, C a b i j = -C b a i j)
    (a b : ι₁) (i j : ι₀) :
    semiFreeEval (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) 0
      (bvDerivFieldOdd b (bvDerivFieldOdd a (bvDerivAntifieldEven i (bvDerivFieldEven j
        (∑ u : ι₁, ∑ v : ι₁, ∑ i' : ι₀, ∑ j' : ι₀,
          C u v i' j' • (bvOddField u * bvOddField v * bvEvenAntifield i' * bvEvenField j')))))) =
      2 * C a b i j := by
  classical
  have hsdj := isSuperderivation_bvDerivFieldEven (R := R) (ι₁ := ι₁) j
  have hsdi := isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i
  have hd0 : bvDerivFieldEven (R := R) j
      (∑ u : ι₁, ∑ v : ι₁, ∑ i' : ι₀, ∑ j' : ι₀,
        C u v i' j' • (bvOddField u * bvOddField v * bvEvenAntifield i' * bvEvenField j')) =
      ∑ u : ι₁, ∑ v : ι₁, ∑ i' : ι₀,
        C u v i' j • (bvOddField u * bvOddField v * bvEvenAntifield i') := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun i' _ ↦ ?_
    refine (Finset.sum_eq_single j (fun j' _ hj ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
    · rw [hsdj.leibniz (by
          simpa using SetLike.mul_mem_graded
            (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
              (bvOddField_mem_one v))
            (bvEvenAntifield_mem_one i')),
        hsdj.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
          (bvOddField_mem_one v)),
        hsdj.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)]
      simp [hj]
    · rw [hsdj.leibniz (by
          simpa using SetLike.mul_mem_graded
            (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
              (bvOddField_mem_one v))
            (bvEvenAntifield_mem_one i')),
        hsdj.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
          (bvOddField_mem_one v)),
        hsdj.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)]
      simp
  have hd1 : bvDerivAntifieldEven (R := R) i
      (∑ u : ι₁, ∑ v : ι₁, ∑ i' : ι₀,
        C u v i' j • (bvOddField u * bvOddField v * bvEvenAntifield i')) =
      ∑ u : ι₁, ∑ v : ι₁, C u v i j • (bvOddField u * bvOddField v) := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    refine (Finset.sum_eq_single i (fun i' _ hi ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · rw [hsdi.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
          (bvOddField_mem_one v)), hsdi.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)]
      simp [hi]
    · rw [hsdi.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)
          (bvOddField_mem_one v)), hsdi.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) u)]
      simp
  rw [hd0, hd1, bvDerivFieldOdd_sum_pair a (fun u v ↦ C u v i j), bvDerivFieldOdd_sum_single b,
    map_smul, map_one, smul_eq_mul, mul_one, hskew b a i j]
  ring

/-- **CME for a Lie module** (`bvActionLieModule`): when `f_{ab}^d = -f_{ba}^d` and `2` is
invertible, `bvActionLieModule f T` satisfies the Classical Master Equation iff `f` satisfies
Jacobi and `T` satisfies `[T_a, T_b] = ∑_d f_{ab}^d T_d`. -/
theorem isClassicalMasterEquation_bvActionLieModule_iff [Invertible (2 : R)]
    [Fintype ι₀] [Fintype ι₁] {f : ι₁ → ι₁ → ι₁ → R} (hf : ∀ a b d, f a b d = -f b a d)
    (T : ι₁ → ι₀ → ι₀ → R) :
    IsClassicalMasterEquation (bvActionLieModule (R := R) f T) ↔
      (∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0) ∧
      (∀ (a b : ι₁) (i j : ι₀),
        ∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) = ∑ d : ι₁, f a b d * T d i j) := by
  constructor
  · intro hCME
    have hbr := isClassicalMasterEquation_iff.mp hCME
    rw [bvBracket_bvActionLieModule] at hbr
    have hkill : ∀ (j : ι₀),
        bvDerivFieldEven (R := R) j (bvBracket (bvActionLie f) (bvActionLie f)) = 0 := fun j ↦ by
      have hsdj := isSuperderivation_bvDerivFieldEven (R := R) (ι₁ := ι₁) j
      rw [bvBracket_bvActionLie f hf, map_neg, neg_eq_zero]
      simp only [map_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hm1 : (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁, (∑ d : ι₁, f a b d * f d r e) •
          (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvOddField r)) ∈
          bvGrading R ι₀ ι₁ 1 :=
        Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
          Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (by
            simpa using SetLike.mul_mem_graded
              (odd_mul_odd_mem_zero (bvOddField_mem_one a) (bvOddField_mem_one b))
              (bvOddField_mem_one r))
      rw [hsdj.leibniz hm1, bvDerivFieldEven_oddAntifield, mul_zero, smul_zero, add_zero]
      have hz : bvDerivFieldEven (R := R) j (∑ a : ι₁, ∑ b : ι₁, ∑ r : ι₁,
          (∑ d : ι₁, f a b d * f d r e) • (bvOddField a * bvOddField b * bvOddField r)) = 0 := by
        simp only [map_sum, map_smul]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hsdj.leibniz (odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)
            (bvOddField_mem_one b)), hsdj.leibniz (bvOddField_mem_one (R := R) (ι₀ := ι₀) a)]
        simp
      rw [hz, zero_mul]
    have hmod : ∀ (a b : ι₁) (i j : ι₀),
        ∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) = ∑ d : ι₁, f a b d * T d i j := by
      intro a b i j
      have h0 := congrArg (fun x ↦ semiFreeEval (R := R) (ι₀ := ι₀ ⊕ ι₁) (ι₁ := ι₁ ⊕ ι₀) 0
        (bvDerivFieldOdd b (bvDerivFieldOdd a (bvDerivAntifieldEven i (bvDerivFieldEven j x))))) hbr
      rw [map_add, hkill j, add_zero, map_zero, map_zero, map_zero, map_zero, map_zero,
        bvExtract_oddPair_evenMod
          (fun u v i' j' ↦ ∑ k : ι₀, (T u i' k * T v k j' - T v i' k * T u k j') -
            ∑ d : ι₁, f u v d * T d i' j')
          (fun u v i' j' ↦ by
            simp_rw [hf u v _, neg_mul, Finset.sum_neg_distrib]
            have hsw : ∑ k : ι₀, (T v i' k * T u k j' - T u i' k * T v k j') =
                - ∑ k : ι₀, (T u i' k * T v k j' - T v i' k * T u k j') := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hsw]; ring) a b i j] at h0
      have h2 := congrArg (⅟(2 : R) * ·) h0
      rw [mul_zero, ← mul_assoc, invOf_mul_self, one_mul, sub_eq_zero] at h2
      exact h2
    have hL : IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := ι₀) f) := by
      rw [isClassicalMasterEquation_iff]
      have hzero : (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
          (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) - ∑ d : ι₁, f a b d * T d i j) •
            (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i *
              bvEvenField j)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hmod a b i j, sub_self, zero_smul]
      rwa [hzero, zero_add] at hbr
    exact ⟨(isClassicalMasterEquation_bvActionLie_iff hf).mp hL, hmod⟩
  · rintro ⟨hjac, hmod⟩
    rw [isClassicalMasterEquation_iff, bvBracket_bvActionLieModule]
    have h1 : (∑ a : ι₁, ∑ b : ι₁, ∑ i : ι₀, ∑ j : ι₀,
        (∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) - ∑ d : ι₁, f a b d * T d i j) •
          (bvOddField (R := R) (ι₀ := ι₀) a * bvOddField b * bvEvenAntifield i *
            bvEvenField j)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hmod a b i j, sub_self, zero_smul]
    have h2 := isClassicalMasterEquation_iff.mp
      ((isClassicalMasterEquation_bvActionLie_iff (R := R) (ι₀ := ι₀) hf).mpr hjac)
    rw [h1, h2, add_zero]

end BVLieModuleAction

/-! ### 3. Bridges to `LieAlgebra`, `LieModule`, `IsGradedLieAlgebra`, and `IsGradedLieModule` -/

section LieBridges

section StructConst

variable {R L : Type*} [CommRing R] [LieRing L] [Module R L]

/-- Structure constants `f_{ab}^d = bL.repr ⁅bL a, bL b⁆ d` of a Lie algebra `L` relative to a
basis `bL : Module.Basis ι₁ R L`. -/
noncomputable def lieStructConst {ι₁ : Type*} (bL : Module.Basis ι₁ R L) (a b d : ι₁) : R :=
  bL.repr ⁅bL a, bL b⁆ d

theorem lieStructConst_def {ι₁ : Type*} (bL : Module.Basis ι₁ R L) (a b d : ι₁) :
    lieStructConst bL a b d = bL.repr ⁅bL a, bL b⁆ d := rfl

theorem lieStructConst_antisymm {ι₁ : Type*} (bL : Module.Basis ι₁ R L) (a b d : ι₁) :
    lieStructConst bL a b d = -lieStructConst bL b a d := by
  rw [lieStructConst_def, lieStructConst_def, ← lie_skew (bL a) (bL b), map_neg,
    neg_apply]

end StructConst

section LieAlgBridge

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem lieStructConst_jacobi {ι₁ : Type*} [Fintype ι₁] (bL : Module.Basis ι₁ R L)
    (a b c e : ι₁) :
    ∑ d : ι₁, (lieStructConst bL a b d * lieStructConst bL d c e +
      lieStructConst bL b c d * lieStructConst bL d a e +
      lieStructConst bL c a d * lieStructConst bL d b e) = 0 := by
  have hjac : ⁅bL a, ⁅bL b, bL c⁆⁆ + ⁅bL b, ⁅bL c, bL a⁆⁆ + ⁅bL c, ⁅bL a, bL b⁆⁆ = 0 :=
    lie_jacobi (bL a) (bL b) (bL c)
  have hexp : ∀ u v w : ι₁,
      bL.repr ⁅bL u, ⁅bL v, bL w⁆⁆ e =
        - ∑ d : ι₁, lieStructConst bL v w d * lieStructConst bL d u e := fun u v w ↦ by
    have hr : ⁅bL v, bL w⁆ = ∑ d : ι₁, lieStructConst bL v w d • bL d :=
      (bL.sum_repr ⁅bL v, bL w⁆).symm
    change FunLike.evalLinearMap R (ι₁ →₀ R) e (bL.repr ⁅bL u, ⁅bL v, bL w⁆⁆) = _
    rw [hr, lie_sum]
    simp only [lie_smul, map_sum, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← lie_skew (bL u) (bL d), map_neg, neg_apply, mul_neg, lieStructConst_def,
      lieStructConst_def]
  have h0 := congrArg (fun x ↦ bL.repr x e) hjac
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
    hexp] at h0
  simp only [Finset.sum_add_distrib]
  linear_combination -h0

/-- The BV action built from the structure constants of any finite free Lie algebra `L` satisfies
the Classical Master Equation. -/
theorem isClassicalMasterEquation_bvActionLie_of_lieAlgebra [Invertible (2 : R)]
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] (bL : Module.Basis ι₁ R L) :
    IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := ι₀) (lieStructConst bL)) :=
  (isClassicalMasterEquation_bvActionLie_iff (lieStructConst_antisymm bL)).mpr
    (lieStructConst_jacobi bL)

end LieAlgBridge

section LieModMatrix

variable {R L M : Type*} [CommRing R] [LieRing L] [Module R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M]

/-- Matrix representation `(T_a)_j^i = bM.repr ⁅bL a, bM j⁆ i` of a Lie module `M` over `L`. -/
noncomputable def lieModuleMatrix {ι₀ ι₁ : Type*} (bL : Module.Basis ι₁ R L)
    (bM : Module.Basis ι₀ R M) (a : ι₁) (i j : ι₀) : R :=
  bM.repr ⁅bL a, bM j⁆ i

theorem lieModuleMatrix_def {ι₀ ι₁ : Type*} (bL : Module.Basis ι₁ R L)
    (bM : Module.Basis ι₀ R M) (a : ι₁) (i j : ι₀) :
    lieModuleMatrix bL bM a i j = bM.repr ⁅bL a, bM j⁆ i := rfl

end LieModMatrix

section LieModBridge

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The BV action built from any finite free Lie module `(L, M)` satisfies the Classical Master
Equation. -/
theorem isClassicalMasterEquation_bvActionLieModule_of_lieModule [Invertible (2 : R)]
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis ι₀ R M) :
    IsClassicalMasterEquation
      (bvActionLieModule (R := R) (lieStructConst bL) (lieModuleMatrix bL bM)) := by
  refine (isClassicalMasterEquation_bvActionLieModule_iff
    (lieStructConst_antisymm bL) (lieModuleMatrix bL bM)).mpr
    ⟨lieStructConst_jacobi bL, fun a b i j ↦ ?_⟩
  have hleib := congrArg (fun m ↦ bM.repr m i) (leibniz_lie (bL a) (bL b) (bM j))
  have hact : ∀ u v : ι₁, bM.repr ⁅bL u, ⁅bL v, bM j⁆⁆ i =
      ∑ k : ι₀, lieModuleMatrix bL bM u i k * lieModuleMatrix bL bM v k j := fun u v ↦ by
    have hv : ⁅bL v, bM j⁆ = ∑ k : ι₀, lieModuleMatrix bL bM v k j • bM k :=
      (bM.sum_repr ⁅bL v, bM j⁆).symm
    change FunLike.evalLinearMap R (ι₀ →₀ R) i (bM.repr ⁅bL u, ⁅bL v, bM j⁆⁆) = _
    rw [hv, lie_sum]
    simp only [lie_smul, map_sum, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul,
      lieModuleMatrix_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hbr : bM.repr ⁅⁅bL a, bL b⁆, bM j⁆ i =
      ∑ d : ι₁, lieStructConst bL a b d * lieModuleMatrix bL bM d i j := by
    have hab : ⁅bL a, bL b⁆ = ∑ d : ι₁, lieStructConst bL a b d • bL d :=
      (bL.sum_repr ⁅bL a, bL b⁆).symm
    change FunLike.evalLinearMap R (ι₀ →₀ R) i (bM.repr ⁅⁅bL a, bL b⁆, bM j⁆) = _
    rw [hab, sum_lie]
    simp only [smul_lie, map_sum, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul,
      lieModuleMatrix_def]
  rw [map_add, FunLike.coe_add, Pi.add_apply, hact a b, hact b a, hbr] at hleib
  simp only [Finset.sum_sub_distrib]
  linear_combination hleib

end LieModBridge

end LieBridges

section GradedLieBridge

private lemma eq_zero_of_mem_trivialGrading_ne {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {p : ℤ} (hp : p ≠ 0) {x : V} (hx : x ∈ trivialGrading R V p) : x = 0 := by
  simpa [hp] using hx

section GradedAlg

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Equivalence between `IsClassicalMasterEquation (bvActionLie f)` and
`IsGradedLieAlgebra (trivialGrading R L) 0 bracket` for a bilinear map `bracket` with
structure constants `f` on a finite basis `bL`. -/
theorem isClassicalMasterEquation_bvActionLie_iff_isGradedLieAlgebra [Invertible (2 : R)]
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] (bL : Module.Basis ι₁ R L)
    (bracket : L →ₗ[R] L →ₗ[R] L)
    (hskew : ∀ a b : ι₁, bracket (bL a) (bL b) = -bracket (bL b) (bL a)) :
    IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := ι₀)
        (fun a b d ↦ bL.repr (bracket (bL a) (bL b)) d)) ↔
      IsGradedLieAlgebra (trivialGrading R L) 0 bracket := by
  let f : ι₁ → ι₁ → ι₁ → R := fun a b d ↦ bL.repr (bracket (bL a) (bL b)) d
  have hf : ∀ a b d, f a b d = -f b a d := fun a b d ↦ by simp [f, hskew a b]
  have hskewAll : ∀ x y : L, bracket y x = -bracket x y := fun x y ↦ by
    rw [← bL.sum_repr x, ← bL.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hskew a b, smul_neg, smul_neg, smul_comm]
  have hexp : ∀ u v w e : ι₁,
      bL.repr (bracket (bracket (bL u) (bL v)) (bL w)) e = ∑ d : ι₁, f u v d * f d w e :=
    fun u v w e ↦ by
      have huv : bracket (bL u) (bL v) = ∑ d : ι₁, f u v d • bL d := (bL.sum_repr _).symm
      change FunLike.evalLinearMap R (ι₁ →₀ R) e
          (bL.repr (bracket (bracket (bL u) (bL v)) (bL w))) = _
      rw [huv]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        FunLike.evalLinearMap_apply, smul_eq_mul, f]
  have hexpR : ∀ u v w e : ι₁,
      bL.repr (bracket (bL u) (bracket (bL v) (bL w))) e = - ∑ d : ι₁, f v w d * f d u e :=
    fun u v w e ↦ by
      rw [hskewAll (bracket (bL v) (bL w)) (bL u), map_neg, neg_apply, hexp v w u e]
  rw [isClassicalMasterEquation_bvActionLie_iff hf, isGradedLieAlgebra_iff]
  refine ⟨fun hjac ↦ ⟨fun p q x y hx hy ↦ ?_, fun p q x y hx hy ↦ ?_,
      fun p q r x y z hx hy hz ↦ ?_⟩,
    fun ⟨_, _, hjac⟩ a b c e ↦ ?_⟩
  · by_cases hp : p = 0 <;> by_cases hq : q = 0
    · subst hp; subst hq; simp
    · rw [eq_zero_of_mem_trivialGrading_ne hq hy, map_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx, map_zero, LinearMap.zero_apply]
      exact zero_mem _
  · by_cases hp : p = 0 <;> by_cases hq : q = 0
    · subst hp; subst hq; simpa using hskewAll x y
    · rw [eq_zero_of_mem_trivialGrading_ne hq hy]; simp
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx]; simp
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx]; simp
  · by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0
    · subst hp; subst hq; subst hr
      simp only [add_zero, zero_mul, Int.negOnePow_zero, one_smul]
      have hbasis : ∀ a b c : ι₁,
          bracket (bL a) (bracket (bL b) (bL c)) =
            bracket (bracket (bL a) (bL b)) (bL c) + bracket (bL b) (bracket (bL a) (bL c)) :=
        fun a b c ↦ bL.repr.injective <| Finsupp.ext fun e ↦ by
          rw [map_add, FunLike.coe_add, Pi.add_apply, hexpR a b c e, hexp a b c e, hexpR b a c e]
          have h0 := hjac a b c e
          simp only [Finset.sum_add_distrib] at h0
          have h2 : ∑ d : ι₁, f a c d * f d b e = - ∑ d : ι₁, f c a d * f d b e := by
            simp_rw [hf a c _, neg_mul, Finset.sum_neg_distrib]
          rw [h2]; linear_combination -h0
      have hx1 : ∀ (u : L) (b c : ι₁),
          bracket u (bracket (bL b) (bL c)) =
            bracket (bracket u (bL b)) (bL c) + bracket (bL b) (bracket u (bL c)) := fun u b c ↦ by
        rw [← bL.sum_repr u]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
        simp_rw [hbasis _ b c, smul_add, Finset.sum_add_distrib]
      have hy1 : ∀ (u v : L) (c : ι₁),
          bracket u (bracket v (bL c)) =
            bracket (bracket u v) (bL c) + bracket v (bracket u (bL c)) := fun u v c ↦ by
        rw [← bL.sum_repr v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
        simp_rw [hx1 u _ c, smul_add, Finset.sum_add_distrib]
      rw [← bL.sum_repr z]
      simp only [map_sum, map_smul]
      simp_rw [hy1 x y _, smul_add, Finset.sum_add_distrib]
    all_goals first
      | (rw [eq_zero_of_mem_trivialGrading_ne hr hz]; simp)
      | (rw [eq_zero_of_mem_trivialGrading_ne hq hy]; simp)
      | (rw [eq_zero_of_mem_trivialGrading_ne hp hx]; simp)
  · have ha0 : bL a ∈ trivialGrading R L 0 := by simp
    have hb0 : bL b ∈ trivialGrading R L 0 := by simp
    have hc0 : bL c ∈ trivialGrading R L 0 := by simp
    have hb := hjac ha0 hb0 hc0
    simp only [add_zero, zero_mul, Int.negOnePow_zero, one_smul] at hb
    have hb' := congrArg (fun x ↦ bL.repr x e) hb
    rw [map_add, FunLike.coe_add, Pi.add_apply, hexpR a b c e, hexp a b c e, hexpR b a c e] at hb'
    have h2 : ∑ d : ι₁, f a c d * f d b e = - ∑ d : ι₁, f c a d * f d b e := by
      simp_rw [hf a c _, neg_mul, Finset.sum_neg_distrib]
    rw [h2] at hb'
    simp only [Finset.sum_add_distrib]
    linear_combination -hb'

end GradedAlg

variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M]

/-- Equivalence between `IsClassicalMasterEquation (bvActionLieModule f T)` and
`IsGradedLieModule (trivialGrading R L) 0 bracket (trivialGrading R M) act` alongside
`IsGradedLieAlgebra (trivialGrading R L) 0 bracket` on finite bases `bL, bM`. -/
theorem isClassicalMasterEquation_bvActionLieModule_iff_isGradedLieModule [Invertible (2 : R)]
    {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] (bL : Module.Basis ι₁ R L)
    (bM : Module.Basis ι₀ R M) (bracket : L →ₗ[R] L →ₗ[R] L) (act : L →ₗ[R] M →ₗ[R] M)
    (hskew : ∀ a b : ι₁, bracket (bL a) (bL b) = -bracket (bL b) (bL a)) :
    IsClassicalMasterEquation (bvActionLieModule (R := R)
        (fun a b d ↦ bL.repr (bracket (bL a) (bL b)) d)
        (fun a i j ↦ bM.repr (act (bL a) (bM j)) i)) ↔
      IsGradedLieAlgebra (trivialGrading R L) 0 bracket ∧
      IsGradedLieModule (trivialGrading R L) 0 bracket (trivialGrading R M) act := by
  let f : ι₁ → ι₁ → ι₁ → R := fun a b d ↦ bL.repr (bracket (bL a) (bL b)) d
  let T : ι₁ → ι₀ → ι₀ → R := fun a i j ↦ bM.repr (act (bL a) (bM j)) i
  have hf : ∀ a b d, f a b d = -f b a d := fun a b d ↦ by simp [f, hskew a b]
  rw [isClassicalMasterEquation_bvActionLieModule_iff hf T,
    ← (isClassicalMasterEquation_bvActionLie_iff (ι₀ := ι₀) hf),
    isClassicalMasterEquation_bvActionLie_iff_isGradedLieAlgebra (ι₀ := ι₀) bL bracket hskew]
  refine and_congr_right fun _ ↦ ?_
  rw [isGradedLieModule_iff]
  have hactExp : ∀ (a b : ι₁) (j i : ι₀),
      bM.repr (act (bL a) (act (bL b) (bM j))) i = ∑ k : ι₀, T a i k * T b k j := fun a b j i ↦ by
    have hb : act (bL b) (bM j) = ∑ k : ι₀, T b k j • bM k := (bM.sum_repr _).symm
    change FunLike.evalLinearMap R (ι₀ →₀ R) i (bM.repr (act (bL a) (act (bL b) (bM j)))) = _
    rw [hb]
    simp only [map_sum, map_smul, FunLike.evalLinearMap_apply, smul_eq_mul, T]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hbrExp : ∀ (a b : ι₁) (j i : ι₀),
      bM.repr (act (bracket (bL a) (bL b)) (bM j)) i = ∑ d : ι₁, f a b d * T d i j :=
    fun a b j i ↦ by
      have hab : bracket (bL a) (bL b) = ∑ d : ι₁, f a b d • bL d := (bL.sum_repr _).symm
      change FunLike.evalLinearMap R (ι₀ →₀ R) i
          (bM.repr (act (bracket (bL a) (bL b)) (bM j))) = _
      rw [hab]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        FunLike.evalLinearMap_apply, smul_eq_mul, f, T]
  refine ⟨fun hmod ↦ ⟨fun p q x m hx hm ↦ ?_, fun p q r x y m hx hy hm ↦ ?_⟩,
      fun ⟨_, hmod⟩ a b i j ↦ ?_⟩
  · by_cases hp : p = 0 <;> by_cases hq : q = 0
    · subst hp; subst hq; simp
    · rw [eq_zero_of_mem_trivialGrading_ne hq hm, map_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx, map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [eq_zero_of_mem_trivialGrading_ne hp hx, map_zero, LinearMap.zero_apply]; exact zero_mem _
  · by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0
    · subst hp; subst hq; subst hr
      simp only [add_zero, zero_mul, Int.negOnePow_zero, one_smul]
      have hbasis : ∀ (a b : ι₁) (j : ι₀),
          act (bracket (bL a) (bL b)) (bM j) =
            act (bL a) (act (bL b) (bM j)) - act (bL b) (act (bL a) (bM j)) := fun a b j ↦
        bM.repr.injective <| Finsupp.ext fun i ↦ by
          rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hactExp a b j i, hactExp b a j i,
            hbrExp a b j i, ← Finset.sum_sub_distrib, hmod a b i j]
      have hx1 : ∀ (u : L) (b : ι₁) (j : ι₀),
          act (bracket u (bL b)) (bM j) = act u (act (bL b) (bM j)) - act (bL b) (act u (bM j)) :=
        fun u b j ↦ by
          rw [← bL.sum_repr u]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
          simp_rw [hbasis _ b j, smul_sub, Finset.sum_sub_distrib]
      have hy1 : ∀ (u v : L) (j : ι₀),
          act (bracket u v) (bM j) = act u (act v (bM j)) - act v (act u (bM j)) :=
        fun u v j ↦ by
          rw [← bL.sum_repr v]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
          simp_rw [hx1 u _ j, smul_sub, Finset.sum_sub_distrib]
      rw [← bM.sum_repr m]
      simp only [map_sum, map_smul]
      simp_rw [hy1 x y _, smul_sub, Finset.sum_sub_distrib]
    all_goals first
      | (rw [eq_zero_of_mem_trivialGrading_ne hr hm]; simp)
      | (rw [eq_zero_of_mem_trivialGrading_ne hq hy]; simp)
      | (rw [eq_zero_of_mem_trivialGrading_ne hp hx]; simp)
  · have ha0 : bL a ∈ trivialGrading R L 0 := by simp
    have hb0 : bL b ∈ trivialGrading R L 0 := by simp
    have hj0 : bM j ∈ trivialGrading R M 0 := by simp
    have hb := congrArg (fun m ↦ bM.repr m i) (hmod ha0 hb0 hj0)
    simp only [add_zero, zero_mul, Int.negOnePow_zero, one_smul, map_sub, FunLike.coe_sub,
      Pi.sub_apply, hactExp a b j i, hactExp b a j i, hbrExp a b j i,
      ← Finset.sum_sub_distrib] at hb
    exact hb.symm

end GradedLieBridge

end DifferentialGraded
