/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Freeness
public import PaperLib.Geometry.HyperplaneArrangement.Supersolvable

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Terao's Addition–Deletion Theorem, Inductive Freeness, and Supersolvable Freeness

Over an arbitrary field `K`, establishes the Ziegler–Terao restriction map on logarithmic
derivations, Terao's Addition–Deletion Theorem in all three directions, the rank-`3` freeness
obstruction, inductive freeness, and Terao's supersolvable freeness theorem.

## Main declarations

- `isFreeCentral_of_erase_of_restrict`, `exponents_of_erase_of_restrict`,
  `isFreeCentral_erase_of_restrict`, `exponents_erase_of_restrict`,
  `exists_exponents_add_of_isFreeCentral_of_erase`, `isFreeCentral_restrict_of_erase`,
  `not_isFreeCentral_of_exponents_eq_three`, `not_isFreeCentral_of_finrank_three_card_restrict`,
  `IsInductivelyFree`, `IsSupersolvableFiltration.isInductivelyFree`,
  `IsSupersolvable.isInductivelyFree`.
-/

public section

universe u v w v₁ v₂

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X homogeneousComponent)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)

private abbrev Poly (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
private abbrev Der (K : Type*) [Field K] (n : ℕ) :=
  Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
private abbrev Arr (K : Type*) [Field K] (n : ℕ) := Finset (ℙ K (Dual K (Fin n → K)))

/-! ### 1. Adapted coordinates and the Ziegler–Terao restriction map -/
section AdaptedCoords
variable (K : Type*) [Field K]

private lemma projZero_ne_zero (n : ℕ) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ K) 0 : Dual K (Fin (n + 1) → K)) ≠ 0 :=
  fun h ↦ by simpa [Pi.single_eq_same] using LinearMap.congr_fun h (Pi.single (0 : Fin (n + 1)) 1)
/-- The coordinate hyperplane `{x 0 = 0}` in `Fin (n + 1) → K`. -/
def projZeroHyperplane (n : ℕ) : ℙ K (Dual K (Fin (n + 1) → K)) :=
  Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin (n + 1))) (projZero_ne_zero K n)
@[simp, grind =] theorem hyperplane_projZeroHyperplane (n : ℕ) :
    hyperplane (projZeroHyperplane K n) =
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) ↦ K) 0) :=
  hyperplane_mk (projZero_ne_zero K n)
/-- Linear equivalence identifying `{x 0 = 0} ≤ (Fin (n + 1) → K)` with `Fin n → K`. -/
def tailHyperplaneEquiv (n : ℕ) : ↥(hyperplane (projZeroHyperplane K n)) ≃ₗ[K] (Fin n → K) where
  toFun v := Fin.tail v.val
  invFun w := ⟨Fin.cons 0 w, by rw [hyperplane_projZeroHyperplane]; simp⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv _ := rfl
  left_inv v := Subtype.ext <| funext fun i ↦ Fin.cases
    (by simpa using (by simpa [hyperplane_projZeroHyperplane] using v.property : v.val 0 = 0).symm)
    (fun _ ↦ by simp [Fin.tail]) i
@[simp, grind =] theorem tailHyperplaneEquiv_apply (n : ℕ)
    (v : ↥(hyperplane (projZeroHyperplane K n))) :
    tailHyperplaneEquiv K n v = Fin.tail v.val := by rfl
@[simp, grind =] theorem tailHyperplaneEquiv_symm_apply (n : ℕ) (w : Fin n → K) :
    ((tailHyperplaneEquiv K n).symm w : Fin (n + 1) → K) = Fin.cons 0 w := by rfl
/-- Coordinate realization in `Fin n → K` of restricting `B` to `projZeroHyperplane K n`. -/
noncomputable def restrictCoordZero {n : ℕ} (B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))) :
    Finset (ℙ K (Dual K (Fin n → K))) :=
  mapCentral (tailHyperplaneEquiv K n) (restrictCentral B (projZeroHyperplane K n))
lemma restrictCoordZero_def {n : ℕ} (B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))) :
    restrictCoordZero K B =
      mapCentral (tailHyperplaneEquiv K n) (restrictCentral B (projZeroHyperplane K n)) := by rfl
/-- Linear inclusion `Fin.cons 0 : (Fin n → K) →ₗ[K] (Fin (n + 1) → K)` onto `{x 0 = 0}`. -/
def consZeroLin (n : ℕ) : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun w := Fin.cons 0 w
  map_add' _ _ := funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
  map_smul' _ _ := funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
@[simp, grind =] theorem consZeroLin_apply (n : ℕ) (w : Fin n → K) :
    consZeroLin K n w = Fin.cons 0 w := by rfl

variable {K}
private lemma exists_C_of_isUnit {σ : Type*} {u : MvPolynomial σ K} (hu : IsUnit u) :
    ∃ c : Kˣ, u = C (c : K) := by
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu.ne_zero).mp hu)
  exact ⟨Units.mk0 (u.coeff 0) fun h0 ↦ hu.ne_zero (by rw [h, h0, map_zero]), h⟩
private lemma exists_C_of_isHomogeneous_zero {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous 0) : ∃ c : K, p = C c :=
  ⟨p.coeff 0, by by_cases h : p = 0; · simp [h]
                 · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree h)⟩
private lemma isHomogeneous_of_mul_eq {σ : Type*} {d m : ℕ} {p f q : MvPolynomial σ K}
    (hp : p.IsHomogeneous (d + m)) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (heq : p = f * q) :
    q.IsHomogeneous m := by
  have hc : p = f * homogeneousComponent m q := by
    rw [← (by simpa using MvPolynomial.homogeneousComponent_of_mem (m := d + m) hp :
      homogeneousComponent (d + m) p = p), heq]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
    rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun r _ ↦
      MvPolynomial.homogeneousComponent_of_mem (m := d + m)
        (hf.mul (MvPolynomial.homogeneousComponent_isHomogeneous r q))]
    by_cases hlt : m < q.totalDegree + 1
    · rw [Finset.sum_eq_single m (fun _ _ hr ↦ by simp [Ne.symm hr])
        (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm)]; simp
    · rw [MvPolynomial.homogeneousComponent_eq_zero m q (by omega), mul_zero]
      exact Finset.sum_eq_zero fun r hr ↦ by rw [Finset.mem_range] at hr; simp [show m ≠ r by omega]
  rw [mul_left_cancel₀ hf0 (heq.symm.trans hc)]
  exact MvPolynomial.homogeneousComponent_isHomogeneous m q
private lemma associated_cancel_left {R : Type*} [CommRing R] [IsDomain R] {a b c : R}
    (ha : a ≠ 0) (h : Associated (a * b) (a * c)) : Associated b c := by
  obtain ⟨u, hu⟩ := h; exact ⟨u, mul_left_cancel₀ ha (by rw [← mul_assoc, hu])⟩
private lemma finrank_eq_hyperplane_add_one {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (H : ℙ K (Dual K V)) : finrank K V = finrank K (hyperplane H) + 1 := by
  have h := Submodule.finrank_quotient_add_finrank (hyperplane H)
  rw [finrank_quotient_hyperplane H] at h; omega
private lemma exists_adaptedCoordEquiv {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (H : ℙ K (Dual K V)) :
    ∃ e : V ≃ₗ[K] (Fin (finrank K (hyperplane H) + 1) → K),
      mapDual e H = projZeroHyperplane K (finrank K (hyperplane H)) := by
  let e₀ := (Module.finBasisOfFinrankEq K V (finrank_eq_hyperplane_add_one H)).equivFun
  set H₁ := mapDual e₀ H; obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H₁.rep_ne_zero
  let e₁ := shearToCoordEquiv H₁.rep i₀ hi₀
  let e₂ := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ (0 : Fin (finrank K (hyperplane H) + 1)))
  refine ⟨(e₀.trans e₁).trans e₂, hyperplane_injective <| by
    rw [hyperplane_projZeroHyperplane]; ext w
    rw [show mapDual ((e₀.trans e₁).trans e₂) H = mapDual e₂ (mapDual e₁ H₁) by
        simp [H₁, mapDual_trans], hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map_equiv,
      Submodule.mem_map_equiv, mem_hyperplane_iff_rep, LinearMap.mem_ker,
      show H₁.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from by
        simpa using LinearMap.congr_fun (shearToCoordEquiv_dual H₁.rep i₀ hi₀) (e₂.symm w)]
    simp [e₂]⟩
/-- The `K`-algebra homomorphism substituting `X 0 ↦ 0` and `X i.succ ↦ X i`. -/
noncomputable def evalZeroAlgHom {n : ℕ} :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K := MvPolynomial.aeval (Fin.cons 0 X)
lemma evalZeroAlgHom_def {n : ℕ} :
    (evalZeroAlgHom (K := K) (n := n)) = MvPolynomial.aeval (Fin.cons 0 X) := by rfl
@[simp, grind =] theorem evalZeroAlgHom_X_zero {n : ℕ} :
    evalZeroAlgHom (K := K) (n := n) (X 0) = 0 := by simp [evalZeroAlgHom_def]
@[simp, grind =] theorem evalZeroAlgHom_X_succ {n : ℕ} (i : Fin n) :
    evalZeroAlgHom (K := K) (n := n) (X i.succ) = X i := by simp [evalZeroAlgHom_def]
theorem evalZeroAlgHom_C {n : ℕ} (c : K) :
    evalZeroAlgHom (K := K) (n := n) (C c) = C c := by simp [evalZeroAlgHom_def]
@[simp, grind =] theorem evalZeroAlgHom_rename_succ {n : ℕ} (f : MvPolynomial (Fin n) K) :
    evalZeroAlgHom (K := K) (MvPolynomial.rename Fin.succ f) = f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [map_add, hp, hq] | mul_X _ _ hp => simp [map_mul, hp]
/-- `evalZeroAlgHom p = 0` if and only if `X 0 ∣ p`. -/
theorem evalZeroAlgHom_eq_zero_iff_X_zero_dvd {n : ℕ} {p : MvPolynomial (Fin (n + 1)) K} :
    evalZeroAlgHom p = 0 ↔ X 0 ∣ p := by
  have heq : evalZeroAlgHom p = (MvPolynomial.finSuccEquiv K n p).coeff 0 := by
    induction p using MvPolynomial.induction_on with
    | C _ => simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X _ i hp =>
      rw [map_mul, map_mul]; exact Fin.cases (by simp [MvPolynomial.finSuccEquiv_X_zero])
        (fun _ ↦ by simp [MvPolynomial.finSuccEquiv_X_succ, hp]) i
  rw [heq, ← Polynomial.X_dvd_iff, ← MvPolynomial.finSuccEquiv_X_zero,
    map_dvd_iff (MvPolynomial.finSuccEquiv K n)]
/-- `evalZeroAlgHom` preserves homogeneity of every degree `d`. -/
theorem evalZeroAlgHom_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous d) : (evalZeroAlgHom p).IsHomogeneous d := by
  simpa only [evalZeroAlgHom_def, one_mul] using hp.aeval (Fin.cons 0 X) fun i ↦
    Fin.cases (MvPolynomial.isHomogeneous_zero (Fin n) K 1) (MvPolynomial.isHomogeneous_X K) i
/-- `evalZeroAlgHom` sends `linearPoly α` to `linearPoly (α ∘ Fin.cons 0)`. -/
theorem evalZeroAlgHom_linearPoly {n : ℕ} (α : Dual K (Fin (n + 1) → K)) :
    evalZeroAlgHom (linearPoly α) = linearPoly (α.comp (consZeroLin K n)) := by
  rw [linearPoly_def, linearPoly_def, map_sum, Fin.sum_univ_succ]
  simp only [map_mul, evalZeroAlgHom_X_zero, mul_zero, zero_add, evalZeroAlgHom_X_succ,
    evalZeroAlgHom_C]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * X j) <| congrArg C <| congrArg α
    (funext fun i ↦ Fin.cases (by simp) (fun k ↦ by by_cases h : k = j <;> simp [h]) i).symm
private lemma eq_of_le_hyperplane {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {H₁ H₂ : ℙ K (Dual K V)} (hle : hyperplane H₁ ≤ hyperplane H₂) : H₁ = H₂ :=
  hyperplane_injective <| le_antisymm hle fun v hv ↦
    (Submodule.Quotient.mk_eq_zero _).mp <|
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_quotient_hyperplane H₁).trans (finrank_quotient_hyperplane H₂).symm)).mpr
        (Submodule.factor_surjective hle) (by simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv)
private lemma associated_evalZero_linearPoly_restrict {n : ℕ}
    {H : ℙ K (Dual K (Fin (n + 1) → K))} (hne : H ≠ projZeroHyperplane K n) :
    Associated (evalZeroAlgHom (linearPoly H.rep))
      (linearPoly (mapDual (tailHyperplaneEquiv K n) (restrictPoint hne)).rep) := by
  have hcomp : H.rep.comp (consZeroLin K n) ≠ 0 := fun h0 ↦ hne (eq_of_le_hyperplane fun v hv ↦ by
    have hv0 : v 0 = 0 := by simpa [hyperplane_projZeroHyperplane] using hv
    rw [mem_hyperplane_iff_rep, show v = consZeroLin K n (Fin.tail v) from
      funext fun i ↦ Fin.cases (by simp [hv0]) (fun _ ↦ by simp [Fin.tail]) i]
    exact LinearMap.congr_fun h0 (Fin.tail v)).symm
  rw [evalZeroAlgHom_linearPoly, associated_linearPoly_iff hcomp
    (mapDual (tailHyperplaneEquiv K n) (restrictPoint hne)).rep_ne_zero, Projectivization.mk_rep]
  exact hyperplane_injective <| by
    ext w; simp [hyperplane_mk, hyperplane_mapDual, Submodule.mem_map_equiv,
      hyperplane_restrictPoint, mem_hyperplane_iff_rep]
/-- The Ziegler–Terao restriction map on derivations, setting `X 0 = 0` on tail coordinates. -/
noncomputable def restrictDeriv {n : ℕ}
    (θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  coordDeriv fun i : Fin n ↦ evalZeroAlgHom (θ (X i.succ))
lemma restrictDeriv_def {n : ℕ}
    (θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) :
    restrictDeriv θ = coordDeriv fun i : Fin n ↦ evalZeroAlgHom (θ (X i.succ)) := by rfl
@[simp, grind =] theorem restrictDeriv_X {n : ℕ}
    (θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) (i : Fin n) :
    restrictDeriv θ (X i) = evalZeroAlgHom (θ (X i.succ)) := coordDeriv_X _ i
@[simp, grind =] theorem restrictDeriv_zero {n : ℕ} :
    restrictDeriv (0 : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) =
      0 := deriv_ext_X fun _ ↦ by simp
@[simp, grind =] theorem restrictDeriv_add {n : ℕ}
    (θ₁ θ₂ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) :
    restrictDeriv (θ₁ + θ₂) = restrictDeriv θ₁ + restrictDeriv θ₂ :=
  deriv_ext_X fun _ ↦ by simp [map_add]
@[simp, grind =] theorem restrictDeriv_sub {n : ℕ}
    (θ₁ θ₂ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) :
    restrictDeriv (θ₁ - θ₂) = restrictDeriv θ₁ - restrictDeriv θ₂ :=
  deriv_ext_X fun _ ↦ by simp [map_sub]
@[simp, grind =] theorem restrictDeriv_smul {n : ℕ} (p : MvPolynomial (Fin (n + 1)) K)
    (θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)) :
    restrictDeriv (p • θ) = evalZeroAlgHom p • restrictDeriv θ :=
  deriv_ext_X fun _ ↦ by simp [map_mul]
private lemma restrictDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Der K (n + 1)) :
    restrictDeriv (∑ j ∈ s, f j) = ∑ j ∈ s, restrictDeriv (f j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictDeriv_add, ih]
/-- `restrictDeriv` preserves homogeneity of every degree `d`. -/
theorem isHomogeneousDeriv_restrictDeriv {n d : ℕ}
    {θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hθ : IsHomogeneousDeriv θ d) : IsHomogeneousDeriv (restrictDeriv θ) d :=
  isHomogeneousDeriv_iff.mpr fun i ↦ by
    rw [restrictDeriv_X]; exact evalZeroAlgHom_isHomogeneous (isHomogeneousDeriv_iff.mp hθ i.succ)
/-- Whenever `X 0 ∣ θ (X 0)`, `restrictDeriv θ` intertwines `evalZeroAlgHom`. -/
theorem restrictDeriv_evalZeroAlgHom {n : ℕ}
    {θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (h0 : X 0 ∣ θ (X 0)) (p : MvPolynomial (Fin (n + 1)) K) :
    restrictDeriv θ (evalZeroAlgHom p) = evalZeroAlgHom (θ p) := by
  have hθ0 := evalZeroAlgHom_eq_zero_iff_X_zero_dvd.mpr h0
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    exact Fin.cases (by simp [hθ0]) (fun _ ↦ by simp) i
private lemma X_zero_dvd_of_mem_logDerSubmodule {n : ℕ} {B : Arr K (n + 1)}
    (hH0 : projZeroHyperplane K n ∈ B) {θ : Der K (n + 1)} (hθ : θ ∈ logDerSubmodule B) :
    X 0 ∣ θ (X 0) := by
  simpa [linearPoly_proj] using
    (dvd_deriv_linearPoly_iff_of_mk_eq (projZero_ne_zero K n) rfl θ).mpr
      ((mem_logDerSubmodule_iff.mp hθ) _ hH0)
/-- If `projZeroHyperplane K n ∈ B`, then `restrictDeriv` maps `logDerSubmodule B` into
`logDerSubmodule (restrictCoordZero K B)`. -/
theorem restrictDeriv_mem_logDerSubmodule {n : ℕ}
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hH0 : projZeroHyperplane K n ∈ B)
    {θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hθ : θ ∈ logDerSubmodule B) : restrictDeriv θ ∈ logDerSubmodule (restrictCoordZero K B) := by
  have h0 := X_zero_dvd_of_mem_logDerSubmodule hH0 hθ
  refine mem_logDerSubmodule_iff.mpr fun K' hK' ↦ ?_
  obtain ⟨L, hL, rfl⟩ := (mem_mapCentral_iff_exists _).mp hK'
  obtain ⟨H', hH'B, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
  have hdvd := map_dvd evalZeroAlgHom ((mem_logDerSubmodule_iff.mp hθ) H' hH'B)
  rw [← restrictDeriv_evalZeroAlgHom h0] at hdvd
  obtain ⟨u, hu⟩ := associated_evalZero_linearPoly_restrict hne
  obtain ⟨c, hc⟩ := exists_C_of_isUnit u.isUnit
  rw [← hu, hc, mul_comm, Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero,
    smul_eq_mul]; exact mul_dvd_mul_left (C (c : K)) hdvd
/-- **Kernel of the Ziegler–Terao restriction map**: for `projZeroHyperplane K n ∈ B` and
`θ ∈ logDerSubmodule B`, `restrictDeriv θ = 0` iff `θ = X 0 • η` for some
`η ∈ logDerSubmodule (B.erase (projZeroHyperplane K n))`. -/
theorem restrictDeriv_eq_zero_iff_exists_X_zero_smul {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))]
    {B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))} (hH0 : projZeroHyperplane K n ∈ B)
    {θ : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hθ : θ ∈ logDerSubmodule B) :
    restrictDeriv θ = 0 ↔ ∃ η ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)),
      θ = (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) • η := by
  refine ⟨fun hzero ↦ ?_, by rintro ⟨η, -, h⟩; rw [h]; simp⟩
  choose f hf using fun k : Fin (n + 1) ↦ Fin.cases (motive := fun k ↦ X 0 ∣ θ (X k))
    (X_zero_dvd_of_mem_logDerSubmodule hH0 hθ) (fun j ↦ evalZeroAlgHom_eq_zero_iff_X_zero_dvd.mp <|
      by simpa [restrictDeriv_X] using congrArg (fun D ↦ D (X j)) hzero) k
  have hθ_eq : θ = (X (0 : Fin (n + 1)) : Poly K (n + 1)) • coordDeriv f :=
    deriv_ext_X fun k ↦ by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordDeriv_X, hf k]
  refine ⟨coordDeriv f, mem_logDerSubmodule_iff.mpr fun H' hH' ↦ ?_, hθ_eq⟩
  obtain ⟨hne, hH'B⟩ := Finset.mem_erase.mp hH'
  have hdvd := (mem_logDerSubmodule_iff.mp hθ) H' hH'B
  rw [hθ_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hdvd
  refine ((prime_linearPoly H'.rep_ne_zero).dvd_or_dvd hdvd).resolve_left fun hX0 ↦ hne ?_
  rwa [← linearPoly_proj (K := K) (0 : Fin (n + 1)),
    dvd_linearPoly_iff_eq H'.rep_ne_zero (projZero_ne_zero K n), H'.mk_rep] at hX0
private lemma mem_logDerSubmodule_of_erase_of_evalZero_eq_zero {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)} {θ : Der K (n + 1)}
    (hθ : θ ∈ logDerSubmodule (B.erase (projZeroHyperplane K n)))
    (h0 : evalZeroAlgHom (θ (X 0)) = 0) : θ ∈ logDerSubmodule B :=
  mem_logDerSubmodule_iff.mpr fun H hH ↦ if hH0 : H = projZeroHyperplane K n then by
    subst hH0; rw [← dvd_deriv_linearPoly_iff_of_mk_eq (H := projZeroHyperplane K n)
      (projZero_ne_zero K n) rfl, linearPoly_proj]
    exact evalZeroAlgHom_eq_zero_iff_X_zero_dvd.mp h0
  else (mem_logDerSubmodule_iff.mp hθ) H (Finset.mem_erase.mpr ⟨hH0, hH⟩)
private lemma X_zero_smul_mem_logDerSubmodule {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)} {η : Der K (n + 1)}
    (hη : η ∈ logDerSubmodule (B.erase (projZeroHyperplane K n))) :
    (X (0 : Fin (n + 1)) : Poly K (n + 1)) • η ∈ logDerSubmodule B :=
  mem_logDerSubmodule_of_erase_of_evalZero_eq_zero (Submodule.smul_mem _ _ hη) (by simp)
private lemma associated_definingPoly_X_zero_mul_erase {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)}
    (hH0 : projZeroHyperplane K n ∈ B) :
    Associated (definingPoly B) ((X (0 : Fin (n + 1)) : Poly K (n + 1)) *
      definingPoly (B.erase (projZeroHyperplane K n))) := by
  conv_lhs => rw [← Finset.insert_erase hH0, definingPoly_insert (Finset.notMem_erase _ B)]
  refine Associated.mul_right (c := definingPoly (B.erase (projZeroHyperplane K n))) ?_
  rw [← linearPoly_proj (K := K) (0 : Fin (n + 1)),
    associated_linearPoly_iff (projZeroHyperplane K n).rep_ne_zero (projZero_ne_zero K n),
    Projectivization.mk_rep]; rfl
private lemma isHomogeneousDeriv_of_X_zero_smul {n m : ℕ} {η ξ : Der K (n + 1)}
    (hη : IsHomogeneousDeriv η (m + 1))
    (heq : η = (X (0 : Fin (n + 1)) : Poly K (n + 1)) • ξ) : IsHomogeneousDeriv ξ m :=
  isHomogeneousDeriv_iff.mpr fun r ↦ isHomogeneous_of_mul_eq (d := 1) (m := m)
    (by simpa [add_comm] using (isHomogeneousDeriv_iff.mp hη r)) (MvPolynomial.isHomogeneous_X K 0)
    (MvPolynomial.X_ne_zero 0) (by simpa using congrArg (fun D ↦ D (X r)) heq)
private lemma prod_prime_pow_dvd_of_forall_dvd {σ : Type*} [Fintype σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {m : ℙ K (Dual K (σ → K)) → ℕ} {p : MvPolynomial σ K}
    (h : ∀ H ∈ A, linearPoly H.rep ^ m H ∣ p) : (∏ H ∈ A, linearPoly H.rep ^ m H) ∣ p :=
  Finset.prod_dvd_of_isRelPrime (fun H₁ _ H₂ _ hne ↦ IsRelPrime.pow_left <| IsRelPrime.pow_right <|
    (prime_linearPoly H₁.rep_ne_zero).irreducible.isRelPrime_iff_not_dvd.mpr fun hd ↦ hne <| by
      rwa [dvd_linearPoly_iff_eq H₁.rep_ne_zero H₂.rep_ne_zero, H₁.mk_rep, H₂.mk_rep] at hd) h
/-- Multiplicity quotient divisibility: for `B' = B.erase (projZeroHyperplane K n)` and
`B'' = restrictCoordZero K B`, there exists a nonzero homogeneous `q` of degree
`B'.card - B''.card` with `evalZeroAlgHom (definingPoly B') = q * definingPoly B''` and
`q ∣ evalZeroAlgHom (θ (X 0))` for every `θ ∈ logDerSubmodule B'`. -/
theorem exists_multiplicityQuot_dvd_evalZero_apply_X_zero {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] (B : Finset (ℙ K (Dual K (Fin (n + 1) → K)))) :
    let B' := B.erase (projZeroHyperplane K n); let B'' := restrictCoordZero K B
    ∃ q : MvPolynomial (Fin n) K, q ≠ 0 ∧ q.IsHomogeneous (B'.card - B''.card) ∧
      evalZeroAlgHom (definingPoly B') = q * definingPoly B'' ∧
      ∀ θ ∈ logDerSubmodule B', q ∣ evalZeroAlgHom (θ (X 0)) := by
  classical
  intro B' B''
  let fib (K' : ℙ K (Dual K (Fin n → K))) : Arr K (n + 1) := B'.filter fun H' ↦
    ∃ h : H' ≠ projZeroHyperplane K n, mapDual (tailHyperplaneEquiv K n) (restrictPoint h) = K'
  have hfib_ne : ∀ K' ∈ B'', (fib K').Nonempty := fun K' hK' ↦ by
    obtain ⟨L, hL, rfl⟩ := (mem_mapCentral_iff_exists _).mp hK'
    obtain ⟨H', hH'B, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    exact ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hH'B⟩, hne, rfl⟩⟩
  have hB'_part : B' = B''.biUnion fib := by
    ext H'; simp only [Finset.mem_biUnion, Finset.mem_filter, fib]
    refine ⟨fun hH' ↦ ?_, fun ⟨_, _, hH', _⟩ ↦ hH'⟩; have hne := Finset.ne_of_mem_erase hH'
    exact ⟨mapDual (tailHyperplaneEquiv K n) (restrictPoint hne),
      (mem_mapCentral_iff_exists _).mpr ⟨restrictPoint hne, mem_restrictCentral_iff.mpr
        ⟨H', (Finset.mem_erase.mp hH').2, hne, rfl⟩, rfl⟩, hH', hne, rfl⟩
  have hdisj : Set.PairwiseDisjoint (B'' : Set _) fib := fun K₁ _ K₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨_, _, rfl⟩ := (Finset.mem_filter.mp h₂).2; exact hne rfl
  have hfib_assoc : ∀ K' ∈ B'', ∀ S ⊆ fib K',
      Associated (evalZeroAlgHom (definingPoly S)) (linearPoly K'.rep ^ S.card) := fun _ _ S hS ↦ by
    rw [definingPoly_def, map_prod, ← Finset.prod_const]
    exact associated_finset_prod S fun H' hH' ↦ by
      obtain ⟨_, hne, rfl⟩ := Finset.mem_filter.mp (hS hH')
      exact associated_evalZero_linearPoly_restrict hne
  have hQ'_assoc : Associated (evalZeroAlgHom (definingPoly B'))
      ((∏ K' ∈ B'', linearPoly K'.rep ^ ((fib K').card - 1)) * definingPoly B'') := by
    rw [definingPoly_def, hB'_part, Finset.prod_biUnion hdisj, map_prod, definingPoly_def,
      ← Finset.prod_mul_distrib]; refine associated_finset_prod B'' fun K' hK' ↦ ?_
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr (hfib_ne K' hK')), ← definingPoly_def]
    exact hfib_assoc K' hK' (fib K') Finset.Subset.rfl
  obtain ⟨u, hu⟩ := hQ'_assoc.symm; obtain ⟨c, hc⟩ := exists_C_of_isUnit u.isUnit
  let q := (u : Poly K n) * ∏ K' ∈ B'', linearPoly K'.rep ^ ((fib K').card - 1)
  have hcard_sum : ∑ K' ∈ B'', ((fib K').card - 1) = B'.card - B''.card := by
    have h1 : ∑ K' ∈ B'', (fib K').card = B'.card := by rw [hB'_part, Finset.card_biUnion hdisj]
    have h2 : ∑ K' ∈ B'', ((fib K').card - 1) + B''.card = ∑ K' ∈ B'', (fib K').card := by
      rw [show B''.card = ∑ _ ∈ B'', 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K' hK' ↦
        Nat.sub_add_cancel (Finset.card_pos.mpr (hfib_ne K' hK'))
    omega
  refine ⟨q, mul_ne_zero u.ne_zero (Finset.prod_ne_zero_iff.mpr fun K' _ ↦
      pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp K'.rep_ne_zero)),
    by simpa [q, hc] using (hcard_sum ▸ MvPolynomial.IsHomogeneous.prod B''
      (fun K' ↦ linearPoly K'.rep ^ ((fib K').card - 1)) (fun K' ↦ (fib K').card - 1)
      fun K' _ ↦ by simpa using (isHomogeneous_linearPoly K'.rep).pow _).C_mul (c : K),
    by dsimp only [q]; rw [← hu]; ring, fun θ hθ ↦ ?_⟩
  rw [show q = (∏ K' ∈ B'', linearPoly K'.rep ^ ((fib K').card - 1)) * u from mul_comm _ _]
  refine (associated_mul_unit_left _ _ u.isUnit).dvd.trans (prod_prime_pow_dvd_of_forall_dvd
    fun K' hK' ↦ ?_)
  obtain ⟨H₁, hH₁⟩ := hfib_ne K' hK'; obtain ⟨hH1B', hne1', hEq1⟩ := Finset.mem_filter.mp hH₁
  obtain ⟨f₁, hf₁⟩ := (mem_logDerSubmodule_iff.mp hθ) H₁ hH1B'
  let θt := θ - f₁ • eulerDeriv K (Fin (n + 1))
  have hθt_mem : θt ∈ logDerSubmodule B' :=
    Submodule.sub_mem _ hθ (Submodule.smul_mem _ f₁ (eulerDeriv_mem_logDerSubmodule B'))
  have hθt_H1 : θt (linearPoly H₁.rep) = 0 := by simp [θt, hf₁, mul_comm]
  have hdvd_each : ∀ H' ∈ (fib K').erase H₁, linearPoly H'.rep ∣ θt (X 0) := fun H' hH' ↦ by
    obtain ⟨hne1, hH'fib⟩ := Finset.mem_erase.mp hH'
    obtain ⟨hH'B', hne', hEq'⟩ := Finset.mem_filter.mp hH'fib
    obtain ⟨v, hv⟩ := (((hEq'.trans hEq1.symm) ▸ associated_evalZero_linearPoly_restrict hne'
      ).trans (associated_evalZero_linearPoly_restrict hne1').symm).symm
    obtain ⟨a, ha⟩ := exists_C_of_isUnit v.isUnit
    obtain ⟨r, hr⟩ := evalZeroAlgHom_eq_zero_iff_X_zero_dvd.mp (by
      rw [map_sub, map_mul, evalZeroAlgHom_C, ← ha, mul_comm, hv, sub_self] :
        evalZeroAlgHom (linearPoly H'.rep - C (a : K) * linearPoly H₁.rep) = 0)
    obtain ⟨b, rfl⟩ := exists_C_of_isHomogeneous_zero (isHomogeneous_of_mul_eq (d := 1) (m := 0)
      ((isHomogeneous_linearPoly H'.rep).sub ((isHomogeneous_linearPoly H₁.rep).C_mul (a : K)))
      (MvPolynomial.isHomogeneous_X K 0) (MvPolynomial.X_ne_zero 0) hr)
    have hb0 : b ≠ 0 := fun hb ↦ hne1 <| by
      rw [hb, map_zero, mul_zero, sub_eq_zero, ← linearPoly_smul] at hr
      simpa [H'.mk_rep, H₁.mk_rep] using (Projectivization.mk_eq_mk_iff' K H'.rep H₁.rep
        H'.rep_ne_zero H₁.rep_ne_zero).mpr ⟨(a : K), (linearPoly_injective hr).symm⟩
    have hdvd' := (mem_logDerSubmodule_iff.mp hθt_mem) H' hH'B'
    rw [show θt (linearPoly H'.rep) = C b * θt (X 0) by
      rw [show linearPoly H'.rep = C (a : K) * linearPoly H₁.rep + C b * X 0 by
          rw [← sub_eq_iff_eq_add', hr, mul_comm], map_add, Derivation.leibniz,
        MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul, hθt_H1, mul_zero, zero_add,
        Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]] at hdvd'
    exact ((Units.mk0 b hb0).isUnit.map C).dvd_mul_left.mp (mul_comm (C b) _ ▸ hdvd')
  have hmap := map_dvd evalZeroAlgHom (show definingPoly ((fib K').erase H₁) ∣ θt (X 0) by
    simpa [definingPoly_def] using
      prod_prime_pow_dvd_of_forall_dvd (m := fun _ ↦ 1) (by simpa using hdvd_each))
  rw [show evalZeroAlgHom (θt (X 0)) = evalZeroAlgHom (θ (X 0)) by simp [θt]] at hmap
  have hass := hfib_assoc K' hK' ((fib K').erase H₁) (Finset.erase_subset H₁ (fib K'))
  rw [Finset.card_erase_of_mem hH₁] at hass; exact hass.symm.dvd.trans hmap

end AdaptedCoords

/-! ### 2. Terao's Addition–Deletion Theorem -/

section AdditionDeletionCoord
variable {K : Type*} [Field K]

private lemma homog_span_coeffs {σ : Type*} [Fintype σ] {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j))
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A)
    {η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {k : ℕ}
    (hηA : η ∈ logDerSubmodule A) (hηk : IsHomogeneousDeriv η k) :
    ∃ p : σ → MvPolynomial σ K, ∑ j : σ, p j • θ j = η ∧ (∀ j, k < d j → p j = 0) ∧
      (∀ j, d j ≤ k → (p j).IsHomogeneous (k - d j)) := by
  classical obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp (hspan.symm ▸ hηA)
  have hcomp := congrArg (homogComponentDeriv k) hc
  rw [homogComponentDeriv_of_isHomogeneousDeriv hηk, homogComponentDeriv_sum] at hcomp
  refine ⟨fun j ↦ if d j ≤ k then homogeneousComponent (k - d j) (c j) else 0, ?_,
    fun j hgt ↦ by simp [show ¬ d j ≤ k by omega],
    fun j hle ↦ by simp [hle, MvPolynomial.homogeneousComponent_isHomogeneous]⟩
  rw [← hcomp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [homogComponentDeriv_smul_of_isHomogeneousDeriv k (c j) (hθd j).2]
  by_cases h : d j ≤ k <;> simp [h]
private lemma sum_subtype_filter {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) :
    ∑ i ∈ Finset.univ.filter p, f i = ∑ x : {i : ι // p i}, f x.val :=
  Finset.sum_subtype (Finset.univ.filter p) (by simp) f
private lemma sum_eq_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) (h0 : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ x : {i : ι // p i}, f x.val := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p))
    (fun i _ hi ↦ h0 i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)),
    sum_subtype_filter]
private lemma card_subtype_of_multiset_eq {n : ℕ} {d : Fin (n + 1) → ℕ} {e : Fin n → ℕ} {a : ℕ}
    (h : Finset.univ.val.map d = Finset.univ.val.map e + {a}) (p : ℕ → Prop) [DecidablePred p] :
    Fintype.card {j : Fin (n + 1) // p (d j)} =
      Fintype.card {i : Fin n // p (e i)} + if p a then 1 else 0 := by
  have h1 := congrArg (fun M : Multiset ℕ ↦ (M.filter p).card) h
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at h1
  have hmap : ∀ {σ : Type} [Fintype σ] (f : σ → ℕ),
      ((Finset.univ.val.map f).filter p).card = Fintype.card {x : σ // p (f x)} := fun f ↦ by
    rw [Multiset.filter_map, Multiset.card_map, Fintype.card_subtype, ← Finset.card_val]; rfl
  rw [hmap d, hmap e] at h1; by_cases hp : p a <;> simp_all
private lemma univ_val_eq_cons_map_succAbove {n : ℕ} (j₀ : Fin (n + 1)) :
    (Finset.univ : Finset (Fin (n + 1))).val = j₀ ::ₘ Finset.univ.val.map j₀.succAbove := by
  have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ j₀))
  rw [Finset.insert_val_of_notMem (Finset.notMem_erase j₀ Finset.univ)] at h1
  have h2 := congrArg Finset.val (show Finset.univ.image j₀.succAbove = Finset.univ.erase j₀ by
    ext; simp)
  rw [Finset.image_val_of_injOn Fin.succAbove_right_injective.injOn] at h2; rw [← h1, ← h2]
private lemma multiset_map_update_add {n : ℕ} (f : Fin (n + 1) → ℕ) (j₀ : Fin (n + 1)) (a b : ℕ)
    (hj₀ : f j₀ = a) :
    Finset.univ.val.map (Function.update f j₀ b) + {a} = Finset.univ.val.map f + {b} := by
  rw [univ_val_eq_cons_map_succAbove j₀, Multiset.map_cons, Multiset.map_cons, Function.update_self,
    hj₀, Multiset.map_map, Multiset.map_map, show Function.update f j₀ b ∘ j₀.succAbove =
      f ∘ j₀.succAbove from funext fun k ↦ Function.update_of_ne (j₀.succAbove_ne k) _ _,
    ← Multiset.singleton_add, ← Multiset.singleton_add]; abel
private lemma det_saitoMatrix_updateCol_sum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (j₀ : σ)
    (c : σ → MvPolynomial σ K) :
    (saitoMatrix (Function.update θ j₀ (∑ j : σ, c j • θ j))).det =
      c j₀ * (saitoMatrix θ).det := by
  rw [show saitoMatrix (Function.update θ j₀ (∑ j : σ, c j • θ j)) =
      (saitoMatrix θ).updateCol j₀ (fun k ↦ ∑ i, c i • saitoMatrix θ k i) from
    Matrix.ext fun i k ↦ if hk : k = j₀ then by subst hk; simp [saitoMatrix_apply]
      else by simp [hk, saitoMatrix_apply], Matrix.det_updateCol_sum, smul_eq_mul]
private lemma sum_deg_eq_card {σ : Type*} [Fintype σ] [DecidableEq σ]
    {B : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly B)) : ∑ j, d j = B.card :=
  ((associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hθ j).1) (fun j ↦ (hθ j).2)).mp hdet).2
private lemma associated_C_mul_left {σ : Type*} {a b : MvPolynomial σ K} {c : K}
    (hc : c ≠ 0) (h : Associated a b) : Associated (C c * a) b := by
  classical exact ((associated_mul_unit_left a (C c) ((Units.mk0 c hc).isUnit.map C)).symm.trans
    (by rw [mul_comm])).symm.trans h
private lemma eq_zero_of_mul_isHomogeneous_lt {σ : Type*} {d k : ℕ} {p q r : MvPolynomial σ K}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous d) (hq0 : q ≠ 0) (hlt : k < d)
    (heq : p = q * r) : r = 0 := by_contra fun hr0 ↦ by
  have htd := congrArg MvPolynomial.totalDegree heq
  rw [hp.totalDegree (heq ▸ mul_ne_zero hq0 hr0), MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0,
    hq.totalDegree hq0] at htd; omega
private lemma sum_of_multiset_eq {n : ℕ} {d : Fin (n + 1) → ℕ} {e : Fin n → ℕ} {a : ℕ}
    (h : Finset.univ.val.map d = Finset.univ.val.map e + {a}) : ∑ j, d j = (∑ i, e i) + a := by
  simpa only [Multiset.sum_add, Multiset.sum_singleton, ← Finset.sum_eq_multiset_sum] using
    congrArg Multiset.sum h
private lemma isFreeCoord_of_erase_of_restrictCoordZero {n d : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)}
    (hH0 : projZeroHyperplane K n ∈ B) {E : Multiset ℕ}
    (hB' : IsFreeCoord (B.erase (projZeroHyperplane K n)))
    (hB'' : IsFreeCoord (restrictCoordZero K B))
    (hE' : coordExponents (B.erase (projZeroHyperplane K n)) = E + {d})
    (hE'' : coordExponents (restrictCoordZero K B) = E) :
    IsFreeCoord B ∧ coordExponents B = E + {d + 1} := by
  set B' := B.erase (projZeroHyperplane K n); set B'' := restrictCoordZero K B
  obtain ⟨θ, deg, hθd, hdet'⟩ := (isFreeCoord_def _).mp hB'
  obtain ⟨φ, deg'', hφd, hdet''⟩ := (isFreeCoord_def _).mp hB''
  have hmult : Finset.univ.val.map deg = Finset.univ.val.map deg'' + {d} := by
    rw [← coordExponents_eq_of_saito hθd hdet', ← coordExponents_eq_of_saito hφd hdet'', hE', hE'']
  obtain ⟨q, hq_ne, hq_hom, hQ'_eq, hq_dvd⟩ := exists_multiplicityQuot_dvd_evalZero_apply_X_zero B
  rw [show B'.card - B''.card = d by
    have := sum_deg_eq_card hθd hdet'; have := sum_deg_eq_card hφd hdet''
    have := sum_of_multiset_eq hmult; omega] at hq_hom
  choose g hg_eq hg_hom hg_zero using fun j : Fin (n + 1) ↦ show ∃ g : Poly K n,
      evalZeroAlgHom (θ j (X 0)) = g * q ∧ (d ≤ deg j → g.IsHomogeneous (deg j - d)) ∧
      (deg j < d → g = 0) by
    obtain ⟨g, hg⟩ := hq_dvd (θ j) (hθd j).1
    have hev := evalZeroAlgHom_isHomogeneous (isHomogeneousDeriv_iff.mp (hθd j).2 0)
    exact ⟨g, by rw [hg, mul_comm], fun hge ↦ isHomogeneous_of_mul_eq
      (by rwa [Nat.add_sub_of_le hge]) hq_hom hq_ne hg,
      fun hlt ↦ eq_zero_of_mul_isHomogeneous_lt hev hq_hom hq_ne hlt hg⟩
  obtain ⟨j₀, hj₀_deg, hj₀_ne⟩ : ∃ j₀ : Fin (n + 1), deg j₀ = d ∧ g j₀ ≠ 0 := by
    classical by_contra hall; push Not at hall
    have ⟨hspan'', _⟩ := (saito_criterion (fun i ↦ (hφd i).1)).mpr hdet''
    let S := {j : Fin (n + 1) // deg j ≤ d}; let T := {i : Fin n // deg'' i ≤ d}
    have hcard : Fintype.card T < Fintype.card S := by
      have h1 := card_subtype_of_multiset_eq hmult (· ≤ d); simp only [le_refl, ↓reduceIte] at h1
      change Fintype.card {i // deg'' i ≤ d} < Fintype.card {j // deg j ≤ d}; omega
    have hg0 : ∀ j : S, evalZeroAlgHom (θ j.val (X 0)) = 0 := fun j ↦ by
      rw [hg_eq]; rcases lt_or_eq_of_le j.property with h | h <;> simp [hg_zero, hall, h]
    choose c hc_eq hc_zero _ using fun j : S ↦ homog_span_coeffs hφd hspan''
      (restrictDeriv_mem_logDerSubmodule hH0
        (mem_logDerSubmodule_of_erase_of_evalZero_eq_zero (hθd j.val).1 (hg0 j)))
      (isHomogeneousDeriv_restrictDeriv (hθd j.val).2)
    let K' := FractionRing (Poly K n); let ι := algebraMap (Poly K n) K'
    obtain ⟨x, hx, j₁, hj₁⟩ := Fintype.not_linearIndependent_iff.mp (show
      ¬ LinearIndependent K' (fun (j : S) (i : T) ↦ ι (c j i.val)) from fun hli ↦ by
        have hle := hli.fintype_card_le_finrank; rw [Module.finrank_pi] at hle; omega)
    let y : Fin (n + 1) → K' := fun j ↦ if h : deg j ≤ d then x ⟨j, h⟩ else 0
    let M := (saitoMatrix θ).map evalZeroAlgHom.toRingHom; let N := M.map ι
    have hNy : N.mulVec y = 0 := funext fun r ↦ by
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
        sum_eq_sum_subtype (fun j : Fin (n + 1) ↦ deg j ≤ d) _ fun j hj ↦ by simp [y, hj]]
      refine Fin.cases (Finset.sum_eq_zero fun j _ ↦ by simp [N, M, saitoMatrix_apply, hg0 j])
        (fun k ↦ ?_) r
      calc ∑ j : S, N k.succ j.val * y j.val
          = ∑ j : S, x j * ∑ i : T, ι (c j i.val) * ι (φ i.val (X k)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [y, j.property, ↓reduceDIte, N, M, Matrix.map_apply, saitoMatrix_apply]
              rw [mul_comm]; congr 1; change ι (evalZeroAlgHom (θ j.val (X k.succ))) = _
              rw [← restrictDeriv_X, ← hc_eq j, deriv_sum_apply, map_sum, sum_eq_sum_subtype
                (fun i : Fin n ↦ deg'' i ≤ d) _ fun i hi ↦ by
                  have := j.property; simp [hc_zero j i (by omega)]]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_mul]
        _ = ∑ i : T, (∑ j : S, x j * ι (c j i.val)) * ι (φ i.val (X k)) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            have hi := congrFun hx i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.zero_apply] at hi; rw [hi, zero_mul]
    have hMdet : M.det = 0 := IsFractionRing.injective (Poly K n) K' <| by
      rw [map_zero, ← ringHom_map_det_eq ι M]; by_contra hdet0; apply hj₁
      obtain ⟨Ni, hNi⟩ := ((Matrix.isUnit_iff_isUnit_det N).mpr (Ne.isUnit hdet0)).exists_left_inv
      have h1 := congrArg Ni.mulVec hNy
      rw [Matrix.mulVec_mulVec, hNi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      simpa [y, j₁.property] using congrFun h1 j₁.val
    have h1 : Associated (evalZeroAlgHom.toRingHom (saitoMatrix θ).det)
        (evalZeroAlgHom (definingPoly B')) := hdet'.map evalZeroAlgHom.toRingHom.toMonoidHom
    rw [← ringHom_map_det_eq evalZeroAlgHom.toRingHom (saitoMatrix θ), hQ'_eq] at h1
    obtain ⟨u, hu⟩ := h1
    exact mul_ne_zero hq_ne (definingPoly_ne_zero B'') (by rw [← hu, hMdet, zero_mul])
  obtain ⟨c₀, hc₀⟩ := exists_C_of_isHomogeneous_zero (by simpa [hj₀_deg] using hg_hom j₀ hj₀_deg.ge)
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hj₀_ne (by simp [hc₀, h])
  let r : Fin (n + 1) → Poly K (n + 1) := fun j ↦ C c₀⁻¹ * MvPolynomial.rename Fin.succ (g j)
  let θnew : Fin (n + 1) → Der K (n + 1) := fun j ↦
    if j = j₀ then (X (0 : Fin (n + 1)) : Poly K (n + 1)) • θ j₀ else θ j - r j • θ j₀
  let degnew : Fin (n + 1) → ℕ := Function.update deg j₀ (d + 1)
  have hθnew : ∀ j, θnew j ∈ logDerSubmodule B ∧ IsHomogeneousDeriv (θnew j) (degnew j) := fun j ↦
    if hj : j = j₀ then by
      subst hj; simp only [θnew, degnew, ↓reduceIte, Function.update_self]
      refine ⟨X_zero_smul_mem_logDerSubmodule (hθd j).1, ?_⟩
      simpa [hj₀_deg, add_comm] using
        isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hθd j).2
    else ⟨mem_logDerSubmodule_of_erase_of_evalZero_eq_zero (by
        simp only [θnew, hj, ↓reduceIte]
        exact Submodule.sub_mem _ (hθd j).1 (Submodule.smul_mem _ (r j) (hθd j₀).1)) (by
        simp only [θnew, hj, ↓reduceIte, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_sub, map_mul, r, evalZeroAlgHom_C,
          evalZeroAlgHom_rename_succ, hg_eq, hc₀]
        rw [show C c₀⁻¹ * g j * (C c₀ * q) = C (c₀⁻¹ * c₀) * (g j * q) by rw [map_mul]; ring,
          inv_mul_cancel₀ hc₀_ne, map_one, one_mul, sub_self]), by
        simp only [θnew, degnew, hj, ↓reduceIte, Function.update_of_ne hj]
        by_cases hlt : deg j < d
        · rw [show r j = 0 by simp [r, hg_zero j hlt], zero_smul, sub_zero]; exact (hθd j).2
        · have h2 : IsHomogeneousDeriv (r j • θ j₀) (deg j) := by
            have := isHomogeneousDeriv_smul
              (((hg_hom j (by omega)).rename_isHomogeneous (f := Fin.succ)).C_mul c₀⁻¹) (hθd j₀).2
            rwa [hj₀_deg, Nat.sub_add_cancel (by omega)] at this
          exact isHomogeneousDeriv_iff.mpr fun k ↦
            (isHomogeneousDeriv_iff.mp (hθd j).2 k).sub (isHomogeneousDeriv_iff.mp h2 k)⟩
  have hdet_new : Associated (saitoMatrix θnew).det (definingPoly B) := by
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly K (n + 1)) :=
      (1 : Matrix _ _ _).updateRow j₀ (Function.update (fun j ↦ -r j) j₀ (X 0))
    have hmat : saitoMatrix θnew = saitoMatrix θ * T := Matrix.ext fun i k ↦ by
      rw [Matrix.mul_apply, saitoMatrix_apply]; by_cases hk : k = j₀
      · subst hk; rw [Finset.sum_eq_single k (fun j _ hj ↦ by
          simp [T, Matrix.updateRow_ne hj, Matrix.one_apply_ne hj])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp [θnew, T, saitoMatrix_apply, mul_comm]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
          Finset.sum_eq_zero fun j hj ↦ by
            simp [T, Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)),
              Matrix.one_apply_ne (Finset.ne_of_mem_erase hj)], add_zero]
        simp [θnew, T, hk, saitoMatrix_apply]; ring
    have hTdet : T.det = X 0 := by
      simpa [show (∑ k, Function.update (fun j ↦ -r j) j₀ (X 0) k • (1 : Matrix _ _ _) k) =
        Function.update (fun j ↦ -r j) j₀ (X 0) from funext fun _ ↦ by simp [Matrix.one_apply]]
        using Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly K (n + 1)))
          j₀ (Function.update (fun j ↦ -r j) j₀ (X 0))
    rw [hmat, Matrix.det_mul, hTdet, mul_comm]
    exact (hdet'.mul_left (X 0)).trans (associated_definingPoly_X_zero_mul_erase hH0).symm
  refine ⟨(isFreeCoord_def _).mpr ⟨θnew, degnew, hθnew, hdet_new⟩, ?_⟩
  rw [coordExponents_eq_of_saito hθnew hdet_new]; exact add_right_cancel (b := {d}) <| by
    rw [multiset_map_update_add deg j₀ d (d + 1) hj₀_deg,
      ← coordExponents_eq_of_saito hθd hdet', hE']; abel
private lemma isFreeCoord_erase_of_restrictCoordZero {n d : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)}
    (hH0 : projZeroHyperplane K n ∈ B) {E : Multiset ℕ} (hB : IsFreeCoord B)
    (hB'' : IsFreeCoord (restrictCoordZero K B)) (hE : coordExponents B = E + {d + 1})
    (hE'' : coordExponents (restrictCoordZero K B) = E) :
    IsFreeCoord (B.erase (projZeroHyperplane K n)) ∧
      coordExponents (B.erase (projZeroHyperplane K n)) = E + {d} := by
  set B' := B.erase (projZeroHyperplane K n); set B'' := restrictCoordZero K B
  obtain ⟨θ, deg, hθd, hdet⟩ := (isFreeCoord_def _).mp hB
  obtain ⟨φ, deg'', hφd, hdet''⟩ := (isFreeCoord_def _).mp hB''
  have hmult : Finset.univ.val.map deg = Finset.univ.val.map deg'' + {d + 1} := by
    rw [← coordExponents_eq_of_saito hθd hdet, ← coordExponents_eq_of_saito hφd hdet'', hE, hE'']
  obtain ⟨q, hq_ne, hq_hom, _, hq_dvd⟩ := exists_multiplicityQuot_dvd_evalZero_apply_X_zero B
  rw [show B'.card - B''.card = d by
    have := sum_deg_eq_card hθd hdet; have := sum_deg_eq_card hφd hdet''
    have := sum_of_multiset_eq hmult; have : B'.card + 1 = B.card := Finset.card_erase_add_one hH0
    omega] at hq_hom
  have ⟨hspan, hli⟩ := (saito_criterion (fun j ↦ (hθd j).1)).mpr hdet
  have ⟨hspan'', _⟩ := (saito_criterion (fun i ↦ (hφd i).1)).mpr hdet''
  choose A hA_eq hA_zero hA_hom using fun j ↦ homog_span_coeffs hφd hspan''
    (restrictDeriv_mem_logDerSubmodule hH0 (hθd j).1) (isHomogeneousDeriv_restrictDeriv (hθd j).2)
  choose Mk hMk using fun (k : ℕ) (i : {i : Fin n // deg'' i = k})
      (j : {j : Fin (n + 1) // deg j = k}) ↦
    exists_C_of_isHomogeneous_zero
      (by simpa [i.property, j.property] using hA_hom j.val i.val (by omega))
  let Lift (k : ℕ) (i : Fin n) : Prop := ∃ b : Fin (n + 1) → Poly K n,
    ∑ j, b j • restrictDeriv (θ j) = φ i ∧ ∀ j, k < deg j → b j = 0
  have hstep : ∀ (k : ℕ) (c : {j : Fin (n + 1) // deg j = k} → K),
      (∀ i, deg'' i < k → Lift (deg'' i) i) → ∃ p : Fin (n + 1) → Poly K n,
        (∀ j, k ≤ deg j → p j = 0) ∧
        ∑ j, ((if h : deg j = k then (C (c ⟨j, h⟩) : Poly K n) else 0) - p j) •
          restrictDeriv (θ j) = ∑ i : {i : Fin n // deg'' i = k},
            (C (Matrix.mulVecLin (Matrix.of (Mk k)) c i) : Poly K n) • φ i.val := fun k c hlt ↦ by
    let f : Fin n → Poly K n := fun i ↦
      ∑ j : {j : Fin (n + 1) // deg j = k}, C (c j) * A j.val i
    choose B' hB'_eq hB'_zero using fun i : {i : Fin n // deg'' i < k} ↦ hlt i.val i.property
    refine ⟨fun j ↦ ∑ i : {i : Fin n // deg'' i < k}, f i.val * B' i j, fun j hge ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hB'_zero i j (by have := i.property; omega), mul_zero], ?_⟩
    rw [Finset.sum_congr rfl fun _ _ ↦ sub_smul .., Finset.sum_sub_distrib,
      show ∑ j, (∑ i : {i : Fin n // deg'' i < k}, f i.val * B' i j) • restrictDeriv (θ j) =
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ deg'' i < k, f i • φ i by
        simp_rw [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm, sum_subtype_filter (fun i : Fin n ↦ deg'' i < k)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.smul_sum, hB'_eq i],
      show ∑ j : Fin (n + 1), (if h : deg j = k then (C (c ⟨j, h⟩) : Poly K n) else 0) •
          restrictDeriv (θ j) = ∑ i : Fin n, f i • φ i by
        rw [sum_eq_sum_subtype (fun j : Fin (n + 1) ↦ deg j = k) _ fun j hj ↦ by simp [hj],
          Finset.sum_congr rfl fun j _ ↦ show _ = ∑ i : Fin n, (C (c j) * A j.val i) • φ i by
            simp only [j.property, ↓reduceDIte, ← hA_eq j.val, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ smul_smul .., Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul ..).symm,
      ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.filter fun i : Fin n ↦ deg'' i < k)),
      add_sub_cancel_right, ← Finset.sum_subset
        (s₁ := Finset.univ.filter fun i : Fin n ↦ deg'' i = k)
        (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩) (fun i hi hni ↦ by
        have hgt : k < deg'' i := by simp at hi hni; omega
        rw [show f i = 0 from Finset.sum_eq_zero fun j _ ↦ by
          rw [hA_zero j.val i (by have := j.property; omega), mul_zero], zero_smul]),
      sum_subtype_filter (fun i : Fin n ↦ deg'' i = k)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • φ i.val) <| by
      simp_rw [f, hMk k i, ← map_mul, ← map_sum, mul_comm (c _)]; rfl
  have hη_of_ker : ∀ (k : ℕ) (c : {j : Fin (n + 1) // deg j = k} → K)
      (p : Fin (n + 1) → Poly K n), (∀ j, k ≤ deg j → p j = 0) →
      ∑ j, ((if h : deg j = k then (C (c ⟨j, h⟩) : Poly K n) else 0) - p j) •
        restrictDeriv (θ j) = 0 →
      ∃ qf : Fin (n + 1) → Poly K (n + 1), (∀ j : {j // deg j = k}, qf j.val = C (c j)) ∧
        let η := ∑ j, qf j • θ j
        η ∈ logDerSubmodule B ∧ IsHomogeneousDeriv η k ∧ restrictDeriv η = 0 :=
    fun k c p hp0 hker ↦ by
    let ph : Fin (n + 1) → Poly K n := fun j ↦
      if deg j < k then homogeneousComponent (k - deg j) (p j) else 0
    have hker' : ∑ j, ((if h : deg j = k then (C (c ⟨j, h⟩) : Poly K n) else 0) - ph j) •
        restrictDeriv (θ j) = 0 := by
      have hc := congrArg (homogComponentDeriv k) hker
      rw [homogComponentDeriv_sum, show homogComponentDeriv k (0 : Der K n) = 0 from
        deriv_ext_X fun _ ↦ by simp [homogComponentDeriv_X]] at hc
      rw [← hc]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [homogComponentDeriv_smul_of_isHomogeneousDeriv k _
        (isHomogeneousDeriv_restrictDeriv (hθd j).2)]
      by_cases heq : deg j = k
      · simp only [heq, le_refl, ↓reduceIte, ↓reduceDIte, hp0 j heq.ge, sub_zero, Nat.sub_self, ph,
          lt_irrefl]
        have h0 := MvPolynomial.homogeneousComponent_of_mem (m := 0)
          (MvPolynomial.isHomogeneous_C (Fin n) (c ⟨j, heq⟩))
        simp only [↓reduceIte] at h0; rw [h0]
      · by_cases hlt : deg j < k
        · simp [heq, hlt, hlt.le, ph, map_neg]
        · simp [heq, hlt, show ¬ deg j ≤ k by omega, ph]
    refine ⟨fun j ↦ (if h : deg j = k then C (c ⟨j, h⟩) else 0) - MvPolynomial.rename Fin.succ
        (ph j), fun j ↦ by simp [j.property, ph], Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hθd j).1, isHomogeneousDeriv_iff.mpr fun r ↦ by
        rw [deriv_sum_apply]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
        by_cases heq : deg j = k
        · simp only [heq, ↓reduceDIte, ph, lt_irrefl, ↓reduceIte, map_zero, sub_zero,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact heq ▸ (isHomogeneousDeriv_iff.mp (hθd j).2 r).C_mul (c ⟨j, heq⟩)
        · by_cases hlt : deg j < k
          · simp only [heq, ↓reduceDIte, zero_sub, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              neg_mul, ph, hlt, ↓reduceIte]; exact (Nat.sub_add_cancel hlt.le ▸
              (MvPolynomial.homogeneousComponent_isHomogeneous _ _).rename_isHomogeneous.mul
                (isHomogeneousDeriv_iff.mp (hθd j).2 r)).neg
          · simp only [heq, ↓reduceDIte, ph, hlt, ↓reduceIte, map_zero, sub_self, zero_smul,
              zero_apply]; exact MvPolynomial.isHomogeneous_zero _ _ _,
      by rw [restrictDeriv_sum, ← hker']; refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [restrictDeriv_smul]; congr 1
         simp only [map_sub, evalZeroAlgHom_rename_succ]; by_cases h : deg j = k <;> simp [h]⟩
  have hlift : ∀ k ≤ d, ∀ i, deg'' i = k → Lift k i := fun k ↦ by
    induction k using Nat.strongRecOn with | ind k ih =>
      intro hkd
      have hih : ∀ i, deg'' i < k → Lift (deg'' i) i := fun i hi ↦ ih (deg'' i) hi (by omega) i rfl
      have hinj : Function.Injective (Matrix.mulVecLin (Matrix.of (Mk k))) := by
        rw [injective_iff_map_eq_zero]; intro c hc; obtain ⟨p, hp0, hpeq⟩ := hstep k c hih
        obtain ⟨qf, hqf, hηB, hη_hom, hη_ker⟩ := hη_of_ker k c p hp0 (by rw [hpeq, hc]; simp)
        obtain ⟨ξ, hξB', hη_X0⟩ := (restrictDeriv_eq_zero_iff_exists_X_zero_smul hH0 hηB).mp hη_ker
        have hξB : ξ ∈ logDerSubmodule B := by
          cases k with
          | zero => rw [show ξ = 0 from deriv_ext_X fun r ↦ eq_zero_of_mul_isHomogeneous_lt
              (isHomogeneousDeriv_iff.mp hη_hom r) (MvPolynomial.isHomogeneous_X K 0)
              (MvPolynomial.X_ne_zero 0) zero_lt_one (by
                simpa using congrArg (fun D ↦ D (X r)) hη_X0)]; exact Submodule.zero_mem _
          | succ m =>
            refine mem_logDerSubmodule_of_erase_of_evalZero_eq_zero hξB' ?_
            obtain ⟨r, hr⟩ := hq_dvd ξ hξB'
            rw [hr, eq_zero_of_mul_isHomogeneous_lt (evalZeroAlgHom_isHomogeneous
              (isHomogeneousDeriv_iff.mp (isHomogeneousDeriv_of_X_zero_smul hη_hom hη_X0) 0))
              hq_hom hq_ne (by omega) hr, mul_zero]
        obtain ⟨s, hs⟩ :=
          (Submodule.mem_span_range_iff_exists_fun (Poly K (n + 1))).mp (hspan.symm ▸ hξB)
        have hzero : ∑ j : Fin (n + 1), (qf j - X 0 * s j) • θ j = 0 := by
          rw [Finset.sum_congr rfl fun _ _ ↦ sub_smul .., Finset.sum_sub_distrib,
            show ∑ j : Fin (n + 1), (X (0 : Fin (n + 1)) * s j) • θ j = ∑ j, qf j • θ j by
              rw [hη_X0, ← hs, Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul ..).symm, sub_self]
        funext j; have hj := Fintype.linearIndependent_iff.mp hli _ hzero j.val
        rw [hqf j, sub_eq_zero] at hj
        exact MvPolynomial.C_injective (Fin (n + 1)) K (by simpa using congrArg evalZeroAlgHom hj)
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_pi, Module.finrank_pi]
        simpa [show ¬ d + 1 = k by omega] using card_subtype_of_multiset_eq hmult (· = k))).mp hinj
      intro i hi; obtain ⟨c, hc⟩ := hsurj (Pi.single ⟨i, hi⟩ 1)
      obtain ⟨p, hp0, hpeq⟩ := hstep k c hih
      refine ⟨fun j ↦ (if h : deg j = k then C (c ⟨j, h⟩) else 0) - p j, ?_,
        fun j hgt ↦ by simp [show deg j ≠ k by omega, hp0 j (by omega)]⟩
      rw [hpeq, hc, Finset.sum_eq_single (⟨i, hi⟩ : {i : Fin n // deg'' i = k})
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  obtain ⟨c, j₀, hj₀_ne, hc⟩ : ∃ (c : {j : Fin (n + 1) // deg j = d + 1} → K) (j₀ : _),
      c j₀ ≠ 0 ∧ Matrix.mulVecLin (Matrix.of (Mk (d + 1))) c = 0 := by
    by_contra h; push Not at h
    have hle := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr
      fun x hx ↦ funext fun j ↦ by_contra fun h0 ↦ h x j h0 hx)
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    have h1 := card_subtype_of_multiset_eq hmult (· = d + 1); simp only [↓reduceIte] at h1
    change Fintype.card {j // deg j = d + 1} ≤ Fintype.card {i // deg'' i = d + 1} at hle; omega
  obtain ⟨p, hp0, hpeq⟩ := hstep (d + 1) c fun i hi ↦ hlift (deg'' i) (by omega) i rfl
  obtain ⟨qf, hqf, hηB, hη_hom, hη_ker⟩ := hη_of_ker (d + 1) c p hp0 (by rw [hpeq, hc]; simp)
  obtain ⟨ξ₀, hξ₀B', hη_X0⟩ := (restrictDeriv_eq_zero_iff_exists_X_zero_smul hH0 hηB).mp hη_ker
  let θ' := Function.update θ j₀.val ξ₀; let deg' := Function.update deg j₀.val d
  have hθ'd : ∀ j, θ' j ∈ logDerSubmodule B' ∧ IsHomogeneousDeriv (θ' j) (deg' j) := fun j ↦
    if hj : j = j₀.val then by
      subst hj; simp only [θ', deg', Function.update_self]
      exact ⟨hξ₀B', isHomogeneousDeriv_of_X_zero_smul hη_hom hη_X0⟩
    else by simp only [θ', deg', Function.update_of_ne hj]
            exact ⟨logDerSubmodule_antitone (Finset.erase_subset _ B) (hθd j).1, (hθd j).2⟩
  have hdet' : Associated (saitoMatrix θ').det (definingPoly B') :=
    associated_cancel_left (MvPolynomial.X_ne_zero (0 : Fin (n + 1))) <| by
      have h1 := det_saitoMatrix_updateCol_sum θ j₀.val qf
      have h3 := Matrix.det_updateCol_smul (saitoMatrix θ') j₀.val (X 0) (saitoMatrix θ' · j₀.val)
      rw [Matrix.updateCol_eq_self] at h3
      rw [hqf j₀, show saitoMatrix (Function.update θ j₀.val (∑ j, qf j • θ j)) =
          (saitoMatrix θ').updateCol j₀.val ((X 0 : Poly K (n + 1)) • (saitoMatrix θ' · j₀.val))
          from Matrix.ext fun r k ↦
            if hk : k = j₀.val then by subst hk; simp [θ', hη_X0, saitoMatrix_apply]
            else by simp [θ', hk, saitoMatrix_apply], h3] at h1
      rw [h1]; exact associated_C_mul_left hj₀_ne
        (hdet.trans (associated_definingPoly_X_zero_mul_erase hH0))
  refine ⟨(isFreeCoord_def _).mpr ⟨θ', deg', hθ'd, hdet'⟩, ?_⟩
  rw [coordExponents_eq_of_saito hθ'd hdet']; exact add_right_cancel (b := {d + 1}) <| by
    rw [multiset_map_update_add deg j₀.val (d + 1) d j₀.property,
      ← coordExponents_eq_of_saito hθd hdet, hE]; abel
private lemma isFreeCoord_restrictCoordZero_of_erase {n : ℕ}
    [DecidableEq (ℙ K (Dual K (Fin (n + 1) → K)))] {B : Arr K (n + 1)}
    (hH0 : projZeroHyperplane K n ∈ B) (hB : IsFreeCoord B)
    (hB' : IsFreeCoord (B.erase (projZeroHyperplane K n))) :
    IsFreeCoord (restrictCoordZero K B) ∧ ∃ d : ℕ,
      coordExponents B = coordExponents (restrictCoordZero K B) + {d + 1} ∧
      coordExponents (B.erase (projZeroHyperplane K n)) =
        coordExponents (restrictCoordZero K B) + {d} := by
  set B' := B.erase (projZeroHyperplane K n); set B'' := restrictCoordZero K B
  obtain ⟨θ, a, hθa, hdet⟩ := (isFreeCoord_def _).mp hB
  obtain ⟨ξ, b, hξb, hdet'⟩ := (isFreeCoord_def _).mp hB'
  have ⟨hspan, hli⟩ := (saito_criterion (fun j ↦ (hθa j).1)).mpr hdet
  have ⟨hspan', hli'⟩ := (saito_criterion (fun i ↦ (hξb i).1)).mpr hdet'
  choose Tfun hT_eq hT_zero _ using fun j ↦ homog_span_coeffs hξb hspan'
    (logDerSubmodule_antitone (Finset.erase_subset _ B) (hθa j).1) (hθa j).2
  choose Ufun hU_eq hU_zero hU_hom using fun i ↦ homog_span_coeffs hθa hspan
    (X_zero_smul_mem_logDerSubmodule (hξb i).1)
    (by simpa [add_comm] using isHomogeneousDeriv_smul (MvPolynomial.isHomogeneous_X K 0) (hξb i).2)
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly K (n + 1)) := Matrix.of fun i j ↦ Tfun j i
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly K (n + 1)) := Matrix.of fun j i ↦ Ufun i j
  have hTdet_assoc : Associated T.det (X (0 : Fin (n + 1)) : Poly K (n + 1)) :=
    associated_cancel_left (a := (saitoMatrix ξ).det) (fun h0 ↦ definingPoly_ne_zero B' <| by
      obtain ⟨u, hu⟩ := hdet'; rw [h0, zero_mul] at hu; exact hu.symm) <| by
      rw [← Matrix.det_mul, ← show saitoMatrix θ = saitoMatrix ξ * T from Matrix.ext fun r j ↦ by
        rw [saitoMatrix_apply, ← hT_eq j, deriv_sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, saitoMatrix_apply, mul_comm]]
      exact hdet.trans ((associated_definingPoly_X_zero_mul_erase hH0).trans
        (by rw [mul_comm]; exact hdet'.symm.mul_right (X (0 : Fin (n + 1)))))
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), ∀ j, T (π j) j ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; obtain ⟨u, hu⟩ := hTdet_assoc
    refine MvPolynomial.X_ne_zero (0 : Fin (n + 1)) (hu.symm.trans ?_)
    rw [Matrix.det_apply, Finset.sum_eq_zero fun π _ ↦ ?_, zero_mul]; obtain ⟨j, hj⟩ := hall π
    rw [Finset.prod_eq_zero (f := fun i ↦ T (π i) i) (Finset.mem_univ j) hj, smul_zero]
  have hble : ∀ j, b (π j) ≤ a j := fun j ↦ by_contra fun hlt ↦ hπ j (hT_zero j (π j) (by omega))
  have hsum_diff : ∑ j : Fin (n + 1), (a j - b (π j)) = 1 := by
    have := sum_deg_eq_card hθa hdet; have := sum_deg_eq_card hξb hdet'
    have : ∑ j, b (π j) = ∑ i, b i := Fintype.sum_equiv π _ _ fun _ ↦ rfl
    have : ∑ j, (a j - b (π j)) + ∑ j, b (π j) = ∑ j, a j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hble j)
    have : B'.card + 1 = B.card := Finset.card_erase_add_one hH0; omega
  obtain ⟨js, hjs_eq, hjs_ne⟩ :
      ∃ js : Fin (n + 1), a js = b (π js) + 1 ∧ ∀ j ≠ js, a j = b (π j) := by
    have ⟨js, hjs_pos⟩ : ∃ j, 0 < a j - b (π j) := by_contra fun h0 ↦ by
      push Not at h0
      have := Finset.sum_eq_zero (s := Finset.univ) (f := fun j ↦ a j - b (π j))
        fun j _ ↦ by have := h0 j; omega
      omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ a j - b (π j)) (Finset.mem_univ js)
    rw [hsum_diff] at hsplit; refine ⟨js, by have := hble js; omega, fun j hj ↦ ?_⟩
    have := Finset.single_le_sum (f := fun k ↦ a k - b (π k)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩); have := hble j; omega
  let d : ℕ := b (π js)
  have hmul_id : ∀ {P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (Poly K (n + 1))}
      {ζ : Fin (n + 1) → Der K (n + 1)}, LinearIndependent (Poly K (n + 1)) ζ →
      (∀ i, ∑ j, Q j i • ∑ l, P l j • ζ l = (X 0 : Poly K (n + 1)) • ζ i) →
      P * Q = (X (0 : Fin (n + 1)) : Poly K (n + 1)) • 1 :=
    fun {P Q ζ} hliζ hsum ↦ Matrix.ext fun k i ↦ by
    have h0 : ∑ l, ((P * Q) l i - if l = i then X 0 else 0) • ζ l = 0 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ sub_smul .., Finset.sum_sub_distrib,
        show ∑ l, (P * Q) l i • ζ l = (X 0 : Poly K (n + 1)) • ζ i by
          rw [← hsum i]; simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]]
      simp
    simpa [Matrix.smul_apply, Matrix.one_apply, sub_eq_zero] using
      Fintype.linearIndependent_iff.mp hliζ _ h0 k
  have hTU : T * U = (X (0 : Fin (n + 1)) : Poly K (n + 1)) • 1 :=
    hmul_id hli' fun i ↦ by simpa [T, U, hT_eq] using hU_eq i
  have hUT : U * T = (X (0 : Fin (n + 1)) : Poly K (n + 1)) • 1 := hmul_id hli fun j ↦ by
    simp_rw [U, T, Matrix.of_apply, hU_eq]; rw [← hT_eq j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm ..
  let S₁ := Finset.univ.filter fun i : Fin (n + 1) ↦ b i ≤ d
  let S₂ := Finset.univ.filter fun j : Fin (n + 1) ↦ a j ≤ d
  have hS12 : S₁.card = S₂.card + 1 := by
    have hbij : S₁.erase (π js) = S₂.image π := by
      ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, S₁, S₂]
      refine ⟨fun ⟨hne, hbi⟩ ↦ ⟨π.symm i, ?_, π.apply_symm_apply i⟩, fun ⟨j, haj, hji⟩ ↦ ?_⟩
      · rwa [hjs_ne (π.symm i) fun h ↦ hne (by rw [← h, π.apply_symm_apply]), π.apply_symm_apply]
      · subst hji; refine ⟨fun heq ↦ by have := π.injective heq; subst this; omega, ?_⟩
        rwa [← hjs_ne j fun h ↦ by subst h; omega]
    have hc := Finset.card_erase_add_one (show π js ∈ S₁ from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    rw [hbij, Finset.card_image_of_injective _ π.injective] at hc; exact hc.symm
  obtain ⟨i₀, j₀, hi₀_deg, hj₀_deg, hU_ne⟩ :
      ∃ i₀ j₀ : Fin (n + 1), b i₀ = d ∧ a j₀ = d + 1 ∧ U j₀ i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : ∑ i ∈ S₁, ∑ j ∈ S₂, T i j * U j i =
        S₁.card • (X (0 : Fin (n + 1)) : Poly K (n + 1)) := by
      rw [← Finset.sum_const]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← show ∑ j, T i j * U j i = X 0 by
        simpa [Matrix.mul_apply] using congrFun (congrFun hTU i) i]
      exact Finset.sum_subset (Finset.subset_univ S₂) fun j _ hj ↦ by
        have hbi := (Finset.mem_filter.mp hi).2; have haj : ¬ a j ≤ d := by simpa [S₂] using hj
        by_cases hgt : b i + 1 < a j
        · rw [show U j i = Ufun i j from rfl, hU_zero i j hgt, mul_zero]
        · rw [hall i j (by omega) (by omega), mul_zero]
    have h2 : ∑ i ∈ S₁, ∑ j ∈ S₂, T i j * U j i =
        S₂.card • (X (0 : Fin (n + 1)) : Poly K (n + 1)) := by
      rw [Finset.sum_comm, ← Finset.sum_const]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← show ∑ i, U j i * T i j = X 0 by
        simpa [Matrix.mul_apply] using congrFun (congrFun hUT j) j,
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact Finset.sum_subset (f := fun i ↦ U j i * T i j) (Finset.subset_univ S₁) fun i _ hi ↦ by
        have haj := (Finset.mem_filter.mp hj).2; have hbi : ¬ b i ≤ d := by simpa [S₁] using hi
        rw [show T i j = Tfun j i from rfl, hT_zero j i (by omega), mul_zero]
    have heq := h1.symm.trans h2; rw [hS12, add_nsmul, one_nsmul] at heq; simp at heq
  obtain ⟨u₀, hu₀⟩ := exists_C_of_isHomogeneous_zero (by
    simpa [hi₀_deg, hj₀_deg] using hU_hom i₀ j₀ (by omega))
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hU_ne (by change Ufun i₀ j₀ = 0; simp [hu₀, h])
  let θt := Function.update θ j₀ ((X (0 : Fin (n + 1)) : Poly K (n + 1)) • ξ i₀)
  have hθt_mem : ∀ j, θt j ∈ logDerSubmodule B := fun j ↦
    if hj : j = j₀ then by subst hj; simpa [θt] using X_zero_smul_mem_logDerSubmodule (hξb i₀).1
    else by simpa [θt, hj] using (hθa j).1
  have hθt_det : Associated (saitoMatrix θt).det (definingPoly B) := by
    have h1 := det_saitoMatrix_updateCol_sum θ j₀ (Ufun i₀); rw [hU_eq i₀, hu₀] at h1
    change Associated (saitoMatrix (Function.update θ j₀ _)).det (definingPoly B); rw [h1]
    exact associated_C_mul_left hu₀_ne hdet
  choose g hg using fun j ↦ X_zero_dvd_of_mem_logDerSubmodule hH0 (hθt_mem j)
  have hg_j0 : g j₀ = ξ i₀ (X 0) :=
    mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin (n + 1))) (by simpa [θt] using (hg j₀).symm)
  let M' := (saitoMatrix θt).updateRow 0 g
  have hM'_det : Associated M'.det (definingPoly B') :=
    associated_cancel_left (MvPolynomial.X_ne_zero (0 : Fin (n + 1))) <| by
      have h1 := Matrix.det_updateRow_smul M' 0 (X (0 : Fin (n + 1))) g
      rw [show M'.updateRow 0 ((X (0 : Fin (n + 1)) : Poly K (n + 1)) • g) = saitoMatrix θt from
        Matrix.ext fun i j ↦ Fin.cases (by simp [M', hg j]) (fun _ ↦ by simp [M']) i,
        show M'.updateRow 0 g = M' by simp [M']] at h1
      rw [← h1]; exact hθt_det.trans (associated_definingPoly_X_zero_mul_erase hH0)
  let ψ : Fin n → Der K n := fun k ↦ restrictDeriv (θ (j₀.succAbove k))
  let e_deg : Fin n → ℕ := fun k ↦ a (j₀.succAbove k)
  have hψ_mem : ∀ k, ψ k ∈ logDerSubmodule B'' ∧ IsHomogeneousDeriv (ψ k) (e_deg k) := fun k ↦
    ⟨restrictDeriv_mem_logDerSubmodule hH0 (hθa (j₀.succAbove k)).1,
      isHomogeneousDeriv_restrictDeriv (hθa (j₀.succAbove k)).2⟩
  have heval_M' : Associated (evalZeroAlgHom M'.det)
      (evalZeroAlgHom (ξ i₀ (X 0)) * (saitoMatrix ψ).det) := by
    let N := M'.map evalZeroAlgHom.toRingHom; change Associated (evalZeroAlgHom.toRingHom M'.det) _
    rw [(ringHom_map_det_eq evalZeroAlgHom.toRingHom M').symm, Matrix.det_succ_column N j₀,
      Fin.sum_univ_succ, Finset.sum_eq_zero fun _ _ ↦ by
        simp [N, M', θt, saitoMatrix_apply, map_mul], add_zero,
      show N 0 j₀ = evalZeroAlgHom (ξ i₀ (X 0)) by simp [N, M', hg_j0],
      show N.submatrix (0 : Fin (n + 1)).succAbove j₀.succAbove = saitoMatrix ψ from
        Matrix.ext fun _ k ↦ by simp [N, M', ψ, θt, j₀.succAbove_ne k, saitoMatrix_apply],
      mul_assoc, mul_comm ((-1 : Poly K n) ^ _)]
    exact associated_mul_unit_left _ _ ((isUnit_one.neg).pow _)
  obtain ⟨q, hq_ne, _, hQ'_eq, hq_dvd⟩ := exists_multiplicityQuot_dvd_evalZero_apply_X_zero B
  obtain ⟨r₁, hr₁⟩ := hq_dvd (ξ i₀) (hξb i₀).1
  obtain ⟨r₂, hr₂⟩ := definingPoly_dvd_det_saitoMatrix (fun k ↦ (hψ_mem k).1)
  have hψ_det : Associated (saitoMatrix ψ).det (definingPoly B'') := by
    have h1 : Associated (evalZeroAlgHom M'.det) (evalZeroAlgHom (definingPoly B')) :=
      hM'_det.map evalZeroAlgHom.toMonoidHom
    rw [hQ'_eq] at h1; obtain ⟨w, hw⟩ := heval_M'.symm.trans h1
    have hcancel : r₁ * r₂ * (w : Poly K n) = 1 :=
      mul_left_cancel₀ (mul_ne_zero hq_ne (definingPoly_ne_zero B'')) <| by
        calc (q * definingPoly B'') * (r₁ * r₂ * (w : Poly K n))
            = (q * r₁) * (definingPoly B'' * r₂) * (w : Poly K n) := by ring
          _ = (q * definingPoly B'') * 1 := by rw [← hr₁, ← hr₂, hw, mul_one]
    exact hr₂ ▸ (associated_mul_unit_right (definingPoly B'') r₂
      (isUnit_iff_exists_inv.mpr ⟨r₁ * (w : Poly K n), by rw [← hcancel]; ring⟩)).symm
  have ha_j0 : Finset.univ.val.map a = Finset.univ.val.map e_deg + {d + 1} := by
    rw [univ_val_eq_cons_map_succAbove j₀, Multiset.map_cons, Multiset.map_map, hj₀_deg,
      ← Multiset.singleton_add, add_comm]; rfl
  refine ⟨(isFreeCoord_def _).mpr ⟨ψ, e_deg, hψ_mem, hψ_det⟩, d, ?_, ?_⟩
  · rw [coordExponents_eq_of_saito hθa hdet, coordExponents_eq_of_saito hψ_mem hψ_det, ha_j0]
  · rw [coordExponents_eq_of_saito hξb hdet', coordExponents_eq_of_saito hψ_mem hψ_det]
    have ha_eq : a = Function.update (b ∘ π) js (d + 1) := funext fun j ↦
      if hj : j = js then by subst hj; simp [hjs_eq, d] else by simp [hj, hjs_ne j hj]
    have hup := multiset_map_update_add (b ∘ π) js d (d + 1) rfl; rw [← ha_eq, ha_j0] at hup
    rw [show Finset.univ.val.map b = Finset.univ.val.map (b ∘ π) by
      rw [← Multiset.map_map, show (Finset.univ : Finset (Fin (n + 1))).val.map π =
        Finset.univ.val by simp]]
    exact add_right_cancel (b := {d + 1}) (by rw [← hup]; abel)
end AdditionDeletionCoord

section AdditionDeletion
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
private lemma mapCentral_ofEq_restrictCentral {W : Type*} [AddCommGroup W] [Module K W]
    (B : Finset (ℙ K (Dual K W))) {H₁ H₂ : ℙ K (Dual K W)} (h : H₁ = H₂) :
    mapCentral (LinearEquiv.ofEq _ _ (congrArg hyperplane h))
      (restrictCentral B H₁) = restrictCentral B H₂ := by subst h; simp [LinearEquiv.ofEq_rfl]
section AddDelThms
variable [DecidableEq (ℙ K (Dual K V))]
private lemma adapted_triple (A : Finset (ℙ K (Dual K V))) {H : ℙ K (Dual K V)} (hH : H ∈ A)
    [DecidableEq (ℙ K (Dual K (Fin (finrank K (hyperplane H) + 1) → K)))] :
    ∃ e : V ≃ₗ[K] (Fin (finrank K (hyperplane H) + 1) → K),
      let B := mapCentral e A; let H₀ := projZeroHyperplane K (finrank K (hyperplane H))
      H₀ ∈ B ∧ (IsFreeCentral A ↔ IsFreeCoord B) ∧
      (IsFreeCentral (A.erase H) ↔ IsFreeCoord (B.erase H₀)) ∧
      (IsFreeCentral (restrictCentral A H) ↔ IsFreeCoord (restrictCoordZero K B)) ∧
      exponents A = coordExponents B ∧ exponents (A.erase H) = coordExponents (B.erase H₀) ∧
      exponents (restrictCentral A H) = coordExponents (restrictCoordZero K B) := by
  obtain ⟨e, he⟩ := exists_adaptedCoordEquiv H
  let e'' := (mapHyperplaneEquiv e H).trans ((LinearEquiv.ofEq _ _
    (congrArg hyperplane he)).trans (tailHyperplaneEquiv K _))
  have hres : mapCentral e'' (restrictCentral A H) = restrictCoordZero K (mapCentral e A) := by
    rw [restrictCoordZero_def]; simp only [e'', mapCentral_trans, ← restrictCentral_mapCentral,
      mapCentral_ofEq_restrictCentral _ he]
  exact ⟨e, (mem_mapCentral_iff_exists e).mpr ⟨H, hH, he⟩, isFreeCentral_iff_of_equiv e A,
    by rw [isFreeCentral_iff_of_equiv e (A.erase H), mapCentral_erase, he],
    by rw [isFreeCentral_iff_of_equiv e'' (restrictCentral A H), hres],
    exponents_eq_coordExponents e A,
    by rw [exponents_eq_coordExponents e (A.erase H), mapCentral_erase, he],
    by rw [exponents_eq_coordExponents e'' (restrictCentral A H), hres]⟩
private lemma addition_central {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    {E : Multiset ℕ} {d : ℕ} (hA' : IsFreeCentral (A.erase H))
    (hA'' : IsFreeCentral (restrictCentral A H)) (hE' : exponents (A.erase H) = E + {d})
    (hE'' : exponents (restrictCentral A H) = E) :
    IsFreeCentral A ∧ exponents A = E + {d + 1} := by
  let _ := Classical.decEq (ℙ K (Dual K (Fin (finrank K (hyperplane H) + 1) → K)))
  obtain ⟨_, h0, hF, hF', hF'', he, he', he''⟩ := adapted_triple A hH
  have h := isFreeCoord_of_erase_of_restrictCoordZero h0 (hF'.mp hA') (hF''.mp hA'')
    (he'.symm.trans hE') (he''.symm.trans hE''); exact ⟨hF.mpr h.1, he.trans h.2⟩
private lemma deletion_central {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    {E : Multiset ℕ} {d : ℕ} (hA : IsFreeCentral A) (hA'' : IsFreeCentral (restrictCentral A H))
    (hE : exponents A = E + {d + 1}) (hE'' : exponents (restrictCentral A H) = E) :
    IsFreeCentral (A.erase H) ∧ exponents (A.erase H) = E + {d} := by
  let _ := Classical.decEq (ℙ K (Dual K (Fin (finrank K (hyperplane H) + 1) → K)))
  obtain ⟨_, h0, hF, hF', hF'', he, he', he''⟩ := adapted_triple A hH
  have h := isFreeCoord_erase_of_restrictCoordZero h0 (hF.mp hA) (hF''.mp hA'')
    (he.symm.trans hE) (he''.symm.trans hE''); exact ⟨hF'.mpr h.1, he'.trans h.2⟩
/-- **Terao's Addition Theorem**: if `A.erase H` and `restrictCentral A H` are free with exponents
`E + {d}` and `E`, then `A` is free. -/
theorem isFreeCentral_of_erase_of_restrict {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {E : Multiset ℕ} {d : ℕ} (hA' : IsFreeCentral (A.erase H))
    (hA'' : IsFreeCentral (restrictCentral A H)) (hE' : exponents (A.erase H) = E + {d})
    (hE'' : exponents (restrictCentral A H) = E) : IsFreeCentral A :=
  (addition_central hH hA' hA'' hE' hE'').1
/-- Exponent formula under Terao's Addition Theorem: `exponents A = E + {d + 1}`. -/
theorem exponents_of_erase_of_restrict {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {E : Multiset ℕ} {d : ℕ} (hA' : IsFreeCentral (A.erase H))
    (hA'' : IsFreeCentral (restrictCentral A H)) (hE' : exponents (A.erase H) = E + {d})
    (hE'' : exponents (restrictCentral A H) = E) : exponents A = E + {d + 1} :=
  (addition_central hH hA' hA'' hE' hE'').2
/-- **Terao's Deletion Theorem**: if `A` and `restrictCentral A H` are free with exponents
`E + {d + 1}` and `E`, then `A.erase H` is free. -/
theorem isFreeCentral_erase_of_restrict {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {E : Multiset ℕ} {d : ℕ} (hA : IsFreeCentral A)
    (hA'' : IsFreeCentral (restrictCentral A H)) (hE : exponents A = E + {d + 1})
    (hE'' : exponents (restrictCentral A H) = E) : IsFreeCentral (A.erase H) :=
  (deletion_central hH hA hA'' hE hE'').1
/-- Exponent formula under Terao's Deletion Theorem: `exponents (A.erase H) = E + {d}`. -/
theorem exponents_erase_of_restrict {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {E : Multiset ℕ} {d : ℕ} (hA : IsFreeCentral A)
    (hA'' : IsFreeCentral (restrictCentral A H)) (hE : exponents A = E + {d + 1})
    (hE'' : exponents (restrictCentral A H) = E) : exponents (A.erase H) = E + {d} :=
  (deletion_central hH hA hA'' hE hE'').2
/-- **Terao's Restriction Theorem** with automatic exponent matching. -/
theorem exists_exponents_add_of_isFreeCentral_of_erase {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hA : IsFreeCentral A) (hA' : IsFreeCentral (A.erase H)) :
    IsFreeCentral (restrictCentral A H) ∧ ∃ d : ℕ,
      exponents A = exponents (restrictCentral A H) + {d + 1} ∧
      exponents (A.erase H) = exponents (restrictCentral A H) + {d} := by
  let _ := Classical.decEq (ℙ K (Dual K (Fin (finrank K (hyperplane H) + 1) → K)))
  obtain ⟨_, h0, hF, hF', hF'', he, he', he''⟩ := adapted_triple A hH
  obtain ⟨hres, d, hd1, hd2⟩ := isFreeCoord_restrictCoordZero_of_erase h0 (hF.mp hA) (hF'.mp hA')
  exact ⟨hF''.mpr hres, d, by rw [he, he'']; exact hd1, by rw [he', he'']; exact hd2⟩
/-- **Terao's Restriction Theorem**: if `A` and `A.erase H` are free, so is `A^H`. -/
theorem isFreeCentral_restrict_of_erase {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) (hA : IsFreeCentral A) (hA' : IsFreeCentral (A.erase H)) :
    IsFreeCentral (restrictCentral A H) :=
  (exists_exponents_add_of_isFreeCentral_of_erase hH hA hA').1
/-- Exponent formula under Terao's Restriction Theorem: `exponents (restrictCentral A H) = E`. -/
theorem exponents_restrict_of_erase {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {E : Multiset ℕ} {d : ℕ} (hA : IsFreeCentral A) (hA' : IsFreeCentral (A.erase H))
    (hE : exponents A = E + {d + 1}) (hE' : exponents (A.erase H) = E + {d}) :
    exponents (restrictCentral A H) = E := by
  obtain ⟨_, d', hd1, hd2⟩ := exists_exponents_add_of_isFreeCentral_of_erase hH hA hA'
  have h1 := hE.symm.trans hd1; have h2 := hE'.symm.trans hd2
  have hcmp : ({d + 1} : Multiset ℕ) + {d'} = ({d' + 1} : Multiset ℕ) + {d} :=
    add_left_cancel (a := E + exponents (restrictCentral A H)) (by
      calc E + exponents (restrictCentral A H) + ({d + 1} + {d'})
          = (E + {d + 1}) + (exponents (restrictCentral A H) + {d'}) := by abel
        _ = (exponents (restrictCentral A H) + {d' + 1}) + (E + {d}) := by rw [h1, h2]
        _ = E + exponents (restrictCentral A H) + ({d' + 1} + {d}) := by abel)
  have hmem : d' ∈ ({d' + 1, d} : Multiset ℕ) := by
    simpa [hcmp] using (by simp : d' ∈ ({d + 1} : Multiset ℕ) + {d'})
  rcases (by simpa using hmem : d' = d' + 1 ∨ d' = d) with h | rfl
  · omega
  · exact (add_right_cancel h2).symm
/-- If `A` and `A.erase H` are free, `exponents (restrictCentral A H) ≤ exponents (A.erase H)`. -/
theorem exponents_restrictCentral_le_erase {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) (hA : IsFreeCentral A) (hA' : IsFreeCentral (A.erase H)) :
    exponents (restrictCentral A H) ≤ exponents (A.erase H) :=
  let ⟨_, _, _, hd2⟩ := exists_exponents_add_of_isFreeCentral_of_erase hH hA hA'
  hd2 ▸ Multiset.le_add_right _ _
/-- If `A` and `A.erase H` are free, `exponents (restrictCentral A H) ≤ exponents A`. -/
theorem exponents_restrictCentral_le {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) (hA : IsFreeCentral A) (hA' : IsFreeCentral (A.erase H)) :
    exponents (restrictCentral A H) ≤ exponents A :=
  let ⟨_, _, hd1, _⟩ := exists_exponents_add_of_isFreeCentral_of_erase hH hA hA'
  hd1 ▸ Multiset.le_add_right _ _
/-! ### 3. Rank-3 freeness obstruction -/
/-- Rank-3 freeness obstruction: if `A.erase H` is free with exponents `{1, a, b}` and
`restrictCentral A H` has exponents `{1, c}` with `c ∉ {a, b}`, then `A` is not free. -/
theorem not_isFreeCentral_of_exponents_eq_three {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {a b c : ℕ} (hA' : IsFreeCentral (A.erase H))
    (hE' : exponents (A.erase H) = {1, a, b}) (hE'' : exponents (restrictCentral A H) = {1, c})
    (hca : c ≠ a) (hcb : c ≠ b) : ¬ IsFreeCentral A := fun hA ↦ by
  have hle := exponents_restrictCentral_le_erase hH hA hA'; rw [hE', hE''] at hle
  have hmem := Multiset.mem_of_le ((Multiset.cons_le_cons_iff 1).mp hle) (by simp : c ∈ {c})
  rcases (by simpa using hmem : c = a ∨ c = b) with rfl | rfl <;> contradiction
/-- Cardinality form of the rank-3 freeness obstruction in a `3`-dimensional space `V`. -/
theorem not_isFreeCentral_of_finrank_three_card_restrict (hdim : finrank K V = 3)
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A) {a b : ℕ}
    (hA' : IsFreeCentral (A.erase H)) (hE' : exponents (A.erase H) = {1, a, b})
    (hne : (restrictCentral A H).Nonempty) (ha : (restrictCentral A H).card ≠ a + 1)
    (hb : (restrictCentral A H).card ≠ b + 1) : ¬ IsFreeCentral A := by
  have hdimH : finrank K (hyperplane H) = 2 := by have := finrank_eq_hyperplane_add_one H; omega
  have hpos := Finset.card_pos.mpr hne; exact not_isFreeCentral_of_exponents_eq_three hH hA' hE'
    (exponents_of_finrank_eq_two hdimH hne) (by omega) (by omega)
end AddDelThms
end AdditionDeletion

/-! ### 4. Inductive freeness and Terao's theorem for supersolvable arrangements -/
section InductiveFreeness
/-- Inductive freeness: the smallest class of central arrangements containing `∅` and closed
under adding `H` when `A \ {H}` and `restrictCentral A H` are inductively free with
`exponents (restrictCentral A H) ≤ exponents (A \ {H})`. -/
inductive IsInductivelyFree {K : Type u} [Field K] :
    ∀ {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V],
      Finset (ℙ K (Dual K V)) → Prop
  | empty {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V] :
      IsInductivelyFree (∅ : Finset (ℙ K (Dual K V)))
  | step {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
      {A A' : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
      (hH : H ∈ A) (hA' : ∀ J, J ∈ A' ↔ J ∈ A ∧ J ≠ H)
      (hIF' : IsInductivelyFree A') (hIF'' : IsInductivelyFree (restrictCentral A H))
      (hE : exponents (restrictCentral A H) ≤ exponents A') : IsInductivelyFree A

section BasicIF
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
/-- Constructive `erase` introduction rule for `IsInductivelyFree`. -/
theorem IsInductivelyFree.of_erase [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    (hIF' : IsInductivelyFree (A.erase H)) (hIF'' : IsInductivelyFree (restrictCentral A H))
    (hE : exponents (restrictCentral A H) ≤ exponents (A.erase H)) : IsInductivelyFree A :=
  .step hH (fun _ ↦ by simp [and_comm]) hIF' hIF'' hE
/-- Constructive `insert` introduction rule for `IsInductivelyFree`. -/
theorem IsInductivelyFree.of_insert [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∉ A)
    (hIF' : IsInductivelyFree A) (hIF'' : IsInductivelyFree (restrictCentral (insert H A) H))
    (hE : exponents (restrictCentral (insert H A) H) ≤ exponents A) :
    IsInductivelyFree (insert H A) :=
  .step (Finset.mem_insert_self H A) (fun J ↦ by
    simp only [Finset.mem_insert]
    exact ⟨fun hJ ↦ ⟨Or.inr hJ, fun h ↦ hH (h ▸ hJ)⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩)
    hIF' hIF'' hE
/-- Recursive characterization of `IsInductivelyFree`. -/
theorem isInductivelyFree_iff [DecidableEq (ℙ K (Dual K V))] (A : Finset (ℙ K (Dual K V))) :
    IsInductivelyFree A ↔ A = ∅ ∨ ∃ H ∈ A, IsInductivelyFree (A.erase H) ∧
      IsInductivelyFree (restrictCentral A H) ∧
      exponents (restrictCentral A H) ≤ exponents (A.erase H) :=
  ⟨fun h ↦ by cases h with
    | empty => exact Or.inl rfl
    | step hH hA' hIF' hIF'' hE =>
      have hEq : _ = A.erase _ := Finset.ext fun J ↦ by rw [hA', Finset.mem_erase, and_comm]
      exact Or.inr ⟨_, hH, hEq ▸ hIF', hIF'', hEq ▸ hE⟩,
    fun h ↦ h.elim (fun h0 ↦ h0 ▸ .empty) fun ⟨_, hH, hIF', hIF'', hE⟩ ↦
      .of_erase hH hIF' hIF'' hE⟩
/-- Every inductively free central arrangement is free (by Terao's Addition Theorem). -/
theorem IsInductivelyFree.isFreeCentral {A : Finset (ℙ K (Dual K V))} (h : IsInductivelyFree A) :
    IsFreeCentral A := by
  induction h with
  | empty => exact isFreeCentral_empty
  | @step V _ _ _ A A' H hH hA' _ _ hE ih' ih'' =>
    let _ := Classical.decEq (ℙ K (Dual K V))
    have hEq : A' = A.erase H := Finset.ext fun J ↦ by rw [hA', Finset.mem_erase, and_comm]
    subst hEq; obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp (show
      (exponents (A.erase H) - exponents (restrictCentral A H)).card = 1 by
        rw [Multiset.card_sub hE, ih'.card_exponents, ih''.card_exponents]
        have := finrank_eq_hyperplane_add_one H; omega)
    exact isFreeCentral_of_erase_of_restrict hH ih' ih''
      (by rw [← hd, add_comm, Multiset.sub_add_cancel hE]) rfl
end BasicIF

section ProdIF
variable {K : Type u} [Field K]
section MapIF
variable {V : Type v} {W : Type w} [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]
private lemma isInductivelyFree_mapCentral (e : V ≃ₗ[K] W) {A : Finset (ℙ K (Dual K V))}
    (h : IsInductivelyFree A) : IsInductivelyFree (mapCentral e A) := by
  induction h generalizing W with
  | empty => rw [mapCentral_empty]; exact .empty
  | @step V _ _ _ A A' H hH hA' _ _ hE ih' ih'' =>
    refine .step ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩) (fun J ↦ ?_) (ih' e)
      (by rw [restrictCentral_mapCentral]; exact ih'' (mapHyperplaneEquiv e H))
      (by rw [restrictCentral_mapCentral, exponents_mapCentral, exponents_mapCentral]; exact hE)
    rw [mem_mapCentral_iff_exists, mem_mapCentral_iff_exists]
    exact ⟨fun ⟨L, hL, hLJ⟩ ↦ ⟨⟨L, ((hA' L).mp hL).1, hLJ⟩,
        fun h ↦ ((hA' L).mp hL).2 ((mapDual e).injective (hLJ.trans h))⟩,
      fun ⟨⟨L, hL, hLJ⟩, hne⟩ ↦ ⟨L, (hA' L).mpr ⟨hL, fun h ↦ hne (hLJ.symm.trans (h ▸ rfl))⟩, hLJ⟩⟩
/-- Inductive freeness is invariant under linear equivalence. -/
theorem isInductivelyFree_mapCentral_iff (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    IsInductivelyFree (mapCentral e A) ↔ IsInductivelyFree A :=
  ⟨fun h ↦ by simpa [mapCentral_symm_mapCentral] using isInductivelyFree_mapCentral e.symm h,
    isInductivelyFree_mapCentral e⟩
end MapIF
section ProdEmpty
variable {V₁ : Type v₁} {V₂ : Type v₂} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂]
private lemma mem_prodCentral_empty_iff (A₁ : Finset (ℙ K (Dual K V₁)))
    (J : ℙ K (Dual K (V₁ × V₂))) :
    J ∈ prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂))) ↔ ∃ J₁ ∈ A₁, inlDual J₁ = J := by
  simp [mem_prodCentral_iff]
private def inlHyperplaneEquiv (H : ℙ K (Dual K V₁)) :
    ↥(hyperplane (inlDual (V₂ := V₂) H)) ≃ₗ[K] ↥(hyperplane H) × V₂ where
  toFun v := (⟨v.val.1, by simpa [hyperplane_inlDual] using v.property⟩, v.val.2)
  invFun p := ⟨(p.1.val, p.2), by simp [hyperplane_inlDual]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
private lemma mapCentral_inlHyperplaneEquiv (A : Finset (ℙ K (Dual K V₁))) (H : ℙ K (Dual K V₁)) :
    mapCentral (inlHyperplaneEquiv (V₂ := V₂) H)
      (restrictCentral (prodCentral A (∅ : Finset (ℙ K (Dual K V₂)))) (inlDual H)) =
      prodCentral (restrictCentral A H) ∅ := by
  have hhyp : ∀ {J₁ : ℙ K (Dual K V₁)} (hne₁ : J₁ ≠ H) (hne : inlDual (V₂ := V₂) J₁ ≠ inlDual H),
      mapDual (inlHyperplaneEquiv (V₂ := V₂) H) (restrictPoint hne) =
        inlDual (restrictPoint hne₁) := fun hne₁ hne ↦ hyperplane_injective <| by
    ext p; simp only [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_restrictPoint,
      Submodule.mem_comap, Submodule.coe_subtype, hyperplane_inlDual, Submodule.mem_prod,
      Submodule.mem_top, and_true]; rfl
  ext K'; rw [mem_mapCentral_iff_exists, mem_prodCentral_empty_iff]; constructor
  · rintro ⟨L, hL, rfl⟩; obtain ⟨J, hJ, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    obtain ⟨J₁, hJ₁, rfl⟩ := (mem_prodCentral_empty_iff A J).mp hJ
    have hne₁ : J₁ ≠ H := fun h ↦ hne (h ▸ rfl)
    exact ⟨restrictPoint hne₁, mem_restrictCentral_iff.mpr ⟨J₁, hJ₁, hne₁, rfl⟩,
      (hhyp hne₁ hne).symm⟩
  · rintro ⟨K₁, hK₁, rfl⟩; obtain ⟨J₁, hJ₁, hne₁, rfl⟩ := mem_restrictCentral_iff.mp hK₁
    have hne : inlDual (V₂ := V₂) J₁ ≠ inlDual H := fun h ↦ hne₁ (inlDual_injective h)
    exact ⟨restrictPoint hne, mem_restrictCentral_iff.mpr
      ⟨inlDual J₁, (mem_prodCentral_empty_iff A _).mpr ⟨J₁, hJ₁, rfl⟩, hne, rfl⟩, hhyp hne₁ hne⟩
end ProdEmpty
private lemma isInductivelyFree_of_mapCentral_eq_prodCentral_empty
    {V : Type (max v₁ v₂)} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {B : Finset (ℙ K (Dual K V))} (hB : IsInductivelyFree B) :
    ∀ {V₁ : Type v₁} {V₂ : Type v₂} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
      [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] (e : V ≃ₗ[K] V₁ × V₂)
      (A₁ : Finset (ℙ K (Dual K V₁))), mapCentral e B = prodCentral A₁ ∅ →
      IsInductivelyFree A₁ := by
  induction hB with
  | empty =>
    intro V₁ V₂ _ _ _ _ _ _ e A₁ hEq; suffices A₁ = ∅ by rw [this]; exact .empty
    exact Finset.eq_empty_iff_forall_notMem.mpr fun H₁ hH₁ ↦ by
      have : inlDual (V₂ := V₂) H₁ ∈ mapCentral e (∅ : Finset _) :=
        hEq.symm ▸ (mem_prodCentral_empty_iff A₁ _).mpr ⟨H₁, hH₁, rfl⟩; simp at this
  | @step V _ _ _ B B' H hH hB' _ _ hE ih' ih'' =>
    intro V₁ V₂ _ _ _ _ _ _ e A₁ hEq; let _ := Classical.decEq (ℙ K (Dual K V₁))
    obtain ⟨H₁, hH₁, heH⟩ := (mem_prodCentral_empty_iff A₁ _).mp
      (hEq ▸ (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
    have hB'eq : mapCentral e B' = prodCentral (A₁.erase H₁) (∅ : Finset (ℙ K (Dual K V₂))) := by
      ext J; rw [mem_mapCentral_iff_exists, mem_prodCentral_empty_iff]; constructor
      · rintro ⟨L, hL, rfl⟩; obtain ⟨J₁, hJ₁, hLJ⟩ := (mem_prodCentral_empty_iff A₁ _).mp
          (hEq ▸ (mem_mapCentral_iff_exists e).mpr ⟨L, ((hB' L).mp hL).1, rfl⟩)
        exact ⟨J₁, Finset.mem_erase.mpr ⟨fun h ↦ ((hB' L).mp hL).2
          ((mapDual e).injective (hLJ.symm.trans (h ▸ heH))), hJ₁⟩, hLJ⟩
      · rintro ⟨J₁, hJ₁, rfl⟩; obtain ⟨L, hLB, hLJ⟩ := (mem_mapCentral_iff_exists e).mp
          (hEq.symm ▸ (mem_prodCentral_empty_iff A₁ _).mpr ⟨J₁, (Finset.mem_erase.mp hJ₁).2, rfl⟩)
        exact ⟨L, (hB' L).mpr ⟨hLB, fun h ↦ (Finset.mem_erase.mp hJ₁).1
          (inlDual_injective (hLJ.symm.trans (h ▸ heH.symm)))⟩, hLJ⟩
    let eH : ↥(hyperplane H) ≃ₗ[K] ↥(hyperplane H₁) × V₂ := (mapHyperplaneEquiv e H).trans
      ((LinearEquiv.ofEq _ _ (congrArg hyperplane heH.symm)).trans
        (inlHyperplaneEquiv H₁))
    have hres : mapCentral eH (restrictCentral B H) = prodCentral (restrictCentral A₁ H₁) ∅ := by
      simp only [eH, mapCentral_trans, ← restrictCentral_mapCentral,
        mapCentral_ofEq_restrictCentral _ heH.symm, hEq, mapCentral_inlHyperplaneEquiv]
    have hIF1' := ih' e (A₁.erase H₁) hB'eq; have hIF1'' := ih'' eH (restrictCentral A₁ H₁) hres
    refine .of_erase hH₁ hIF1' hIF1''
      ((add_le_add_iff_right (exponents (∅ : Finset (ℙ K (Dual K V₂))))).mp ?_)
    rw [← exponents_prodCentral hIF1''.isFreeCentral (isFreeCentral_empty (V := V₂)), ← hres,
      exponents_mapCentral, ← exponents_prodCentral hIF1'.isFreeCentral isFreeCentral_empty,
      ← hB'eq, exponents_mapCentral]; exact hE
/-- Taking a product with an empty arrangement preserves and reflects inductive freeness. -/
theorem isInductivelyFree_prodCentral_empty_iff {V₁ : Type v₁} {V₂ : Type v₂}
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] (A₁ : Finset (ℙ K (Dual K V₁))) :
    IsInductivelyFree (prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂)))) ↔ IsInductivelyFree A₁ := by
  refine ⟨fun h ↦ isInductivelyFree_of_mapCentral_eq_prodCentral_empty h (LinearEquiv.refl K _) A₁
    (mapCentral_refl _), fun h ↦ ?_⟩
  induction h with
  | @empty V _ _ _ =>
    rw [show prodCentral (∅ : Finset (ℙ K (Dual K V))) (∅ : Finset (ℙ K (Dual K V₂))) = ∅ by
      ext; simp [mem_prodCentral_iff]]; exact .empty
  | @step V _ _ _ A A' H hH hA' hIF' hIF'' hE ih' ih'' =>
    refine .step ((mem_prodCentral_empty_iff A _).mpr ⟨H, hH, rfl⟩) (fun J ↦ ?_) ih'
      ((isInductivelyFree_mapCentral_iff (inlHyperplaneEquiv (V₂ := V₂) H) _).mp
        (by rw [mapCentral_inlHyperplaneEquiv]; exact ih'')) ?_
    · rw [mem_prodCentral_empty_iff, mem_prodCentral_empty_iff]
      exact ⟨fun ⟨L, hL, hLJ⟩ ↦ ⟨⟨L, ((hA' L).mp hL).1, hLJ⟩,
          fun h ↦ ((hA' L).mp hL).2 (inlDual_injective (hLJ.trans h))⟩, fun ⟨⟨L, hL, hLJ⟩, hne⟩ ↦
          ⟨L, (hA' L).mpr ⟨hL, fun h ↦ hne (hLJ.symm.trans (h ▸ rfl))⟩, hLJ⟩⟩
    · rw [← exponents_mapCentral (inlHyperplaneEquiv (V₂ := V₂) H), mapCentral_inlHyperplaneEquiv,
        exponents_prodCentral hIF''.isFreeCentral isFreeCentral_empty,
        exponents_prodCentral hIF'.isFreeCentral isFreeCentral_empty]; exact add_le_add hE le_rfl
/-- Inductive freeness is invariant under essentialization. -/
theorem isInductivelyFree_essentialize_iff {V : Type v} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (A : Finset (ℙ K (Dual K V))) :
    IsInductivelyFree (essentialize A) ↔ IsInductivelyFree A := by
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_essentialize A
  rw [← isInductivelyFree_mapCentral_iff e A, he, isInductivelyFree_prodCentral_empty_iff]
end ProdIF
section SupersolvableFreeness
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
omit [Module.Finite K V] in
private lemma exists_equiv_prod_restrict_of_not_center_le [DecidableEq (ℙ K (Dual K V))]
    (A₀ : Finset (ℙ K (Dual K V))) {H : ℙ K (Dual K V)} (hnot : ¬ center A₀ ≤ hyperplane H) :
    ∃ e : V ≃ₗ[K] ↥(hyperplane H) × K,
      mapCentral e A₀ = prodCentral (restrictCentral (insert H A₀) H) ∅ := by
  have ⟨v₀, hv₀c, hv₀H⟩ : ∃ v₀ ∈ center A₀, v₀ ∉ hyperplane H := by
    by_contra h; push Not at h; exact hnot h
  have hrep0 : H.rep v₀ ≠ 0 := mt mem_hyperplane_iff_rep.mpr hv₀H
  let e : V ≃ₗ[K] ↥(hyperplane H) × K :=
    { toFun := fun v ↦ (⟨v - (H.rep v / H.rep v₀) • v₀, by
        rw [mem_hyperplane_iff_rep, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hrep0, sub_self]⟩, H.rep v / H.rep v₀)
      invFun := fun p ↦ p.1.val + p.2 • v₀
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [add_div, add_smul]; abel))
        (by simp [add_div])
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [mul_div_assoc, mul_smul, smul_sub]))
        (by simp [mul_div_assoc])
      left_inv := fun _ ↦ by simp
      right_inv := fun p ↦
        have hp : H.rep p.1.val = 0 := mem_hyperplane_iff_rep.mp p.1.property
        Prod.ext (Subtype.ext (by simp [hp, mul_div_cancel_right₀ _ hrep0]))
          (by simp [hp, mul_div_cancel_right₀ _ hrep0]) }
  have hhyp : ∀ {J : ℙ K (Dual K V)} (hJ : J ∈ A₀) (hne : J ≠ H),
      mapDual e J = inlDual (restrictPoint hne) := fun {J} hJ hne ↦
    hyperplane_injective <| by
      ext p; simp only [hyperplane_inlDual, hyperplane_mapDual, Submodule.mem_map_equiv,
        hyperplane_restrictPoint, Submodule.mem_prod, Submodule.mem_top, and_true,
        Submodule.mem_comap, Submodule.coe_subtype]
      have hvJ := Submodule.smul_mem (hyperplane J) p.2 (center_le_hyperplane hJ hv₀c)
      change p.1.val + p.2 • v₀ ∈ hyperplane J ↔ p.1.val ∈ hyperplane J
      exact ⟨fun h ↦ by simpa using (hyperplane J).sub_mem h hvJ,
        fun h ↦ (hyperplane J).add_mem h hvJ⟩
  refine ⟨e, ?_⟩; ext K'; rw [mem_mapCentral_iff_exists, mem_prodCentral_empty_iff]; constructor
  · rintro ⟨J, hJ, rfl⟩; have hne : J ≠ H := fun h ↦ hv₀H (h ▸ center_le_hyperplane hJ hv₀c)
    exact ⟨restrictPoint hne, mem_restrictCentral_iff.mpr
      ⟨J, Finset.mem_insert_of_mem hJ, hne, rfl⟩, (hhyp hJ hne).symm⟩
  · rintro ⟨L, hL, rfl⟩; obtain ⟨J, hJins, hne, rfl⟩ := mem_restrictCentral_iff.mp hL
    have hJ : J ∈ A₀ := (Finset.mem_insert.mp hJins).resolve_left hne; exact ⟨J, hJ, hhyp hJ hne⟩
private lemma isInductivelyFree_and_exponents_of_filtration {r : ℕ}
    {A : Finset (ℙ K (Dual K V))} {F : Fin (r + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsSupersolvableFiltration A F) : IsInductivelyFree A ∧
      exponents A = Multiset.replicate (finrank K (center A)) 0 + filtrationExponents F := by
  classical induction r generalizing A with
  | zero =>
    obtain ⟨hF0, hFlast, _, _, _⟩ := (isSupersolvableFiltration_def A F).mp hF
    have hA0 : A = ∅ := hFlast.symm.trans hF0; subst hA0; refine ⟨.empty, ?_⟩
    rw [exponents_empty, center_empty, finrank_top, filtrationExponents_def]; simp
  | succ k ih =>
    obtain ⟨_, hFlast, _, hFrank, hFmod⟩ := (isSupersolvableFiltration_def A F).mp hF
    set A₀ := F (Fin.last k).castSucc; set S := A \ A₀; obtain ⟨hIF0, hE0⟩ := ih hF.pred
    have hdim0 : finrank K (center A₀) = finrank K (center A) + 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank (center A₀)
      have h2 := Submodule.finrank_quotient_add_finrank (center A)
      have : finrank K (V ⧸ center A₀) = k := by rw [← rank_def]; exact hFrank _
      have : finrank K (V ⧸ center A) = k + 1 := by rw [← rank_def, ← hF.rank_eq]
      omega
    set E₀ := Multiset.replicate (finrank K (center A)) 0 +
      filtrationExponents (fun i : Fin (k + 1) ↦ F i.castSucc)
    have hE0' : exponents A₀ = E₀ + {0} := by
      rw [hE0, hdim0, Multiset.replicate_succ, ← Multiset.singleton_add]; dsimp only [E₀]; abel
    have hres_base : ∀ H ∈ S, IsInductivelyFree (restrictCentral (insert H A₀) H) ∧
        exponents (restrictCentral (insert H A₀) H) = E₀ := fun H hH ↦ by
      obtain ⟨e, he⟩ := exists_equiv_prod_restrict_of_not_center_le A₀ fun hle ↦
        (Finset.mem_sdiff.mp hH).2 <| by
          rw [show A₀ = localize A (center A₀) from hF.localize_center_eq (Fin.last k).castSucc,
            mem_localize_iff]; exact ⟨(Finset.mem_sdiff.mp hH).1, hle⟩
      have hIF : IsInductivelyFree (restrictCentral (insert H A₀) H) :=
        (isInductivelyFree_prodCentral_empty_iff _).mp
          (he ▸ (isInductivelyFree_mapCentral_iff e A₀).mpr hIF0)
      refine ⟨hIF, add_right_cancel (b := {0}) ?_⟩
      have hprod := exponents_prodCentral hIF.isFreeCentral (isFreeCentral_empty (K := K) (V := K))
      rw [← he, exponents_mapCentral, hE0', exponents_empty, Module.finrank_self,
        Multiset.replicate_one] at hprod; exact hprod.symm
    have hres_eq : ∀ T ⊆ S, ∀ H ∈ S, H ∉ T →
        restrictCentral (insert H (A₀ ∪ T)) H = restrictCentral (insert H A₀) H := by
      intro T hT H hH _; ext K'; rw [mem_restrictCentral_iff, mem_restrictCentral_iff]; constructor
      · rintro ⟨J, hJins, hne, rfl⟩
        rcases Finset.mem_union.mp ((Finset.mem_insert.mp hJins).resolve_left hne) with hJA₀ | hJT
        · exact ⟨J, Finset.mem_insert_of_mem hJA₀, hne, rfl⟩
        · obtain ⟨H₃, hH₃, hle₃⟩ := hFmod (Fin.last k) H
            (hFlast.symm ▸ (Finset.mem_sdiff.mp hH).1) J
            (hFlast.symm ▸ (Finset.mem_sdiff.mp (hT hJT)).1)
            (Finset.mem_sdiff.mp hH).2 (Finset.mem_sdiff.mp (hT hJT)).2 hne.symm
          exact ⟨H₃, Finset.mem_insert_of_mem hH₃, fun h ↦ (Finset.mem_sdiff.mp hH).2 (h ▸ hH₃),
            (eq_of_le_hyperplane fun w hw ↦ by
              rw [hyperplane_restrictPoint, Submodule.mem_comap, Submodule.coe_subtype] at hw ⊢
              exact hle₃ ⟨w.property, hw⟩).symm⟩
      · rintro ⟨J, hJins, hne, rfl⟩; exact ⟨J, Finset.mem_insert_of_mem (Finset.mem_union_left T
          ((Finset.mem_insert.mp hJins).resolve_left hne)), hne, rfl⟩
    have hstepT : ∀ T ⊆ S, IsInductivelyFree (A₀ ∪ T) ∧ exponents (A₀ ∪ T) = E₀ + {T.card} := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; exact ⟨by simpa using hIF0, by simp [hE0']⟩
      | insert H T hHT ihT =>
        intro hsub; have hH := hsub (Finset.mem_insert_self H T)
        have hT := (Finset.subset_insert H T).trans hsub
        obtain ⟨hIFT, hET⟩ := ihT hT; obtain ⟨hIFH, hEH⟩ := hres_base H hH
        have hHnot : H ∉ A₀ ∪ T := by simp [(Finset.mem_sdiff.mp hH).2, hHT]
        have hresH := hres_eq T hT H hH hHT
        rw [Finset.union_insert, Finset.card_insert_of_notMem hHT]
        refine ⟨.of_insert hHnot hIFT (hresH ▸ hIFH)
          (by rw [hresH, hEH, hET]; exact Multiset.le_add_right _ _),
          exponents_of_erase_of_restrict (Finset.mem_insert_self H _)
            (by rw [Finset.erase_insert hHnot]; exact hIFT.isFreeCentral)
            (hresH ▸ hIFH.isFreeCentral) (by rw [Finset.erase_insert hHnot, hET])
            (by rw [hresH, hEH])⟩
    obtain ⟨hIFA, hEA⟩ := hstepT S Finset.Subset.rfl
    have hfilt : filtrationExponents F =
        filtrationExponents (fun i : Fin (k + 1) ↦ F i.castSucc) + {S.card} := by
      rw [filtrationExponents_def, filtrationExponents_def,
        univ_val_eq_cons_map_succAbove (Fin.last k), Fin.succAbove_last, Multiset.map_cons,
        Multiset.map_map, ← Multiset.singleton_add, add_comm]
      exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun i _ ↦ by
        change (F i.castSucc.succ \ F i.castSucc.castSucc).card = _
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]) (by simp [S, A₀, hFlast])
    rw [Finset.union_sdiff_of_subset (hF.subset _)] at hIFA hEA
    exact ⟨hIFA, by rw [hEA, hfilt]; dsimp only [E₀]; abel⟩
/-- Every arrangement admitting a supersolvable filtration is inductively free. -/
theorem IsSupersolvableFiltration.isInductivelyFree {r : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (r + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    IsInductivelyFree A := (isInductivelyFree_and_exponents_of_filtration hF).1
/-- Every arrangement admitting a supersolvable filtration is free. -/
theorem IsSupersolvableFiltration.isFreeCentral {r : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (r + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    IsFreeCentral A := hF.isInductivelyFree.isFreeCentral
/-- Exponent formula for central arrangements admitting a supersolvable filtration. -/
theorem IsSupersolvableFiltration.exponents_eq {r : ℕ} {A : Finset (ℙ K (Dual K V))}
    {F : Fin (r + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F) :
    exponents A = Multiset.replicate (finrank K (center A)) 0 + filtrationExponents F :=
  (isInductivelyFree_and_exponents_of_filtration hF).2
/-- Every supersolvable central arrangement over any field `K` is inductively free. -/
theorem IsSupersolvable.isInductivelyFree {A : Finset (ℙ K (Dual K V))}
    (h : IsSupersolvable A) : IsInductivelyFree A :=
  ((isSupersolvable_iff_exists_isSupersolvableFiltration A).mp h).choose_spec.isInductivelyFree
/-- Every supersolvable central arrangement over any field `K` is free. -/
theorem IsSupersolvable.isFreeCentral {A : Finset (ℙ K (Dual K V))} (h : IsSupersolvable A) :
    IsFreeCentral A := h.isInductivelyFree.isFreeCentral
end SupersolvableFreeness
end InductiveFreeness

/-! ### 5. Positive and negative witnesses -/
section Witnesses
variable (K : Type*) [Field K]
/-- Positive witness: the braid arrangement `braidCentral K ℓ` is inductively free for all `ℓ`. -/
theorem isInductivelyFree_braidCentral (ℓ : ℕ) : IsInductivelyFree (braidCentral K ℓ) :=
  (isSupersolvable_braidCentral K ℓ).isInductivelyFree
/-- The braid arrangement `braidCentral K ℓ` is free for every `ℓ` and every field `K`. -/
theorem isFreeCentral_braidCentral (ℓ : ℕ) : IsFreeCentral (braidCentral K ℓ) :=
  (isInductivelyFree_braidCentral K ℓ).isFreeCentral
/-- Explicit exponents of `braidCentral K (n + 1)`: `{0, 1, 2, ..., n}`. -/
theorem exponents_braidCentral (n : ℕ) :
    exponents (braidCentral K (n + 1)) = {0} + Finset.univ.val.map fun k : Fin n ↦ k.val + 1 := by
  classical
  have hF := isSupersolvableFiltration_braidFiltration K n
  have hc : finrank K (center (braidCentral K (n + 1))) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (center (braidCentral K (n + 1)))
    rw [← rank_def, ← hF.rank_eq, Module.finrank_pi, Fintype.card_fin] at h; omega
  rw [hF.exponents_eq, hc, Multiset.replicate_one, filtrationExponents_def]
  congr 1; exact Multiset.map_congr rfl fun k _ ↦ card_sdiff_braidFiltration K n k
/-- Concrete rank-`2` witness: `exponents (braidCentral K 3) = {0, 1, 2}`. -/
theorem exponents_braidCentral_three : exponents (braidCentral K 3) = {0, 1, 2} := by
  rw [exponents_braidCentral K 2, show (Finset.univ : Finset (Fin 2)).val =
    (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 by decide]; simp [Multiset.singleton_add, Multiset.cons_swap]
/-- Negative witness: `genericFourPlanesCentral K` is not inductively free over any field `K`. -/
theorem not_isInductivelyFree_genericFourPlanesCentral :
    ¬ IsInductivelyFree (genericFourPlanesCentral K) := fun h ↦
  not_isFreeCentral_genericFourPlanesCentral K h.isFreeCentral
end Witnesses
end HyperplaneArrangement
