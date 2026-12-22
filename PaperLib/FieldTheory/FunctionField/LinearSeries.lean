module

public import PaperLib.FieldTheory.FunctionField.Gonality
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-!
# Basepoint-Free Linear Series, Smooth Ternary Forms, and Plane-Curve Projections

Basepoint theory for complete linear systems `|D|` on algebraic function fields `F / k`,
together with smooth projective ternary plane forms, their `GL(3, k)` invariance, and
characteristic-free gonality upper bounds via linear projection from a point of multiplicity `r`.

## Main declarations

* `TauCeti.Divisor.IsBasepoint`, `TauCeti.Divisor.IsBasepointFree`,
  `TauCeti.Divisor.isBasepointFree_of_two_mul_genus_le_degree`,
  `TauCeti.gonality_le_degree_sub_of_isBasepoint`,
  `TauCeti.Divisor.isBasepointFree_of_degree_eq_gonality`,
  `TauCeti.Divisor.exists_le_isBasepointFree_and_riemannRochSpace_eq`,
  `TauCeti.Divisor.IsRiemannRochDivisor.isBasepointFree`.
* `MvPolynomial.IsSmoothTernaryForm`, `MvPolynomial.IsSmoothTernaryForm.linearSubst`,
  `MvPolynomial.IsHomogeneous.orderAt_smul`,
  `MvPolynomial.IsHomogeneous.orderAt_dehomogenize_div`.
* `TauCeti.gonality_le_totalDegree_sub_orderAt`,
  `TauCeti.gonality_le_totalDegree_sub_one_of_eval_eq_zero`,
  `TauCeti.gonality_le_degree_sub_orderAt_of_homogeneous`,
  `TauCeti.gonality_le_degree_sub_one_of_homogeneous`.
* Concrete examples: `TauCeti.Divisor.isBasepointFree_zero_zmod_two`,
  `TauCeti.Divisor.not_isBasepointFree_neg_ofPoint_infty_zmod_two`,
  `MvPolynomial.isSmoothTernaryForm_fermatCubic_zmod_two`,
  `MvPolynomial.not_isSmoothTernaryForm_cuspidalCubic_rat`.
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

/-! ### Basepoints and basepoint-free linear systems -/

namespace TauCeti

open AlgebraicGeometry

section Basepoints

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- A place `P` is a *basepoint* of the complete linear system `|D|` if every section of `L(D)`
already lies in `L(D - P)`, i.e., `L(D - P) = L(D)`. -/
def IsBasepoint (D : Divisor k F) (P : Place k F) : Prop :=
  riemannRochSpace (D - WeilDivisor.ofPoint P) = riemannRochSpace D

/-- Definitional characterization of `Divisor.IsBasepoint`. -/
theorem isBasepoint_iff {D : Divisor k F} {P : Place k F} :
    D.IsBasepoint P ↔ riemannRochSpace (D - WeilDivisor.ofPoint P) = riemannRochSpace D :=
  Iff.rfl

/-- `P` is a basepoint of `|D|` iff every section of `L(D)` lies in `L(D - P)`. -/
theorem isBasepoint_iff_forall_mem {D : Divisor k F} {P : Place k F} :
    D.IsBasepoint P ↔
      ∀ f ∈ riemannRochSpace D, f ∈ riemannRochSpace (D - WeilDivisor.ofPoint P) := by
  rw [isBasepoint_iff]
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint P) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
  exact ⟨fun h f hf ↦ h.symm ▸ hf, fun h ↦ le_antisymm hle h⟩

/-- In a function field `F / k`, `P` is a basepoint of `|D|` iff `ℓ(D - P) = ℓ(D)`. -/
theorem isBasepoint_iff_dim_eq (hF : IsFunctionField k F) {D : Divisor k F} {P : Place k F} :
    D.IsBasepoint P ↔ (D - WeilDivisor.ofPoint P).dim = D.dim := by
  let _ := finiteDimensional_riemannRochSpace hF D
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint P) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
  rw [isBasepoint_iff, Divisor.dim_def, Divisor.dim_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Submodule.eq_of_le_of_finrank_eq hle h⟩

/-- In a function field `F / k`, `P` is not a basepoint of `|D|` iff `ℓ(D - P) < ℓ(D)`. -/
theorem not_isBasepoint_iff_dim_lt (hF : IsFunctionField k F) {D : Divisor k F} {P : Place k F} :
    ¬ D.IsBasepoint P ↔ (D - WeilDivisor.ofPoint P).dim < D.dim := by
  rw [isBasepoint_iff_dim_eq hF]
  have hle : (D - WeilDivisor.ofPoint P).dim ≤ D.dim :=
    dim_mono hF (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
  omega

/-- `P` is not a basepoint of `|D|` iff some nonzero section `f ∈ L(D)` attains the exact order
`P.ord f = -D.coeff P`. -/
theorem not_isBasepoint_iff_exists_ord_eq_neg_coeff {D : Divisor k F} {P : Place k F} :
    ¬ D.IsBasepoint P ↔ ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P := by
  rw [isBasepoint_iff_forall_mem]
  push Not
  refine ⟨fun ⟨f, hfD, hfsub⟩ ↦ ?_, fun ⟨f, hfD, hf0, hord⟩ ↦ ⟨f, hfD, fun hfsub ↦ ?_⟩⟩
  · have hf0 : f ≠ 0 := fun h ↦ hfsub (h ▸ Submodule.zero_mem _)
    exact ⟨f, hfD, hf0, ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfD hfsub⟩
  · have hbound := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfsub P
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hbound
    omega

/-- Being a basepoint depends only on the linear equivalence class of the divisor. -/
theorem isBasepoint_iff_of_linearlyEquivalent (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) (P : Place k F) :
    D.IsBasepoint P ↔ E.IsBasepoint P := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  have hsub : (Place.orderSystem hF).LinearlyEquivalent
      (D - WeilDivisor.ofPoint P) (E - WeilDivisor.ofPoint P) :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by rw [hz]; abel⟩
  rw [isBasepoint_iff_dim_eq hF, isBasepoint_iff_dim_eq hF,
    dim_eq_of_linearlyEquivalent hF h, dim_eq_of_linearlyEquivalent hF hsub]

/-- A divisor `D` is *basepoint-free* if its complete linear system `|D|` has no basepoints. -/
def IsBasepointFree (D : Divisor k F) : Prop :=
  ∀ P : Place k F, ¬ D.IsBasepoint P

/-- Definitional characterization of `Divisor.IsBasepointFree`. -/
@[grind =]
theorem isBasepointFree_iff {D : Divisor k F} :
    D.IsBasepointFree ↔ ∀ P : Place k F, ¬ D.IsBasepoint P :=
  Iff.rfl

/-- Being basepoint-free depends only on the linear equivalence class of the divisor. -/
theorem isBasepointFree_iff_of_linearlyEquivalent (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) :
    D.IsBasepointFree ↔ E.IsBasepointFree :=
  forall_congr' fun P ↦ not_congr (isBasepoint_iff_of_linearlyEquivalent hF h P)

/-- The zero divisor is basepoint-free: the constant section `1 ∈ L(0)` vanishes nowhere. -/
theorem isBasepointFree_zero : (0 : Divisor k F).IsBasepointFree := fun P ↦ by
  rw [not_isBasepoint_iff_exists_ord_eq_neg_coeff]
  exact ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl, one_ne_zero, by simp⟩

/-- **High-degree basepoint-freeness**: over an exact constant field, every divisor `D` with
`2 * g ≤ deg D` is basepoint-free (combining high-degree Riemann--Roch with Clifford's theorem
to handle places of arbitrary degree). -/
theorem isBasepointFree_of_two_mul_genus_le_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : 2 * (genus k F : ℤ) ≤ D.degree) : D.IsBasepointFree := by
  have hdimD :=
    dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex (D := D) (by omega)
  intro P
  rw [not_isBasepoint_iff_dim_lt hF]
  have hPdeg : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hdegSub : (D - WeilDivisor.ofPoint P).degree = D.degree - P.degree := by
    rw [degree_sub, degree_ofPoint]
  by_cases hhigh : 2 * (genus k F : ℤ) - 1 ≤ (D - WeilDivisor.ofPoint P).degree
  · have hdimSub :=
      dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
    omega
  · by_cases hneg : (D - WeilDivisor.ofPoint P).degree < 0
    · have hdimSub : (D - WeilDivisor.ofPoint P).dim = 0 := dim_eq_zero_of_degree_neg hF hneg
      omega
    · have hcliff := two_mul_dim_le_degree_add_two hF hex
        (D := D - WeilDivisor.ofPoint P) (by omega) (by omega)
      omega

/-- **Basepoint removal**: every divisor `D` with `1 ≤ ℓ(D)` dominates a basepoint-free divisor
`D' ≤ D` having the same Riemann--Roch space `L(D') = L(D)`. -/
theorem exists_le_isBasepointFree_and_riemannRochSpace_eq (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 1 ≤ D.dim) :
    ∃ D' : Divisor k F, D' ≤ D ∧ D'.IsBasepointFree ∧
      riemannRochSpace D' = riemannRochSpace D := by
  classical
  have hDne : riemannRochSpace D ≠ ⊥ := (one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp hD
  have hdeg_nonneg : ∀ E : Divisor k F, riemannRochSpace E = riemannRochSpace D → 0 ≤ E.degree := by
    intro E hE
    by_contra hneg
    exact hDne (hE ▸ riemannRochSpace_eq_bot_of_degree_neg hF (lt_of_not_ge hneg))
  let p : ℕ → Prop := fun n ↦
    ∃ E : Divisor k F, E ≤ D ∧ riemannRochSpace E = riemannRochSpace D ∧ E.degree = n
  have hp : ∃ n, p n :=
    ⟨D.degree.toNat, D, le_rfl, rfl, (Int.toNat_of_nonneg (hdeg_nonneg D rfl)).symm⟩
  let n := Nat.find hp
  obtain ⟨D', hD'le, hD'sp, hD'deg⟩ := Nat.find_spec hp
  refine ⟨D', hD'le, fun P hP ↦ ?_, hD'sp⟩
  have hsubsp : riemannRochSpace (D' - WeilDivisor.ofPoint P) = riemannRochSpace D :=
    (isBasepoint_iff.mp hP).trans hD'sp
  have hsub_nonneg : 0 ≤ (D' - WeilDivisor.ofPoint P).degree := hdeg_nonneg _ hsubsp
  let m := (D' - WeilDivisor.ofPoint P).degree.toNat
  have hmdeg : (D' - WeilDivisor.ofPoint P).degree = m :=
    (Int.toNat_of_nonneg hsub_nonneg).symm
  have hnm : n ≤ m := Nat.find_min' hp
    ⟨D' - WeilDivisor.ofPoint P, (sub_le_self D' (WeilDivisor.ofPoint_nonneg P)).trans hD'le,
      hsubsp, hmdeg⟩
  have hPdeg : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hlt : (m : ℤ) < n := by
    rw [← hmdeg, degree_sub, degree_ofPoint, hD'deg]
    omega
  omega

/-- **Canonical linear systems are basepoint-free in positive genus**: for every function field
of genus `g ≥ 1` with exact constant field, every Riemann--Roch (canonical) divisor is
basepoint-free (including at places of arbitrary residue degree). -/
theorem IsRiemannRochDivisor.isBasepointFree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {W : Divisor k F} {g₀ : ℕ}
    (hW : W.IsRiemannRochDivisor g₀) (hg : 1 ≤ g₀) : W.IsBasepointFree := by
  have hg_eq : g₀ = genus k F := hW.genus_eq hF hex
  have hdegW : W.degree = 2 * (g₀ : ℤ) - 2 := hW.degree_eq hF hex
  have hdimW : W.dim = g₀ := hW.dim_eq hF hex
  intro P
  rw [not_isBasepoint_iff_dim_lt hF]
  have hPdeg : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  by_cases hhigh : 2 * (g₀ : ℤ) - 1 ≤ P.degree
  · have hneg : (W - WeilDivisor.ofPoint P).degree < 0 := by
      rw [degree_sub, degree_ofPoint, hdegW]
      omega
    have hdim0 : (W - WeilDivisor.ofPoint P).dim = 0 := dim_eq_zero_of_degree_neg hF hneg
    omega
  · have hcliff := two_mul_dim_le_degree_add_two hF hex
      (D := WeilDivisor.ofPoint P) (by rw [degree_ofPoint]; omega)
      (by rw [degree_ofPoint, ← hg_eq]; omega)
    have hRR := isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
    rw [degree_ofPoint] at hcliff hRR
    omega

end Divisor

/-- **Gonality drop at a basepoint**: if `2 ≤ ℓ(D)` and `P` is a basepoint of `|D|`, then
`γ(F / k) ≤ deg(D) - deg(P)`. -/
theorem gonality_le_degree_sub_of_isBasepoint (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hdim : 2 ≤ D.dim)
    {P : Place k F} (hP : D.IsBasepoint P) :
    (gonality k F : ℤ) ≤ D.degree - P.degree := by
  have hdimSub : 2 ≤ (D - WeilDivisor.ofPoint P).dim := by
    rwa [(Divisor.isBasepoint_iff_dim_eq hF).mp hP]
  have hdegPos : 1 ≤ (D - WeilDivisor.ofPoint P).degree :=
    one_le_degree_of_two_le_dim hF hex hdimSub
  have hgon := (gonality_le_iff_exists_divisor hF hex
    (d := (D - WeilDivisor.ofPoint P).degree.toNat) (by omega)).mpr
      ⟨D - WeilDivisor.ofPoint P, by omega, hdimSub⟩
  have hdegSub : (D - WeilDivisor.ofPoint P).degree = D.degree - P.degree := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint]
  omega

/-- **Minimal gonality pencils are basepoint-free**: over an exact constant field, every divisor
`D` with `deg(D) = γ(F / k)` and `2 ≤ ℓ(D)` is basepoint-free. -/
theorem Divisor.isBasepointFree_of_degree_eq_gonality (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hdeg : D.degree = gonality k F) (hdim : 2 ≤ D.dim) : D.IsBasepointFree := fun P hP ↦ by
  have hle := gonality_le_degree_sub_of_isBasepoint hF hex hdim hP
  have hPdeg : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  omega

end Basepoints

end TauCeti

/-! ### Smooth ternary forms, `GL(3, k)` invariance, and homogeneous `orderAt` -/

namespace MvPolynomial

section SmoothTernaryForm

variable {k : Type*} [Field k]

/-- A ternary polynomial `G ∈ k[X₀, X₁, X₂]` is a *smooth ternary form* of degree `d` if `G` is
homogeneous of degree `d` and at every nonzero zero `b ∈ (AlgebraicClosure k)³` of `G`, at least
one partial derivative `∂G/∂Xⱼ(b)` is nonzero. -/
def IsSmoothTernaryForm (d : ℕ) (G : MvPolynomial (Fin 3) k) : Prop :=
  G.IsHomogeneous d ∧
    ∀ b : Fin 3 → AlgebraicClosure k, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0

/-- Definitional characterization of `MvPolynomial.IsSmoothTernaryForm`. -/
@[grind =]
theorem isSmoothTernaryForm_iff {d : ℕ} {G : MvPolynomial (Fin 3) k} :
    IsSmoothTernaryForm d G ↔
      G.IsHomogeneous d ∧
        ∀ b : Fin 3 → AlgebraicClosure k, b ≠ 0 → aeval b G = 0 →
          ∃ j, aeval b (pderiv j G) ≠ 0 :=
  Iff.rfl

/-- A smooth ternary form of degree `d` is homogeneous of degree `d`. -/
theorem IsSmoothTernaryForm.isHomogeneous {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : IsSmoothTernaryForm d G) : G.IsHomogeneous d :=
  hG.1

/-- At every nonzero point of `G = 0` over `AlgebraicClosure k`, some partial derivative of a
smooth ternary form is nonzero. -/
theorem IsSmoothTernaryForm.exists_aeval_pderiv_ne_zero {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : IsSmoothTernaryForm d G) {b : Fin 3 → AlgebraicClosure k} (hb : b ≠ 0)
    (hGb : aeval b G = 0) : ∃ j, aeval b (pderiv j G) ≠ 0 :=
  hG.2 b hb hGb

/-- Scaling a smooth ternary form by a nonzero constant preserves smoothness. -/
theorem IsSmoothTernaryForm.smul {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : IsSmoothTernaryForm d G) {c : k} (hc : c ≠ 0) :
    IsSmoothTernaryForm d (C c * G) := by
  refine ⟨by simpa using (isHomogeneous_C (Fin 3) c).mul hG.1, fun b hb hcb ↦ ?_⟩
  rw [map_mul, aeval_C, mul_eq_zero, map_eq_zero, or_iff_right hc] at hcb
  obtain ⟨j, hj⟩ := hG.2 b hb hcb
  exact ⟨j, by rw [pderiv_C_mul, map_mul, aeval_C]; exact mul_ne_zero ((map_ne_zero _).mpr hc) hj⟩

/-- Permuting variables preserves smoothness of a ternary form. -/
theorem IsSmoothTernaryForm.rename {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : IsSmoothTernaryForm d G) (σ : Equiv.Perm (Fin 3)) :
    IsSmoothTernaryForm d (MvPolynomial.rename σ G) := by
  refine ⟨hG.1.rename_isHomogeneous, fun b hb hGb ↦ ?_⟩
  rw [aeval_rename] at hGb
  obtain ⟨j, hj⟩ := hG.2 (b ∘ σ) (fun h0 ↦ hb (_root_.funext fun l ↦ by
    simpa using congrFun h0 (σ.symm l))) hGb
  exact ⟨σ j, by rwa [pderiv_rename σ.injective, aeval_rename]⟩

/-- **`GL(3, k)`-invariance of smooth ternary forms**: every invertible linear change of
variables `g ∈ GL(3, k)` preserves `IsSmoothTernaryForm d`. -/
theorem IsSmoothTernaryForm.linearSubst {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : IsSmoothTernaryForm d G) (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    IsSmoothTernaryForm d (MvPolynomial.linearSubst (g : Matrix (Fin 3) (Fin 3) k) G) :=
  ⟨hG.1.linearSubst (g : Matrix (Fin 3) (Fin 3) k), fun _ hb hpb ↦
    exists_aeval_pderiv_linearSubst_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g) hG.2 hb hpb⟩

/-- An invertible linear change of variables `g ∈ GL(3, k)` preserves smoothness in both
directions. -/
@[simp]
theorem isSmoothTernaryForm_linearSubst_iff {d : ℕ} {G : MvPolynomial (Fin 3) k}
    (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    IsSmoothTernaryForm d (MvPolynomial.linearSubst (g : Matrix (Fin 3) (Fin 3) k) G) ↔
      IsSmoothTernaryForm d G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linearSubst g⟩
  have hinv := h.linearSubst g⁻¹
  rw [← linearSubst_mul_apply, show (g : Matrix (Fin 3) (Fin 3) k) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) = 1 from by
        simp,
    linearSubst_one, AlgHom.id_apply] at hinv
  exact hinv

end SmoothTernaryForm

section HomogeneousOrderAt

variable {k : Type*} [Field k]

/-- Scaling the point by a nonzero scalar `c ∈ kˣ` leaves the order of vanishing of a homogeneous
polynomial unchanged. -/
theorem IsHomogeneous.orderAt_smul {σ : Type*} {d : ℕ} {G : MvPolynomial σ k}
    (hG : G.IsHomogeneous d) {c : k} (hc : c ≠ 0) (p : σ → k) :
    G.orderAt (c • p) = G.orderAt p := by
  have hres : rescale (fun _ : σ ↦ c) (taylor (c • p) G) = C (c ^ d) * taylor p G := by
    have hcomp : (rescale (fun _ : σ ↦ c)).comp (taylor (c • p)) =
        MvPolynomial.aeval (c • fun i ↦ X i + C (p i)) := by
      refine algHom_ext fun i ↦ ?_
      simp [Algebra.smul_def, mul_add]
    rw [← AlgHom.comp_apply, hcomp, hG.aeval_smul, smul_eq_C_mul, taylor_apply]
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_orderAt_iff, le_orderAt_iff]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  have hcoeff := congrArg (fun q : MvPolynomial σ k ↦ q.coeff m) hres
  rw [coeff_rescale, coeff_C_mul] at hcoeff
  have hprod : (m.prod fun _ e ↦ c ^ e) = c ^ m.degree := by
    rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
  rw [hprod] at hcoeff
  constructor
  · intro h
    rw [h, mul_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left (pow_ne_zero d hc)
  · intro h
    rw [h, mul_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero m.degree hc)

/-- **Chart-independence of order of vanishing for homogeneous polynomials**: for a homogeneous
polynomial `G ∈ k[X₀, …, Xₙ]` of degree `d` and a point `p` with `p i ≠ 0`, the affine order of
vanishing of `dehomogenize i G` at `(p_j / p_i)_{j ≠ i}` equals `G.orderAt p` in any
characteristic. -/
theorem IsHomogeneous.orderAt_dehomogenize_div {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) k}
    (hG : G.IsHomogeneous d) (i : Fin (n + 1)) {p : Fin (n + 1) → k} (hpi : p i ≠ 0) :
    (TauCeti.dehomogenize i G).orderAt (fun j ↦ p (i.succAbove j) / p i) = G.orderAt p := by
  set a : Fin n → k := fun j ↦ p (i.succAbove j) / p i
  have hpa : i.insertNth 1 a = (p i)⁻¹ • p := Fin.insertNth_one_div_eq_inv_smul i p hpi
  rw [← hG.orderAt_smul (inv_ne_zero hpi) p, ← hpa]
  refine le_antisymm ?_ ?_
  · -- Upper bound via homogenizing `taylor a (dehomogenize i G)` and a shear preserving order.
    set φ : MvPolynomial (Fin n) k := TauCeti.dehomogenize i G
    set ψ : MvPolynomial (Fin n) k := taylor a φ
    have hψdeg : ψ.totalDegree ≤ d :=
      (totalDegree_taylor_le a φ).trans ((TauCeti.totalDegree_dehomogenize_le i G).trans
        hG.totalDegree_le)
    let H : MvPolynomial (Fin (n + 1)) k :=
      ∑ j ∈ Finset.range (d + 1), rename i.succAbove (homogeneousComponent j ψ) * X i ^ (d - j)
    have hHhom : H.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun j hj ↦ by
      have := (homogeneousComponent_isHomogeneous j ψ).rename_isHomogeneous
        (f := i.succAbove) |>.mul (isHomogeneous_X_pow i (d - j))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at this
    have hHdehom : TauCeti.dehomogenize i H = ψ := by
      simp only [H, map_sum, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
        one_pow, mul_one, TauCeti.dehomogenize_rename_succAbove]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hψdeg)),
        sum_homogeneousComponent]
      intro j _ hj
      exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)
    -- The shear `X_{i.succAbove j} ↦ X_{i.succAbove j} + a_j X_i`, `X_i ↦ X_i`.
    let fShear : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k :=
      i.insertNth (X i) fun j ↦ X (i.succAbove j) + C (a j) * X i
    let fInv : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k :=
      i.insertNth (X i) fun j ↦ X (i.succAbove j) - C (a j) * X i
    have hShearHom : (MvPolynomial.aeval fShear G).IsHomogeneous d := by
      rw [← one_mul d]
      refine hG.aeval _ fun l ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) l
      · simpa [fShear] using isHomogeneous_X k i
      · simp only [fShear, Fin.insertNth_apply_succAbove]
        exact (isHomogeneous_X k _).add (isHomogeneous_C_mul_X (a j) i)
    have hShearDehom : TauCeti.dehomogenize i (MvPolynomial.aeval fShear G) = ψ := by
      have hc : (TauCeti.dehomogenize i).comp (MvPolynomial.aeval fShear) =
          (taylor a).comp (TauCeti.dehomogenize i) := by
        refine algHom_ext fun l ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) l
        · simp [fShear]
        · simp [fShear]
      exact AlgHom.congr_fun hc G
    have hShearEq : MvPolynomial.aeval fShear G = H :=
      TauCeti.dehomogenize_injOn i d hShearHom hHhom (hShearDehom.trans hHdehom.symm)
    -- Apply `taylor (Pi.single i 1)` and undo the shear with `MvPolynomial.aeval fInv`.
    have hTaylorId : MvPolynomial.aeval fInv (taylor (Pi.single i 1)
        (MvPolynomial.aeval fShear G)) = taylor (i.insertNth 1 a) G := by
      have hc : ((MvPolynomial.aeval fInv).comp (taylor (Pi.single i 1))).comp
          (MvPolynomial.aeval fShear) = taylor (i.insertNth 1 a) := by
        refine algHom_ext fun l ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) l
        · simp [fShear, fInv]
        · simp only [AlgHom.comp_apply, aeval_X, fShear, Fin.insertNth_apply_succAbove, map_add,
            map_mul, taylor_X, algHom_C, Pi.single_eq_same, Pi.single_eq_of_ne (i.succAbove_ne j),
            C_0, add_zero, fInv, algebraMap_eq, Fin.insertNth_apply_same, map_one]
          ring
      exact AlgHom.congr_fun hc G
    have hInvConst : ∀ l, constantCoeff (fInv l) = 0 := fun l ↦
      Fin.succAboveCases i (by simp [fInv]) (fun j ↦ by simp [fInv]) l
    have hle1 : (taylor (Pi.single i 1) H : MvPowerSeries (Fin (n + 1)) k).order ≤
        G.orderAt (i.insertNth 1 a) := by
      rw [orderAt_def, ← hTaylorId, hShearEq]
      exact order_coe_le_order_coe_aeval hInvConst _
    refine le_trans ?_ hle1
    -- Every summand of `taylor (Pi.single i 1) H` has power-series order at least `φ.orderAt a`.
    rw [show taylor (Pi.single i 1) H = ∑ j ∈ Finset.range (d + 1),
        rename i.succAbove (homogeneousComponent j ψ) * (X i + 1) ^ (d - j) by
      simp only [H, map_sum, map_mul, map_pow, taylor_X, Pi.single_eq_same, C_1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [taylor_rename]
      have hcomp0 : (Pi.single i (1 : k)) ∘ i.succAbove = 0 := _root_.funext fun l ↦ by
        simp
      rw [hcomp0, taylor_zero]]
    rw [← coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_induction _ (fun q : MvPowerSeries (Fin (n + 1)) k ↦ φ.orderAt a ≤ q.order)
      (fun _ _ hf hg ↦ (le_min hf hg).trans (MvPowerSeries.min_order_le_add ..)) (by simp)
      fun j _ ↦ ?_
    by_cases hj : (j : ℕ∞) < φ.orderAt a
    · have hzero : homogeneousComponent j ψ = 0 := by
        ext m
        rw [coeff_homogeneousComponent, show (0 : MvPolynomial (Fin n) k).coeff m = 0 from rfl]
        split_ifs with hm
        · exact (le_orderAt_iff.mp le_rfl) m (hm.symm ▸ hj)
        · rfl
      simp [hzero]
    · push Not at hj
      rw [map_mul, coeToMvPowerSeries.ringHom_apply, coeToMvPowerSeries.ringHom_apply]
      refine hj.trans (le_trans ?_ (le_self_add.trans (MvPowerSeries.le_order_mul ..)))
      rw [MvPowerSeries.le_order_iff]
      intro m hm
      rw [coeff_coe]
      exact (homogeneousComponent_isHomogeneous j ψ).rename_isHomogeneous.coeff_eq_zero
        (by exact_mod_cast hm.ne)
  · -- Lower bound via `orderAt_le_orderAt_aeval` for `dehomogenize i`.
    have hdehom : TauCeti.dehomogenize i G =
        MvPolynomial.aeval (i.insertNth (α := fun _ ↦ MvPolynomial (Fin n) k) 1 X) G :=
      AlgHom.congr_fun (algHom_ext fun l ↦ by simp) G
    have hpt : (fun l : Fin (n + 1) ↦
        eval a (i.insertNth (α := fun _ ↦ MvPolynomial (Fin n) k) 1 X l)) = i.insertNth 1 a := by
      ext l
      refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp
    rw [hdehom]
    simpa only [hpt] using
      orderAt_le_orderAt_aeval (i.insertNth (α := fun _ ↦ MvPolynomial (Fin n) k) 1 X) a G

end HomogeneousOrderAt

end MvPolynomial

/-! ### Characteristic-free plane-curve projections and gonality bounds -/

namespace TauCeti

section PlaneProjection

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If `F = k(x)` is generated by a single element in a function field `F / k`, then `x` is
transcendental over `k` and `gonality k F ≤ 1`. -/
private theorem gonality_le_one_of_adjoin_simple_eq_top (hF : IsFunctionField k F) {x : F}
    (hx : k⟮x⟯ = ⊤) : gonality k F ≤ 1 := by
  have htr : Transcendental k x := fun halg ↦ by
    obtain ⟨z, hz⟩ := hF.exists_transcendental
    have hle : k⟮x⟯ ≤ algebraicClosure k F :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff.mpr halg))
    exact hz (mem_algebraicClosure_iff.mp (hle (hx ▸ IntermediateField.mem_top)))
  have hle := gonality_le_finrank_adjoin htr
  rw [hx, IntermediateField.finrank_top] at hle
  exact hle

/-- **Affine projection from a point of multiplicity `r` (clamped-free form)**: in a function field
`F / k` with exact constant field `k` generated by `x, y` satisfying a nonzero relation
`φ(x, y) = 0`, for every `(a, b) ∈ k²` one has `γ(F / k) ≤ max 1 (deg(φ) - ord_{(a, b)}(φ))`.

The proof shifts to `(x', y') = (x - a, y - b)` via `MvPolynomial.taylor ![a, b] φ`, factors out
`(x')^r`, and evaluates along the slope `t = y' / x'` without dividing by any integer, so it is
completely characteristic-free. -/
theorem gonality_le_max_one_totalDegree_sub_orderAt (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {φ : MvPolynomial (Fin 2) k} (hφ : φ ≠ 0) (hφxy : MvPolynomial.aeval ![x, y] φ = 0)
    (a b : k) :
    gonality k F ≤ max 1 (φ.totalDegree - (φ.orderAt ![a, b]).toNat) := by
  classical
  set d := φ.totalDegree
  set r := (φ.orderAt ![a, b]).toNat
  have hord_ne_top : φ.orderAt ![a, b] ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hφ
  have hr_eq : (r : ℕ∞) = φ.orderAt ![a, b] := ENat.natCast_toNat hord_ne_top
  have hr_le_d : r ≤ d := by
    exact_mod_cast hr_eq ▸ MvPolynomial.orderAt_le_totalDegree hφ ![a, b]
  set ψ : MvPolynomial (Fin 2) k := MvPolynomial.taylor ![a, b] φ with hψ_def
  have hψ0 : ψ ≠ 0 := MvPolynomial.taylor_eq_zero.not.mpr hφ
  have hψdeg : ψ.totalDegree = d := MvPolynomial.totalDegree_taylor ![a, b] φ
  have hψ_ge : ∀ s ∈ ψ.support, r ≤ s 0 + s 1 := fun s hs ↦ by
    by_contra hlt
    have hdeg : (s.degree : ℕ∞) < φ.orderAt ![a, b] := by
      rw [← hr_eq, Finsupp.degree_eq_sum, Fin.sum_univ_two]
      exact_mod_cast Nat.lt_of_not_ge hlt
    exact (MvPolynomial.mem_support_iff.mp hs) (MvPolynomial.le_orderAt_iff.mp le_rfl s hdeg)
  set x' : F := x - algebraMap k F a
  set y' : F := y - algebraMap k F b
  have hx'y' : k⟮x', y'⟯ = ⊤ := by
    refine top_le_iff.mp (hxy ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    rintro z (hz | hz)
    · rw [hz, show x = x' + algebraMap k F a by ring]
      exact add_mem (IntermediateField.mem_adjoin_pair_left k x' y')
        (IntermediateField.algebraMap_mem _ a)
    · rw [hz, show y = y' + algebraMap k F b by ring]
      exact add_mem (IntermediateField.mem_adjoin_pair_right k x' y')
        (IntermediateField.algebraMap_mem _ b)
  have hψxy : MvPolynomial.aeval ![x', y'] ψ = 0 := by
    rw [hψ_def, MvPolynomial.taylor_apply, MvPolynomial.comp_aeval_apply]
    have hv : (fun i : Fin 2 ↦ MvPolynomial.aeval ![x', y']
        (MvPolynomial.X i + MvPolynomial.C (![a, b] i))) = ![x, y] := by
      ext i
      fin_cases i <;> simp [x', y']
    rw [hv, hφxy]
  by_cases hx'0 : x' = 0
  · have hy'_top : k⟮y'⟯ = ⊤ := by
      refine top_le_iff.mp (hx'y' ▸ IntermediateField.adjoin_le_iff.mpr ?_)
      rintro z (hz | hz)
      · rw [hz, hx'0]; exact zero_mem _
      · rw [hz]; exact IntermediateField.mem_adjoin_simple_self k y'
    exact (gonality_le_one_of_adjoin_simple_eq_top hF hy'_top).trans (le_max_left _ _)
  set t : F := y' / x'
  have hy'_eq : y' = t * x' := (div_mul_cancel₀ y' hx'0).symm
  by_cases ht : Transcendental k t
  · -- Transcendental slope `t = y' / x'`: factor out `(x')^r` to get a nonzero relation of
    -- degree at most `d - r` for `x'` over `k(t)`.
    have htx' : k⟮t, x'⟯ = ⊤ := by
      refine top_le_iff.mp (hx'y' ▸ IntermediateField.adjoin_le_iff.mpr ?_)
      rintro z (hz | hz)
      · rw [hz]; exact IntermediateField.mem_adjoin_pair_right k t x'
      · rw [hz, hy'_eq]
        exact mul_mem (IntermediateField.mem_adjoin_pair_left k t x')
          (IntermediateField.mem_adjoin_pair_right k t x')
    let t₀ : k⟮t⟯ := IntermediateField.AdjoinSimple.gen k t
    let P : k⟮t⟯[X] := ∑ s ∈ ψ.support,
      Polynomial.C (algebraMap k k⟮t⟯ (ψ.coeff s) * t₀ ^ s 1) * Polynomial.X ^ (s 0 + s 1 - r)
    have hPdeg : P.natDegree ≤ d - r :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans <| by
          have := MvPolynomial.add_le_totalDegree_of_mem_support hs
          omega
    -- The coefficient of `X^(d - r)` in `P` is a nonzero polynomial in `t₀`, hence nonzero.
    obtain ⟨s₁, hs₁, hs₁d⟩ := MvPolynomial.exists_mem_support_add_eq_totalDegree hψ0
    rw [hψdeg] at hs₁d
    let q : k[X] := ∑ s ∈ ψ.support with s 0 + s 1 = d,
      Polynomial.C (ψ.coeff s) * Polynomial.X ^ s 1
    have hq0 : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : k[X] ↦ p.coeff (s₁ 1)) h0
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single s₁ (fun s hs hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne ?_).elim)
        (fun h ↦ (h (Finset.mem_filter.mpr ⟨hs₁, hs₁d⟩)).elim)] at hc
      · simp only [↓reduceIte] at hc
        exact MvPolynomial.mem_support_iff.mp hs₁ hc
      · have hsd := (Finset.mem_filter.mp hs).2
        ext i
        fin_cases i <;> simp <;> omega
    have hPcoeff : algebraMap k⟮t⟯ F (P.coeff (d - r)) = Polynomial.aeval t q := by
      rw [Polynomial.finsetSum_coeff, map_sum, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hge := hψ_ge s hs
      have hle : s 0 + s 1 ≤ d := hψdeg ▸ MvPolynomial.add_le_totalDegree_of_mem_support hs
      have hiff : d - r = s 0 + s 1 - r ↔ s 0 + s 1 = d := by omega
      simp only [Polynomial.coeff_C_mul_X_pow, hiff]
      split_ifs with hsd
      · simp [t₀]
      · simp
    have hP0 : P ≠ 0 := fun h0 ↦ ht ⟨q, hq0, by rw [← hPcoeff, h0, Polynomial.coeff_zero, map_zero]⟩
    have hPx' : Polynomial.aeval x' P = 0 := by
      have hmul : x' ^ r * Polynomial.aeval x' P = 0 := by
        rw [← hψxy, MvPolynomial.aeval_fin_two_eq_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hge := hψ_ge s hs
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, t₀,
          IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
          hy'_eq, mul_pow]
        have hexp : r + (s 0 + s 1 - r) = s 0 + s 1 := by omega
        calc x' ^ r * (algebraMap k F (ψ.coeff s) * t ^ s 1 * x' ^ (s 0 + s 1 - r))
            = algebraMap k F (ψ.coeff s) * t ^ s 1 * (x' ^ r * x' ^ (s 0 + s 1 - r)) := by ring
          _ = algebraMap k F (ψ.coeff s) * t ^ s 1 * (x' ^ s 0 * x' ^ s 1) := by
              rw [← pow_add, hexp, pow_add]
          _ = algebraMap k F (ψ.coeff s) * (x' ^ s 0 * (t ^ s 1 * x' ^ s 1)) := by ring
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero r hx'0)
    let _ := hF.finiteDimensional_adjoin ht
    have hprim : (minpoly k⟮t⟯ x').natDegree = Module.finrank k⟮t⟯ F :=
      (Field.primitive_element_iff_minpoly_natDegree_eq k⟮t⟯ x').mp <|
        IntermediateField.restrictScalars_injective k <| by
          rw [IntermediateField.adjoin_simple_adjoin_simple, htx',
            IntermediateField.restrictScalars_top]
    have hrank : Module.finrank k⟮t⟯ F ≤ d - r := by
      rw [← hprim]
      exact (Polynomial.natDegree_le_natDegree
        (minpoly.degree_le_of_ne_zero k⟮t⟯ x' hP0 hPx')).trans hPdeg
    exact ((gonality_le_finrank_adjoin ht).trans hrank).trans (le_max_right _ _)
  · -- Algebraic slope `t = y' / x'`: exactness forces `t ∈ k`, so `F = k(x')` has gonality `1`.
    have htalg : IsAlgebraic k t := not_not.mp ht
    obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hex) t htalg
    have hx'_top : k⟮x'⟯ = ⊤ := by
      refine top_le_iff.mp (hx'y' ▸ IntermediateField.adjoin_le_iff.mpr ?_)
      rintro z (hz | hz)
      · rw [hz]; exact IntermediateField.mem_adjoin_simple_self k x'
      · rw [hz, hy'_eq, ← hc]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self k x')
    exact (gonality_le_one_of_adjoin_simple_eq_top hF hx'_top).trans (le_max_left _ _)

/-- **Characteristic-free projection from a point of multiplicity `r`**: if `F = k(x, y)` over an
exact constant field `k` satisfies a nonzero polynomial relation `φ(x, y) = 0` and
`φ.orderAt ![a, b] < φ.totalDegree`, then `γ(F / k) ≤ deg(φ) - ord_{(a, b)}(φ)`. -/
theorem gonality_le_totalDegree_sub_orderAt (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {φ : MvPolynomial (Fin 2) k} (hφ : φ ≠ 0) (hφxy : MvPolynomial.aeval ![x, y] φ = 0)
    {a b : k} (hr : φ.orderAt ![a, b] < φ.totalDegree) :
    gonality k F ≤ φ.totalDegree - (φ.orderAt ![a, b]).toNat := by
  have hlt : (φ.orderAt ![a, b]).toNat < φ.totalDegree := by
    have hne : φ.orderAt ![a, b] ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hφ
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hr
  have h := gonality_le_max_one_totalDegree_sub_orderAt hF hex hxy hφ hφxy a b
  omega

/-- **Projection from a `k`-rational point on a plane curve**: if `F = k(x, y)` over an exact
constant field `k` satisfies a nonzero relation `φ(x, y) = 0` of total degree `d > 1` vanishing
at `(a, b) ∈ k²`, then `γ(F / k) ≤ deg(φ) - 1`. -/
theorem gonality_le_totalDegree_sub_one_of_eval_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {φ : MvPolynomial (Fin 2) k} (hφ : φ ≠ 0) (hφxy : MvPolynomial.aeval ![x, y] φ = 0)
    {a b : k} (hab : MvPolynomial.eval ![a, b] φ = 0) (hdeg : 1 < φ.totalDegree) :
    gonality k F ≤ φ.totalDegree - 1 := by
  have hpos : (1 : ℕ∞) ≤ φ.orderAt ![a, b] :=
    Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hab)
  have hne : φ.orderAt ![a, b] ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hφ
  have hr1 : 1 ≤ (φ.orderAt ![a, b]).toNat := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hpos
  have h := gonality_le_max_one_totalDegree_sub_orderAt hF hex hxy hφ hφxy a b
  omega

/-- **Projective projection from a `k`-rational point (clamped-free form)**: if `F = k(x, y)` over
an exact constant field `k` satisfies a nonzero homogeneous ternary equation `G(x, y, 1) = 0` of
degree `d` and `p ∈ k³ \ {0}`, then `γ(F / k) ≤ max 1 (d - ord_p(G))`. -/
theorem gonality_le_max_one_degree_sub_orderAt_of_homogeneous (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {d : ℕ} {G : MvPolynomial (Fin 3) k} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hGxy : MvPolynomial.aeval ![x, y, 1] G = 0) {p : Fin 3 → k} (hp : p ≠ 0) :
    gonality k F ≤ max 1 (d - (G.orderAt p).toNat) := by
  obtain ⟨i, hpi⟩ : ∃ i : Fin 3, p i ≠ 0 := Function.ne_iff.mp hp
  set φ : MvPolynomial (Fin 2) k := TauCeti.dehomogenize i G
  have hφ0 : φ ≠ 0 := fun h0 ↦ hG0 <|
    TauCeti.dehomogenize_injOn i d hG (MvPolynomial.isHomogeneous_zero _ _ d)
      (h0.trans (map_zero _).symm)
  have hφdeg : φ.totalDegree ≤ d :=
    (TauCeti.totalDegree_dehomogenize_le i G).trans hG.totalDegree_le
  set a : k := p (i.succAbove 0) / p i
  set b : k := p (i.succAbove 1) / p i
  have hord : φ.orderAt ![a, b] = G.orderAt p := by
    have hab : ![a, b] = fun j : Fin 2 ↦ p (i.succAbove j) / p i := by
      ext j; fin_cases j <;> rfl
    rw [hab]
    exact hG.orderAt_dehomogenize_div i hpi
  set q : Fin 3 → F := ![x, y, 1]
  by_cases hqi : q i = 0
  · have hgon1 : gonality k F ≤ 1 := by
      fin_cases i
      · simp only [q, Fin.zero_eta, Matrix.cons_val_zero] at hqi
        refine gonality_le_one_of_adjoin_simple_eq_top hF (x := y)
          (top_le_iff.mp (hxy ▸ IntermediateField.adjoin_le_iff.mpr ?_))
        rintro z (hz | hz)
        · rw [hz, hqi]; exact zero_mem _
        · rw [hz]; exact IntermediateField.mem_adjoin_simple_self k y
      · simp only [q, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hqi
        refine gonality_le_one_of_adjoin_simple_eq_top hF (x := x)
          (top_le_iff.mp (hxy ▸ IntermediateField.adjoin_le_iff.mpr ?_))
        rintro z (hz | hz)
        · rw [hz]; exact IntermediateField.mem_adjoin_simple_self k x
        · rw [hz, hqi]; exact zero_mem _
      · simp [q] at hqi
    exact hgon1.trans (le_max_left _ _)
  · set u : F := q (i.succAbove 0) / q i
    set v : F := q (i.succAbove 1) / q i
    have huv_top : k⟮u, v⟯ = ⊤ := by
      refine top_le_iff.mp (hxy ▸ IntermediateField.adjoin_le_iff.mpr ?_)
      have hu : u ∈ k⟮u, v⟯ := IntermediateField.mem_adjoin_pair_left k u v
      have hv : v ∈ k⟮u, v⟯ := IntermediateField.mem_adjoin_pair_right k u v
      fin_cases i
      · simp only [q, Fin.zero_eta, Matrix.cons_val_zero] at hqi
        have hu_eq : u = y / x := rfl
        have hv_eq : v = 1 / x := rfl
        rintro z (hz | hz)
        · rw [hz, show x = v⁻¹ by rw [hv_eq, one_div, inv_inv]]; exact inv_mem hv
        · rw [hz, show y = u * v⁻¹ by rw [hu_eq, hv_eq, one_div, inv_inv, div_mul_cancel₀ _ hqi]]
          exact mul_mem hu (inv_mem hv)
      · simp only [q, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hqi
        have hu_eq : u = x / y := rfl
        have hv_eq : v = 1 / y := rfl
        rintro z (hz | hz)
        · rw [hz, show x = u * v⁻¹ by rw [hu_eq, hv_eq, one_div, inv_inv, div_mul_cancel₀ _ hqi]]
          exact mul_mem hu (inv_mem hv)
        · rw [hz, show y = v⁻¹ by rw [hv_eq, one_div, inv_inv]]; exact inv_mem hv
      · have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
        have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
        have hu_eq : u = x := by simp [u, q, h20]
        have hv_eq : v = y := by simp [v, q, h21]
        rintro z (hz | hz)
        · rwa [hz, ← hu_eq]
        · rwa [hz, ← hv_eq]
    have hφuv : MvPolynomial.aeval ![u, v] φ = 0 := by
      have huv_fun : ![u, v] = fun j : Fin 2 ↦ q (i.succAbove j) / q i := by
        ext j; fin_cases j <;> rfl
      rw [TauCeti.aeval_dehomogenize, huv_fun, Fin.insertNth_one_div_eq_inv_smul i q hqi,
        hG.aeval_smul_of_algebra, hGxy, smul_zero]
    have h := gonality_le_max_one_totalDegree_sub_orderAt hF hex huv_top hφ0 hφuv a b
    rw [hord] at h
    exact h.trans (max_le_max_left 1 (Nat.sub_le_sub_right hφdeg _))

/-- **Projective projection from a `k`-rational point of multiplicity `r`**: if `F = k(x, y)` over
an exact constant field `k` satisfies a nonzero homogeneous ternary equation `G(x, y, 1) = 0` of
degree `d` and `p ∈ k³ \ {0}` has `G.orderAt p < d`, then `γ(F / k) ≤ d - ord_p(G)`. -/
theorem gonality_le_degree_sub_orderAt_of_homogeneous (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {d : ℕ} {G : MvPolynomial (Fin 3) k} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hGxy : MvPolynomial.aeval ![x, y, 1] G = 0) {p : Fin 3 → k} (hp : p ≠ 0)
    (hr : G.orderAt p < d) :
    gonality k F ≤ d - (G.orderAt p).toNat := by
  have hne : G.orderAt p ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hG0
  have hlt : (G.orderAt p).toNat < d := by exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hr
  have h := gonality_le_max_one_degree_sub_orderAt_of_homogeneous hF hex hxy hG hG0 hGxy hp
  omega

/-- **Projective projection from a `k`-rational point**: if `F = k(x, y)` over an exact constant
field `k` satisfies a nonzero homogeneous ternary equation `G(x, y, 1) = 0` of degree `d > 1`
vanishing at a nonzero `k`-rational point `p ∈ k³ \ {0}`, then `γ(F / k) ≤ d - 1`. -/
theorem gonality_le_degree_sub_one_of_homogeneous (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F} (hxy : k⟮x, y⟯ = ⊤)
    {d : ℕ} {G : MvPolynomial (Fin 3) k} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hGxy : MvPolynomial.aeval ![x, y, 1] G = 0) {p : Fin 3 → k} (hp : p ≠ 0)
    (hpG : MvPolynomial.eval p G = 0) (hd : 1 < d) :
    gonality k F ≤ d - 1 := by
  have hne : G.orderAt p ≠ ⊤ := MvPolynomial.orderAt_eq_top_iff.not.mpr hG0
  have hpos : (1 : ℕ∞) ≤ G.orderAt p :=
    Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hpG)
  have hr1 : 1 ≤ (G.orderAt p).toNat := by exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hpos
  have h := gonality_le_max_one_degree_sub_orderAt_of_homogeneous hF hex hxy hG hG0 hGxy hp
  omega

end PlaneProjection

/-! ### Concrete examples -/

section ConcreteWitnesses

/-- Positive witness for `Divisor.IsBasepointFree`: the zero divisor on `𝔽₂(X)` is
basepoint-free. -/
theorem Divisor.isBasepointFree_zero_zmod_two :
    Divisor.IsBasepointFree (0 : Divisor (ZMod 2) (_root_.RatFunc (ZMod 2))) :=
  Divisor.isBasepointFree_zero

/-- Negative witness for `Divisor.IsBasepointFree`: the negative divisor `-P_∞` on `𝔽₂(X)` has
`P_∞` as a basepoint and is not basepoint-free. -/
theorem Divisor.not_isBasepointFree_neg_ofPoint_infty_zmod_two :
    ¬ Divisor.IsBasepointFree
      (-AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) :
        Divisor (ZMod 2) (_root_.RatFunc (ZMod 2))) := by
  intro hfree
  refine hfree (Place.infty (ZMod 2)) ?_
  have hF := IsFunctionField.ratFunc (ZMod 2)
  have hlt1 : (-AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) :
      Divisor (ZMod 2) (_root_.RatFunc (ZMod 2))) < 0 := by
    simpa using AlgebraicGeometry.WeilDivisor.zsmul_ofPoint_lt_zero (Place.infty (ZMod 2))
      (show (-1 : ℤ) < 0 by omega)
  have hlt2 : (-AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) -
      AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) :
      Divisor (ZMod 2) (_root_.RatFunc (ZMod 2))) < 0 := by
    have heq : (-AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) -
        AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) :
        Divisor (ZMod 2) (_root_.RatFunc (ZMod 2))) =
        (-2 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty (ZMod 2)) := by
      rw [show (-2 : ℤ) = (-1) + (-1) by rfl, add_zsmul, neg_one_zsmul, sub_eq_add_neg]
    rw [heq]
    exact AlgebraicGeometry.WeilDivisor.zsmul_ofPoint_lt_zero (Place.infty (ZMod 2)) (by omega)
  rw [Divisor.isBasepoint_iff, riemannRochSpace_eq_bot_of_lt_zero hF hlt1,
    riemannRochSpace_eq_bot_of_lt_zero hF hlt2]

end ConcreteWitnesses

end TauCeti

namespace MvPolynomial

/-- Positive characteristic-`2` witness for `IsSmoothTernaryForm`: the Fermat cubic
`X₀³ + X₁³ + X₂³` over `𝔽₂` is smooth. -/
theorem isSmoothTernaryForm_fermatCubic_zmod_two :
    IsSmoothTernaryForm 3
      (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) (ZMod 2)) := by
  refine ⟨((isHomogeneous_X_pow (R := ZMod 2) 0 3).add
    (isHomogeneous_X_pow (R := ZMod 2) 1 3)).add (isHomogeneous_X_pow (R := ZMod 2) 2 3),
    fun b hb _ ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, b j ≠ 0 := Function.ne_iff.mp hb
  refine ⟨j, ?_⟩
  have h3 : (3 : AlgebraicClosure (ZMod 2)) = 1 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (show (3 : ZMod 2) = 1 by decide)
  fin_cases j
  · simpa [pderiv_X, h3] using hj
  · simpa [pderiv_X, h3] using hj
  · simpa [pderiv_X, h3] using hj

/-- Negative witness for `IsSmoothTernaryForm`: the cuspidal cubic `X₀ X₂² - X₁³` over `ℚ` is
singular at `(1 : 0 : 0)`. -/
theorem not_isSmoothTernaryForm_cuspidalCubic_rat :
    ¬ IsSmoothTernaryForm 3
      (X 0 * X 2 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
  intro hsm
  set b : Fin 3 → AlgebraicClosure ℚ := ![1, 0, 0]
  have hb0 : b ≠ 0 := fun h ↦
    one_ne_zero (α := AlgebraicClosure ℚ) (by simpa [b] using congrFun h 0)
  have hGb : aeval b (X 0 * X 2 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 3) ℚ) = 0 := by
    simp [b]
  obtain ⟨j, hj⟩ := hsm.2 b hb0 hGb
  fin_cases j <;> simp [b, pderiv_X] at hj

end MvPolynomial
