module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Stereographic Bijections and Exact Point Counts on Smooth Projective Conics

This module establishes characteristic-free stereographic geometry and finite-field point counts on
projective conics `Q ∈ k[X_0, X_1, X_2]` (including `char(k) = 2`): the polar quadratic Taylor
identity `Q(s v_0 + t w) = s^2 Q(v_0) + s t B_{v_0}(w) + t^2 Q(w)`, the canonical stereographic
line-pencil equivalence `V_ℙ(Q)(k) ≃ ℙ_k(k^3 / k v_0) ≃ ℙ¹(k)` from any smooth rational point,
exact `q + 1` rational point counts over finite fields via Chevalley–Warning and cone
nonsingularity, and singular conic comparison witnesses (`2 q + 1`, `q + 1`, and `1`).

## Main declarations

- `MvPolynomial.IsHomogeneous.eval_smul_add_smul_two`,
  `MvPolynomial.IsHomogeneous.sum_mul_eval_pderiv_eq_zero`,
  `MvPolynomial.IsHomogeneous.conicPolarQuotientMap`,
  `MvPolynomial.IsHomogeneous.conicTangentDirection`,
  `MvPolynomial.IsHomogeneous.conicStereographicEquiv`,
  `MvPolynomial.IsHomogeneous.conicEquivProjectiveLine`: characteristic-free polar Taylor identity
  and stereographic line-pencil equivalences.
- `MvPolynomial.IsHomogeneous.isAbsolutelyIrreducible_of_conic`,
  `MvPolynomial.IsHomogeneous.nonempty_projectiveZeroSet_of_conic`,
  `MvPolynomial.IsHomogeneous.natCard_projectiveZeroSet_conic_eq`,
  `TauCeti.AlgebraicGeometry.projectiveHypersurface.numberOfRationalPoints_conic_eq`,
  `MvPolynomial.natCard_projectiveZeroSet_X_zero_mul_X_one`,
  `MvPolynomial.natCard_projectiveZeroSet_X_zero_sq`,
  `MvPolynomial.natCard_projectiveZeroSet_conjugateLineConic`: exact `q + 1` smooth conic point
  counts over finite fields and singular conic comparison witnesses.
-/

public section

namespace MvPolynomial

/-! ### Stereographic bijection and exact point counts on smooth projective conics -/

section SmoothConicStereographic

private lemma isHomogeneous_two_fin_two_eq {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} (hP : P.IsHomogeneous 2) :
    P = C (eval ![1, 0] P) * X 0 ^ 2 +
      C (eval ![1, 0] (pderiv 1 P)) * X 0 * X 1 +
      C (eval ![0, 1] P) * X 1 ^ 2 := by
  have hp0 : (Pi.single (0 : Fin 2) (1 : R)) = ![1, 0] :=
    _root_.funext fun j ↦ by fin_cases j <;> simp
  have hp1 : (Pi.single (1 : Fin 2) (1 : R)) = ![0, 1] :=
    _root_.funext fun j ↦ by fin_cases j <;> simp
  have hc20 : P.coeff (Finsupp.single 0 2) = eval ![1, 0] P := by
    rw [hP.coeff_single_eq_eval 0, hp0]
  have hc02 : P.coeff (Finsupp.single 1 2) = eval ![0, 1] P := by
    rw [hP.coeff_single_eq_eval 1, hp1]
  have hc11 : P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = eval ![1, 0] (pderiv 1 P) := by
    have hp1_hom : (pderiv 1 P).IsHomogeneous 1 := hP.pderiv
    rw [← hp0, (hp1_hom.coeff_single_eq_eval 0).symm, coeff_pderiv]; simp
  have hmid : C (eval ![1, 0] (pderiv 1 P)) * (X 0 : MvPolynomial (Fin 2) R) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (eval ![1, 0] (pderiv 1 P)) := by
    rw [mul_assoc, X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  rw [hmid]
  ext d
  simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_C_mul,
    show X (0 : Fin 2) ^ 2 = (monomial (Finsupp.single 0 2) 1 : MvPolynomial (Fin 2) R) by
      simp [X_pow_eq_monomial],
    show X (1 : Fin 2) ^ 2 = (monomial (Finsupp.single 1 2) 1 : MvPolynomial (Fin 2) R) by
      simp [X_pow_eq_monomial],
    coeff_monomial, mul_ite, mul_one, mul_zero]
  have hne20_02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hne20_11 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  have hne02_11 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  by_cases hd : d.degree = 2
  · have hsum : d 0 + d 1 = 2 := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd
    rcases h0 : d 0 with _ | _ | _ | k0
    · replace hd : d = Finsupp.single 1 2 := by ext j; (fin_cases j <;> simp [h0]); omega
      subst hd; simp [hc02, hne20_02.symm, hne02_11]
    · replace hd : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext j; (fin_cases j <;> simp [h0]); omega
      subst hd; simp [hc11, hne20_11.symm, hne02_11.symm]
    · replace hd : d = Finsupp.single 0 2 := by ext j; (fin_cases j <;> simp [h0]); omega
      subst hd; simp [hc20, hne20_02, hne20_11]
    · omega
  · rw [hP.coeff_eq_zero hd]
    simp [show d ≠ Finsupp.single 0 2 from fun h ↦ hd (h ▸ by simp),
      show d ≠ Finsupp.single 0 1 + Finsupp.single 1 1 from fun h ↦ hd (h ▸ by simp),
      show d ≠ Finsupp.single 1 2 from fun h ↦ hd (h ▸ by simp)]

/-- **Characteristic-free polar Taylor identity for homogeneous quadratic polynomials.**
Over any commutative semiring `R` (and in particular over fields of characteristic `2`), every
homogeneous polynomial `Q ∈ R[X_σ]` of degree `2` (`[Fintype σ]`) satisfies
`eval (s • v + t • w) Q = s ^ 2 * eval v Q + s * t * (∑ r : σ, w r * eval v (pderiv r Q)) +
t ^ 2 * eval w Q` for all `v, w : σ → R` and `s, t : R`. -/
theorem IsHomogeneous.eval_smul_add_smul_two {R σ : Type*} [CommSemiring R] [Fintype σ]
    {Q : MvPolynomial σ R} (hQ : Q.IsHomogeneous 2) (v w : σ → R) (s t : R) :
    eval (s • v + t • w) Q =
      s ^ 2 * eval v Q + s * t * (∑ r : σ, w r * eval v (pderiv r Q)) + t ^ 2 * eval w Q := by
  let g : σ → MvPolynomial (Fin 2) R := fun r ↦ C (v r) * X 0 + C (w r) * X 1
  let P : MvPolynomial (Fin 2) R := _root_.MvPolynomial.aeval g Q
  have hP : P.IsHomogeneous 2 := by
    simpa only [one_mul] using
      hQ.aeval g fun r ↦ (isHomogeneous_C_mul_X (v r) 0).add (isHomogeneous_C_mul_X (w r) 1)
  have hev_P (a b : R) : eval ![a, b] P = eval (a • v + b • w) Q := by
    have hcomp : (_root_.MvPolynomial.aeval ![a, b]).comp (_root_.MvPolynomial.aeval g) =
        _root_.MvPolynomial.aeval (a • v + b • w) :=
      algHom_ext fun r ↦ by simp [g, mul_comm]
    simpa only [P, AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun hcomp Q
  have hp1_P : eval ![1, 0] (pderiv 1 P) = ∑ r : σ, w r * eval v (pderiv r Q) := by
    dsimp [P]
    rw [pderiv_aeval, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpr : pderiv 1 (g r) = C (w r) := by simp [g]
    have hev_r : eval ![1, 0] (_root_.MvPolynomial.aeval g (pderiv r Q)) =
        eval v (pderiv r Q) := by
      have hcomp : (_root_.MvPolynomial.aeval ![1, 0]).comp (_root_.MvPolynomial.aeval g) =
          _root_.MvPolynomial.aeval v := algHom_ext fun i ↦ by simp [g]
      simpa only [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun hcomp (pderiv r Q)
    rw [map_mul, hpr, eval_C, hev_r, mul_comm]
  have hev_st := congrArg (eval ![s, t]) (isHomogeneous_two_fin_two_eq hP)
  rw [hev_P s t, hev_P 1 0, hev_P 0 1, hp1_P] at hev_st
  simpa [one_smul, zero_smul, mul_assoc, mul_comm, mul_left_comm] using hev_st

/-- At any zero `v₀` of a homogeneous quadratic `Q`, the polar form vanishes at `v₀` itself. -/
theorem IsHomogeneous.sum_mul_eval_pderiv_eq_zero {k : Type*} [CommSemiring k]
    {Q : MvPolynomial (Fin 3) k}
    (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀Q : eval v₀ Q = 0) :
    ∑ r : Fin 3, v₀ r * eval v₀ (pderiv r Q) = 0 := by
  simpa [map_sum, map_mul, hv₀Q] using congrArg (eval v₀) hQ.sum_X_mul_pderiv

private lemma not_both_polar_and_quad_zero_of_irreducible {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ w : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hw_not_span : w ∉ Submodule.span k {v₀})
    (hB : ∑ r : Fin 3, w r * eval v₀ (pderiv r Q) = 0) (hwQ : eval w Q = 0) : False := by
  have hlin_indep : LinearIndependent k ![v₀, w] :=
    (LinearIndependent.pair_iff' hv₀).mpr fun a ha ↦
      hw_not_span (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  let S_plane : Submodule k (Fin 3 → k) := Submodule.span k (Set.range ![v₀, w])
  obtain ⟨u, hu_not_mem⟩ : ∃ u : Fin 3 → k, u ∉ S_plane := by
    by_contra! hall
    have hfin := finrank_span_eq_card hlin_indep
    rw [show Submodule.span k (Set.range ![v₀, w]) = ⊤ from eq_top_iff.mpr fun x _ ↦ hall x,
      finrank_top, Module.finrank_fin_fun k, Fintype.card_fin] at hfin
    omega
  let B_mat : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j ↦ (![v₀, w, u] j) i
  have hdet_ne : B_mat.det ≠ 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨c, hc0, hBc⟩
    have hc_sum : c 0 • v₀ + c 1 • w + c 2 • u = 0 := _root_.funext fun i ↦ by
      simpa [B_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc] using
        congr_fun hBc i
    by_cases hc2 : c 2 = 0
    · rw [hc2, zero_smul, add_zero] at hc_sum
      have hpair := Fintype.linearIndependent_iff.mp hlin_indep ![c 0, c 1]
        (by rw [Fin.sum_univ_two]; exact hc_sum)
      exact hc0 (_root_.funext fun j ↦ by
        fin_cases j
        · exact hpair 0
        · exact hpair 1
        · exact hc2)
    · refine hu_not_mem ?_
      have hu_eq : u = (-(c 2)⁻¹ * c 0) • v₀ + (-(c 2)⁻¹ * c 1) • w := _root_.funext fun l ↦ by
        have hl := congr_fun (eq_neg_of_add_eq_zero_right hc_sum) l
        simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul] at hl ⊢
        rw [← inv_mul_cancel_left₀ hc2 (u l), hl]; ring
      exact hu_eq ▸ Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let eqvB := linearSubstAlgEquiv ⟨B_mat, B_mat⁻¹,
    Matrix.mul_nonsing_inv B_mat hdet_ne.isUnit, Matrix.nonsing_inv_mul B_mat hdet_ne.isUnit⟩
  let Q' : MvPolynomial (Fin 3) k := linearSubst B_mat Q
  have hQ'_hom : Q'.IsHomogeneous 2 := hQ.linearSubst B_mat
  have hQ'_irr : _root_.Irreducible Q' := by
    simpa [Q', eqvB] using (MulEquiv.irreducible_iff eqvB.toMulEquiv).mpr hQ_irr
  have hρ_zero : TauCeti.restrictCoordZero 2 Q' = 0 := by
    let R2 : MvPolynomial (Fin 2) k := TauCeti.restrictCoordZero 2 Q'
    have hev_R2 (s t : k) : eval ![s, t] R2 = 0 := by
      have hins : Fin.insertNth (α := fun _ ↦ k) 2 0 ![s, t] = ![s, t, 0] :=
        _root_.funext fun j ↦ by fin_cases j <;> rfl
      rw [TauCeti.eval_restrictCoordZero, eval_linearSubst, hins,
        show B_mat.mulVec ![s, t, 0] = s • v₀ + t • w from _root_.funext fun i ↦ by
          simp [B_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm],
        hQ.eval_smul_add_smul_two v₀ w s t, hv₀Q, hB, hwQ]
      ring
    have hdecomp : R2 = C (eval ![1, 0] R2) * X 0 ^ 2 +
        C (eval ![1, 0] (pderiv 1 R2)) * X 0 * X 1 + C (eval ![0, 1] R2) * X 1 ^ 2 :=
      isHomogeneous_two_fin_two_eq (hQ'_hom.restrictCoordZero 2)
    have h11 := hev_R2 1 1
    conv_lhs at h11 => rw [hdecomp]
    rw [hev_R2 1 0, hev_R2 0 1] at h11
    change R2 = 0
    rw [hdecomp, hev_R2 1 0, show eval ![1, 0] (pderiv 1 R2) = 0 by simpa using h11, hev_R2 0 1]
    simp
  obtain ⟨L_fac, hL_fac⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 2 Q').mp hρ_zero
  rcases hQ'_irr.isUnit_or_isUnit hL_fac with hX_unit | hL_unit
  · have htotX := (isUnit_iff_totalDegree_eq_zero (X_ne_zero (2 : Fin 3))).mp hX_unit
    rw [totalDegree_X] at htotX; omega
  · have hL0 : L_fac ≠ 0 := right_ne_zero_of_mul (hL_fac ▸ hQ'_irr.ne_zero)
    have htot := hQ'_hom.totalDegree hQ'_irr.ne_zero
    rw [hL_fac, totalDegree_mul_of_isDomain (X_ne_zero 2) hL0, totalDegree_X,
      (isUnit_iff_totalDegree_eq_zero hL0).mp hL_unit] at htot
    omega

/-- The polar linear functional `w ↦ ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)` of a homogeneous
quadratic `Q` at a zero `v₀` descends to `(Fin 3 → k) ⧸ Submodule.span k {v₀}`. -/
noncomputable def IsHomogeneous.conicPolarQuotientMap {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀Q : eval v₀ Q = 0) :
    ((Fin 3 → k) ⧸ Submodule.span k {v₀}) →ₗ[k] k :=
  Submodule.liftQSpanSingleton v₀
    { toFun := fun w ↦ ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_assoc] }
    (hQ.sum_mul_eval_pderiv_eq_zero hv₀Q)

@[simp, grind =] theorem IsHomogeneous.conicPolarQuotientMap_mk {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀Q : eval v₀ Q = 0)
    (w : Fin 3 → k) :
    hQ.conicPolarQuotientMap hv₀Q (Submodule.Quotient.mk w) =
      ∑ r : Fin 3, w r * eval v₀ (pderiv r Q) := by
  simp [IsHomogeneous.conicPolarQuotientMap]

private lemma finrank_quotient_span_singleton_fin_three {k : Type*} [Field k]
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) :
    Module.finrank k ((Fin 3 → k) ⧸ Submodule.span k {v₀}) = 2 := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span k {v₀})
  rw [finrank_span_singleton hv₀, Module.finrank_fin_fun k] at h1; omega

private lemma finrank_ker_conicPolarQuotientMap {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0)
    (hv₀Q : eval v₀ Q = 0) (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    Module.finrank k (LinearMap.ker (hQ.conicPolarQuotientMap hv₀Q)) = 1 := by
  obtain ⟨r₀, hr₀⟩ := hsm
  have hsurj : Function.Surjective (hQ.conicPolarQuotientMap hv₀Q) := fun c ↦
    ⟨Submodule.Quotient.mk ((c / eval v₀ (pderiv r₀ Q)) • Pi.single r₀ 1), by
      rw [IsHomogeneous.conicPolarQuotientMap_mk, Finset.sum_eq_single r₀]
      · simp [div_mul_cancel₀ c hr₀]
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · simp⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (hQ.conicPolarQuotientMap hv₀Q)
  rw [finrank_quotient_span_singleton_fin_three hv₀, LinearMap.range_eq_top.mpr hsurj,
    finrank_top, Module.finrank_self] at hrk
  omega

/-- The unique projective tangent direction `ker(B̄_{v₀}) ∈ ℙ_k(k^3 / k v₀)` to a homogeneous conic
`Q` at a smooth `k`-rational point `[v₀]`. -/
noncomputable def IsHomogeneous.conicTangentDirection {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0)
    (hv₀Q : eval v₀ Q = 0) (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    Projectivization k ((Fin 3 → k) ⧸ Submodule.span k {v₀}) :=
  Projectivization.mk'' (LinearMap.ker (hQ.conicPolarQuotientMap hv₀Q))
    (finrank_ker_conicPolarQuotientMap hQ hv₀ hv₀Q hsm)

@[simp, grind =] theorem IsHomogeneous.submodule_conicTangentDirection {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0)
    (hv₀Q : eval v₀ Q = 0) (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    (hQ.conicTangentDirection hv₀ hv₀Q hsm).submodule =
      LinearMap.ker (hQ.conicPolarQuotientMap hv₀Q) :=
  Projectivization.submodule_mk'' _ _

/-- A coset direction `[w̄] ∈ ℙ_k(k^3 / k v₀)` equals `hQ.conicTangentDirection` if and only if
the polar linear form `∑ r, w r * eval v₀ (pderiv r Q)` vanishes at `w`. -/
theorem IsHomogeneous.mk_eq_conicTangentDirection_iff {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0)
    (hv₀Q : eval v₀ Q = 0) (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0)
    {w : Fin 3 → k} (hw : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0) :
    Projectivization.mk k (Submodule.Quotient.mk w) hw =
      hQ.conicTangentDirection hv₀ hv₀Q hsm ↔
      ∑ r : Fin 3, w r * eval v₀ (pderiv r Q) = 0 := by
  refine ⟨fun heq ↦ ?_, fun hB ↦ Projectivization.submodule_injective ?_⟩
  · have hsub := congrArg Projectivization.submodule heq
    rw [Projectivization.submodule_mk, hQ.submodule_conicTangentDirection] at hsub
    have hmem : Submodule.Quotient.mk w ∈ LinearMap.ker (hQ.conicPolarQuotientMap hv₀Q) :=
      hsub ▸ Submodule.subset_span rfl
    simpa [LinearMap.mem_ker] using hmem
  · rw [Projectivization.submodule_mk, hQ.submodule_conicTangentDirection]
    exact Submodule.eq_of_le_of_finrank_eq
      (by rwa [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
        IsHomogeneous.conicPolarQuotientMap_mk])
      ((finrank_span_singleton hw).trans (finrank_ker_conicPolarQuotientMap hQ hv₀ hv₀Q hsm).symm)

private lemma secant_vector_ne_zero {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ w : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hw_not_span : w ∉ Submodule.span k {v₀}) :
    (-eval w Q) • v₀ + (∑ r : Fin 3, w r * eval v₀ (pderiv r Q)) • w ≠ 0 := fun hz0 ↦ by
  set Bw : k := ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)
  by_cases hBw : Bw = 0
  · rw [hBw, zero_smul, add_zero] at hz0
    exact hv₀ ((smul_eq_zero.mp hz0).resolve_left (neg_ne_zero.mpr fun hwQ0 ↦
      not_both_polar_and_quad_zero_of_irreducible hQ hQ_irr hv₀ hv₀Q hw_not_span hBw hwQ0))
  · have h1 : Bw • w = eval w Q • v₀ := by simpa [neg_smul] using eq_neg_of_add_eq_zero_right hz0
    have hw_eq : w = (Bw⁻¹ * eval w Q) • v₀ :=
      (inv_smul_smul₀ hBw w).symm.trans (by rw [h1, smul_smul])
    exact hw_not_span (hw_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private noncomputable def conicStereographicToFun {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0)
    (hv₀Q : eval v₀ Q = 0) (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0)
    (p : Q.projectiveZeroSet k) :
    Projectivization k ((Fin 3 → k) ⧸ Submodule.span k {v₀}) := by
  classical
  exact if hp : (Submodule.Quotient.mk p.val.rep : (Fin 3 → k) ⧸ Submodule.span k {v₀}) = 0 then
    hQ.conicTangentDirection hv₀ hv₀Q hsm
  else
    Projectivization.mk k (Submodule.Quotient.mk p.val.rep) hp

private noncomputable def conicStereographicInvFun {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (ℓ : Projectivization k ((Fin 3 → k) ⧸ Submodule.span k {v₀})) :
    Q.projectiveZeroSet k := by
  classical
  let w : Fin 3 → k := Quotient.out ℓ.rep
  have hw_not_span : w ∉ Submodule.span k {v₀} := fun hmem ↦
    ℓ.rep_ne_zero (Submodule.Quotient.mk_out ℓ.rep ▸ (Submodule.Quotient.mk_eq_zero _).mpr hmem)
  let Bw : k := ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)
  let z : Fin 3 → k := (-eval w Q) • v₀ + Bw • w
  have hz_ne : z ≠ 0 := secant_vector_ne_zero hQ hQ_irr hv₀ hv₀Q hw_not_span
  have hz_Q : _root_.MvPolynomial.aeval z Q = 0 := by
    rw [aeval_eq_eval]
    change eval ((-eval w Q) • v₀ + Bw • w) Q = 0
    rw [hQ.eval_smul_add_smul_two v₀ w (-eval w Q) Bw, hv₀Q]
    change (-eval w Q) ^ 2 * 0 + (-eval w Q) * Bw * Bw + Bw ^ 2 * eval w Q = 0
    ring
  exact ⟨Projectivization.mk k z hz_ne, (hQ.mem_projectiveZeroSet_mk_iff hz_ne).mpr hz_Q⟩

private lemma conicStereographicInvFun_mk_eq {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    {w : Fin 3 → k} (hw : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0) :
    let Bw : k := ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)
    let z : Fin 3 → k := (-eval w Q) • v₀ + Bw • w
    ∃ hz : z ≠ 0,
      (conicStereographicInvFun hQ hQ_irr hv₀ hv₀Q
        (Projectivization.mk k (Submodule.Quotient.mk w) hw)).val =
        Projectivization.mk k z hz := by
  intro Bw z
  have hz_ne : z ≠ 0 := secant_vector_ne_zero hQ hQ_irr hv₀ hv₀Q fun hmem ↦
    hw ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  refine ⟨hz_ne, ?_⟩
  let ℓ := Projectivization.mk k (Submodule.Quotient.mk w) hw
  let w' : Fin 3 → k := Quotient.out ℓ.rep
  obtain ⟨c_u, hc_u⟩ := Projectivization.exists_smul_eq_mk_rep k (Submodule.Quotient.mk w) hw
  set c : k := (c_u : k)
  have hmk_eq : (Submodule.Quotient.mk w' : (Fin 3 → k) ⧸ Submodule.span k {v₀}) =
      Submodule.Quotient.mk (c • w) := by
    rw [Submodule.Quotient.mk_out ℓ.rep, Submodule.Quotient.mk_smul, ← Units.smul_def]
    exact hc_u.symm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hmk_eq)
  have hw'_eq : w' = a • v₀ + c • w := _root_.funext fun i ↦ by
    have hi := congr_fun ha.symm i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hBw' : ∑ r : Fin 3, w' r * eval v₀ (pderiv r Q) = c * Bw := by
    rw [hw'_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hQ.sum_mul_eval_pderiv_eq_zero hv₀Q, mul_zero, zero_add]
  have hw'Q : eval w' Q = a * c * Bw + c ^ 2 * eval w Q := by
    rw [hw'_eq, hQ.eval_smul_add_smul_two v₀ w a c, hv₀Q]
    change a ^ 2 * 0 + a * c * Bw + c ^ 2 * eval w Q = _; ring
  have hz'_eq : (-eval w' Q) • v₀ + (∑ r : Fin 3, w' r * eval v₀ (pderiv r Q)) • w' =
      (c ^ 2) • z := _root_.funext fun i ↦ by
    rw [hBw', hw'Q, hw'_eq]; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  dsimp [conicStereographicInvFun]
  exact (Projectivization.mk_eq_mk_iff' k _ _ _ hz_ne).mpr ⟨c ^ 2, hz'_eq.symm⟩

/-- **Stereographic line-pencil bijection on a smooth projective conic.** Over any field `k`
(including `char(k) = 2`), stereographic projection from a smooth `k`-rational point `[v₀]` on an
irreducible homogeneous conic `Q` identifies `Q.projectiveZeroSet k` with
`Projectivization k ((Fin 3 → k) ⧸ Submodule.span k {v₀})`. -/
noncomputable def IsHomogeneous.conicStereographicEquiv {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    Q.projectiveZeroSet k ≃ Projectivization k ((Fin 3 → k) ⧸ Submodule.span k {v₀}) where
  toFun := conicStereographicToFun hQ hv₀ hv₀Q hsm
  invFun := conicStereographicInvFun hQ hQ_irr hv₀ hv₀Q
  left_inv p := by
    classical
    apply Subtype.ext
    by_cases hp : (Submodule.Quotient.mk p.val.rep : (Fin 3 → k) ⧸ Submodule.span k {v₀}) = 0
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hp)
      rw [show conicStereographicToFun hQ hv₀ hv₀Q hsm p = hQ.conicTangentDirection hv₀ hv₀Q hsm by
        dsimp [conicStereographicToFun]; rw [dite_eq_left hp]]
      set τ := hQ.conicTangentDirection hv₀ hv₀Q hsm
      let w : Fin 3 → k := Quotient.out τ.rep
      have hw_mk : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) = τ.rep :=
        Submodule.Quotient.mk_out τ.rep
      have hw_ne : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0 :=
        hw_mk ▸ τ.rep_ne_zero
      have hτ_eq : Projectivization.mk k (Submodule.Quotient.mk w) hw_ne = τ := by simp [hw_mk]
      obtain ⟨hz, hz_eq⟩ := conicStereographicInvFun_mk_eq hQ hQ_irr hv₀ hv₀Q hw_ne
      rw [← hτ_eq, hz_eq, ← p.val.mk_rep,
        (Projectivization.mk_eq_mk_iff' k _ _ p.val.rep_ne_zero hv₀).mpr ⟨c, hc⟩]
      exact (Projectivization.mk_eq_mk_iff' k _ _ hz hv₀).mpr
        ⟨-eval w Q, by simp [(hQ.mk_eq_conicTangentDirection_iff hv₀ hv₀Q hsm hw_ne).mp hτ_eq]⟩
    · rw [show conicStereographicToFun hQ hv₀ hv₀Q hsm p =
          Projectivization.mk k (Submodule.Quotient.mk p.val.rep) hp by
        simp [conicStereographicToFun, hp]]
      obtain ⟨hz, hz_eq⟩ := conicStereographicInvFun_mk_eq hQ hQ_irr hv₀ hv₀Q hp
      have hpQ : eval p.val.rep Q = 0 := by
        simpa using (hQ.mem_projectiveZeroSet_iff_aeval_rep p.val).mp p.property
      rw [hz_eq]; conv_rhs => rw [← p.val.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' k _ _ hz p.val.rep_ne_zero).mpr
        ⟨∑ r : Fin 3, p.val.rep r * eval v₀ (pderiv r Q), by simp [hpQ]⟩
  right_inv ℓ := by
    classical
    induction ℓ using Projectivization.ind with | h q hq =>
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨hz, hz_eq⟩ := conicStereographicInvFun_mk_eq hQ hQ_irr hv₀ hv₀Q hq
    set inv_pt := conicStereographicInvFun hQ hQ_irr hv₀ hv₀Q
      (Projectivization.mk k (Submodule.Quotient.mk w) hq)
    obtain ⟨c_u, hc_u⟩ := Projectivization.exists_smul_eq_mk_rep k _ hz
    have hquot_rep : (Submodule.Quotient.mk inv_pt.val.rep :
        (Fin 3 → k) ⧸ Submodule.span k {v₀}) =
        ((c_u : k) * ∑ r : Fin 3, w r * eval v₀ (pderiv r Q)) • Submodule.Quotient.mk w := by
      rw [show inv_pt.val = _ from hz_eq, ← hc_u, Units.smul_def, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span rfl), smul_zero, zero_add,
        smul_smul]
    by_cases hBw : ∑ r : Fin 3, w r * eval v₀ (pderiv r Q) = 0
    · have hquot0 : (Submodule.Quotient.mk inv_pt.val.rep :
          (Fin 3 → k) ⧸ Submodule.span k {v₀}) = 0 := by rw [hquot_rep, hBw, mul_zero, zero_smul]
      dsimp [conicStereographicToFun]; rw [dite_eq_left hquot0]
      exact ((hQ.mk_eq_conicTangentDirection_iff hv₀ hv₀Q hsm hq).mpr hBw).symm
    · have hquot_ne : (Submodule.Quotient.mk inv_pt.val.rep :
          (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0 :=
        hquot_rep ▸ smul_ne_zero (mul_ne_zero c_u.ne_zero hBw) hq
      dsimp [conicStereographicToFun]; rw [dite_eq_right hquot_ne]
      exact (Projectivization.mk_eq_mk_iff' k _ _ hquot_ne hq).mpr ⟨_, hquot_rep.symm⟩

@[simp, grind =] theorem IsHomogeneous.conicStereographicEquiv_apply_secant {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0)
    {w : Fin 3 → k} (hw : w ≠ 0) (hwQ : _root_.MvPolynomial.aeval w Q = 0)
    (hw_sec : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0) :
    hQ.conicStereographicEquiv hQ_irr hv₀ hv₀Q hsm
        ⟨Projectivization.mk k w hw, (hQ.mem_projectiveZeroSet_mk_iff hw).mpr hwQ⟩ =
      Projectivization.mk k (Submodule.Quotient.mk w) hw_sec := by
  classical
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k w hw
  have hq_rep : (Submodule.Quotient.mk (Projectivization.mk k w hw).rep :
      (Fin 3 → k) ⧸ Submodule.span k {v₀}) = (c : k) • Submodule.Quotient.mk w := by
    rw [← hc, Units.smul_def, Submodule.Quotient.mk_smul]
  have hq_ne : (Submodule.Quotient.mk (Projectivization.mk k w hw).rep :
      (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0 := hq_rep ▸ smul_ne_zero c.ne_zero hw_sec
  change conicStereographicToFun hQ hv₀ hv₀Q hsm _ = _
  dsimp [conicStereographicToFun]; rw [dite_eq_right hq_ne]
  exact (Projectivization.mk_eq_mk_iff' k _ _ hq_ne hw_sec).mpr ⟨c, hq_rep.symm⟩

@[simp, grind =] theorem IsHomogeneous.conicStereographicEquiv_apply_basepoint {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    hQ.conicStereographicEquiv hQ_irr hv₀ hv₀Q hsm
        ⟨Projectivization.mk k v₀ hv₀,
          (hQ.mem_projectiveZeroSet_mk_iff hv₀).mpr (by simpa using hv₀Q)⟩ =
      hQ.conicTangentDirection hv₀ hv₀Q hsm := by
  classical
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k v₀ hv₀
  have hq0 : (Submodule.Quotient.mk (Projectivization.mk k v₀ hv₀).rep :
      (Fin 3 → k) ⧸ Submodule.span k {v₀}) = 0 := by
    rw [← hc, Units.smul_def, Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span rfl), smul_zero]
  change conicStereographicToFun hQ hv₀ hv₀Q hsm _ = _
  dsimp [conicStereographicToFun]; rw [dite_eq_left hq0]

/-- For any coset direction `[w̄] ≠ 0`, the inverse stereographic map returns the projective point
spanned by `(-eval w Q) • v₀ + (∑ r, w r * eval v₀ (pderiv r Q)) • w`. -/
theorem IsHomogeneous.exists_coe_conicStereographicEquiv_symm_mk {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0)
    {w : Fin 3 → k} (hw : (Submodule.Quotient.mk w : (Fin 3 → k) ⧸ Submodule.span k {v₀}) ≠ 0) :
    ∃ hz : (-eval w Q) • v₀ + (∑ r : Fin 3, w r * eval v₀ (pderiv r Q)) • w ≠ 0,
      ((hQ.conicStereographicEquiv hQ_irr hv₀ hv₀Q hsm).symm
        (Projectivization.mk k (Submodule.Quotient.mk w) hw) : Projectivization k (Fin 3 → k)) =
        Projectivization.mk k ((-eval w Q) • v₀ + (∑ r : Fin 3, w r * eval v₀ (pderiv r Q)) • w)
          hz :=
  conicStereographicInvFun_mk_eq hQ hQ_irr hv₀ hv₀Q hw

/-- **Stereographic equivalence between a smooth projective conic with a rational point and
`ℙ¹(k)`.** Over any field `k`, an irreducible homogeneous conic `Q ∈ k[X_0, X_1, X_2]` with a
smooth `k`-rational point `[v₀]` stands in bijection with `Projectivization k (Fin 2 → k)`. -/
noncomputable def IsHomogeneous.conicEquivProjectiveLine {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (hQ_irr : _root_.Irreducible Q)
    {v₀ : Fin 3 → k} (hv₀ : v₀ ≠ 0) (hv₀Q : eval v₀ Q = 0)
    (hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0) :
    Q.projectiveZeroSet k ≃ Projectivization k (Fin 2 → k) := by
  let eW : ((Fin 3 → k) ⧸ Submodule.span k {v₀}) ≃ₗ[k] (Fin 2 → k) :=
    LinearEquiv.ofFinrankEq _ _
      ((finrank_quotient_span_singleton_fin_three hv₀).trans (Module.finrank_fin_fun k).symm)
  refine (hQ.conicStereographicEquiv hQ_irr hv₀ hv₀Q hsm).trans
    { toFun := Projectivization.map eW.toLinearMap eW.injective
      invFun := Projectivization.map eW.symm.toLinearMap eW.symm.injective
      left_inv := fun x ↦ by
        induction x using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk]
      right_inv := fun x ↦ by
        induction x using Projectivization.ind with | h _ _ => simp [Projectivization.map_mk] }

/-- Over any field `k`, a homogeneous quadratic polynomial `Q ∈ k[X_0, X_1, X_2]` with a
nonsingular geometric cone away from the origin is absolutely irreducible. -/
theorem IsHomogeneous.isAbsolutelyIrreducible_of_conic {k : Type*} [Field k]
    {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) [Q.HasNonsingularCone] :
    Q.IsAbsolutelyIrreducible :=
  HasNonsingularCone.isAbsolutelyIrreducible (n := 2) le_rfl (by omega) hQ

/-- **Chevalley–Warning existence of rational points on projective conics.** Over any finite field
`Fq`, every homogeneous quadratic polynomial `Q ∈ Fq[X_0, X_1, X_2]` admits at least one
`Fq`-rational projective point (`(Q.projectiveZeroSet Fq).Nonempty`). -/
theorem IsHomogeneous.nonempty_projectiveZeroSet_of_conic {Fq : Type*} [Field Fq] [Finite Fq]
    {Q : MvPolynomial (Fin 3) Fq} (hQ : Q.IsHomogeneous 2) :
    (Q.projectiveZeroSet Fq).Nonempty := by
  classical
  have : Fintype Fq := Fintype.ofFinite Fq
  obtain ⟨p, _, ⟨_, hp_prime, _⟩⟩ := FiniteField.card' Fq
  have hdeg_lt : Q.totalDegree < Fintype.card (Fin 3) := by
    have := hQ.totalDegree_le; rw [Fintype.card_fin]; omega
  have hdvd : p ∣ Fintype.card {x : Fin 3 → Fq // eval x Q = 0} :=
    char_dvd_card_solutions p hdeg_lt
  have h0_mem : eval (0 : Fin 3 → Fq) Q = 0 := by
    simpa using hQ.eval_smul (0 : Fq) (0 : Fin 3 → Fq)
  have hgt_one : 1 < Fintype.card {x : Fin 3 → Fq // eval x Q = 0} :=
    lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨⟨0, h0_mem⟩⟩) hdvd)
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hgt_one
  by_cases hx0 : x.val = 0
  · have hy0 : y.val ≠ 0 := fun h0 ↦ hxy (Subtype.ext (hx0.trans h0.symm))
    exact ⟨Projectivization.mk Fq y.val hy0,
      (hQ.mem_projectiveZeroSet_mk_iff hy0).mpr (by simpa using y.property)⟩
  · exact ⟨Projectivization.mk Fq x.val hx0,
      (hQ.mem_projectiveZeroSet_mk_iff hx0).mpr (by simpa using x.property)⟩

/-- **Exact finite-field point count on a smooth projective conic (`projectiveZeroSet` form).**
Over a finite field `Fq` of cardinality `q`, every homogeneous degree-`2` polynomial
`Q ∈ Fq[X_0, X_1, X_2]` with a nonsingular geometric cone away from the origin satisfies
`Nat.card (Q.projectiveZeroSet Fq) = Nat.card Fq + 1`. -/
theorem IsHomogeneous.natCard_projectiveZeroSet_conic_eq {Fq : Type*} [Field Fq] [Finite Fq]
    {Q : MvPolynomial (Fin 3) Fq} (hQ : Q.IsHomogeneous 2) [hcone : Q.HasNonsingularCone] :
    Nat.card (Q.projectiveZeroSet Fq) = Nat.card Fq + 1 := by
  have hQ_irr : _root_.Irreducible Q := (hQ.isAbsolutelyIrreducible_of_conic).irreducible
  obtain ⟨p₀, hp₀⟩ := hQ.nonempty_projectiveZeroSet_of_conic
  set v₀ : Fin 3 → Fq := p₀.rep
  have hv₀ : v₀ ≠ 0 := p₀.rep_ne_zero
  have hv₀Q : eval v₀ Q = 0 := by simpa using (hQ.mem_projectiveZeroSet_iff_aeval_rep p₀).mp hp₀
  have hsm : ∃ r : Fin 3, eval v₀ (pderiv r Q) ≠ 0 := by
    let Ω := AlgebraicClosure Fq
    let vΩ : Fin 3 → Ω := fun i ↦ algebraMap Fq Ω (v₀ i)
    have hvΩ : vΩ ≠ 0 := fun h0 ↦ hv₀ (_root_.funext fun i ↦
      (algebraMap Fq Ω).injective (by simpa [vΩ] using congr_fun h0 i))
    have hev_Ω (P : MvPolynomial (Fin 3) Fq) (hP0 : eval v₀ P = 0) :
        _root_.MvPolynomial.aeval vΩ P = 0 := by
      simpa [vΩ, aeval_def, eval_eq, eval₂_eq, map_sum, map_mul, map_prod, map_pow] using
        congrArg (algebraMap Fq Ω) hP0
    obtain ⟨r, hr⟩ := hcone.exists_aeval_pderiv_ne_zero Ω vΩ hvΩ (hev_Ω Q hv₀Q)
    exact ⟨r, fun hr0 ↦ hr (hev_Ω (pderiv r Q) hr0)⟩
  rw [Nat.card_congr (hQ.conicEquivProjectiveLine hQ_irr hv₀ hv₀Q hsm),
    Projectivization.card_of_finrank_two Fq (Fin 2 → Fq) (Module.finrank_fin_fun Fq)]

end SmoothConicStereographic
end MvPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveHypersurface

/-- **Exact finite-field rational point count on a smooth projective conic scheme.**
Over a finite field `Fq`, for any homogeneous degree-`2` polynomial `Q ∈ Fq[X_0, X_1, X_2]` with a
nonsingular geometric cone away from the origin,
`(projectiveHypersurface hQ ↘ Spec (.of Fq)).numberOfRationalPoints Fq = Nat.card Fq + 1`. -/
theorem numberOfRationalPoints_conic_eq {Fq : Type*} [Field Fq] [Finite Fq]
    {Q : MvPolynomial (Fin 3) Fq} (hQ : Q.IsHomogeneous 2) [Q.HasNonsingularCone] :
    (projectiveHypersurface hQ ↘ AlgebraicGeometry.Spec (.of Fq)).numberOfRationalPoints Fq =
      Nat.card Fq + 1 := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet hQ Fq,
    hQ.natCard_projectiveZeroSet_conic_eq]

end TauCeti.AlgebraicGeometry.projectiveHypersurface

/-! ### 4. Singular conic comparison witnesses -/

namespace MvPolynomial
section SingularConicComparison

/-- **Singular conic comparison 1 (split nodal conic `X_0 X_1 = 0`).**
Over any finite field `Fq` of cardinality `q`, the split nodal conic
`X 0 * X 1 ∈ Fq[X_0, X_1, X_2]` has `2 * q + 1` projective zeros in `ℙ²(Fq)`. -/
theorem natCard_projectiveZeroSet_X_zero_mul_X_one (Fq : Type*) [Field Fq] [Finite Fq] :
    Nat.card ((X 0 * X 1 : MvPolynomial (Fin 3) Fq).projectiveZeroSet Fq) =
      2 * Nat.card Fq + 1 := by
  rw [((isHomogeneous_X Fq (0 : Fin 3)).mul
    (isHomogeneous_X Fq (1 : Fin 3))).natCard_projectiveZeroSet_eq_add Fq 0,
    show TauCeti.dehomogenize 0 (X 0 * X 1 : MvPolynomial (Fin 3) Fq) = X 0 by
      rw [map_mul, TauCeti.dehomogenize_X, TauCeti.dehomogenize_X]; simp,
    show TauCeti.restrictCoordZero 0 (X 0 * X 1 : MvPolynomial (Fin 3) Fq) = 0 by
      rw [map_mul, TauCeti.restrictCoordZero_X]; simp,
    projectiveZeroSet_zero, Nat.card_coe_set_eq, Set.ncard_univ,
    Projectivization.card_of_finrank_two Fq (Fin 2 → Fq) (Module.finrank_fin_fun Fq)]
  have hchart : Nat.card {a : Fin 2 → Fq //
      _root_.MvPolynomial.aeval a (X 0 : MvPolynomial (Fin 2) Fq) = 0} = Nat.card Fq :=
    Nat.card_congr
      { toFun := fun a ↦ a.val 1
        invFun := fun b ↦ ⟨![0, b], by simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (_root_.funext fun i ↦ by
          have ha0 : a 0 = 0 := by simpa using ha
          fin_cases i <;> simp [ha0])
        right_inv := fun _ ↦ rfl }
  rw [hchart]; omega

/-- **Singular conic comparison 2 (double line `X_0^2 = 0`).**
Over any finite field `Fq` of cardinality `q`, the non-reduced double line
`X 0 ^ 2 ∈ Fq[X_0, X_1, X_2]` has `q + 1` projective zeros in `ℙ²(Fq)`. -/
theorem natCard_projectiveZeroSet_X_zero_sq (Fq : Type*) [Field Fq] [Finite Fq] :
    Nat.card ((X 0 ^ 2 : MvPolynomial (Fin 3) Fq).projectiveZeroSet Fq) = Nat.card Fq + 1 := by
  rw [sq, (isHomogeneous_X Fq (0 : Fin 3)).projectiveZeroSet_mul Fq (isHomogeneous_X Fq 0),
    Set.union_self, natCard_projectiveZeroSet_X_zero Fq 2]
  simp [Finset.sum_range_succ, add_comm]

/-- **Singular conic comparison 3 (conjugate-line conic `X_0^2 + u X_0 X_1 + w X_1^2 = 0`).**
Over any field `k` (in particular any finite field `Fq`), if `T^2 + u T + w ∈ k[T]` is irreducible,
then the conjugate-line conic `X 0 ^ 2 + C u * X 0 * X 1 + C w * X 1 ^ 2 ∈ k[X_0, X_1, X_2]` has
`[0 : 0 : 1]` as its unique `k`-rational projective point (`Nat.card = 1`). -/
theorem natCard_projectiveZeroSet_conjugateLineConic {k : Type*} [Field k] {u w : k}
    (hirr : _root_.Irreducible
      (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C w)) :
    Nat.card ((X 0 ^ 2 + C u * X 0 * X 1 + C w * X 1 ^ 2 :
      MvPolynomial (Fin 3) k).projectiveZeroSet k) = 1 := by
  set C_form : MvPolynomial (Fin 3) k := X 0 ^ 2 + C u * X 0 * X 1 + C w * X 1 ^ 2
  have hhom : C_form.IsHomogeneous 2 :=
    ((isHomogeneous_X_pow (R := k) (0 : Fin 3) 2).add
      (by simpa [mul_assoc] using
        (isHomogeneous_C_mul_X u (0 : Fin 3)).mul (isHomogeneous_X k 1))).add
      (by simpa using (isHomogeneous_C (Fin 3) w).mul (isHomogeneous_X_pow (1 : Fin 3) 2))
  set p_quad : Polynomial k := Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C w
  have hp_deg : p_quad.natDegree = 2 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp)))
    (by simp [p_quad])
  let v₀ : Fin 3 → k := ![0, 0, 1]
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := k) (by simpa [v₀] using congr_fun h0 2)
  have : Unique (C_form.projectiveZeroSet k) :=
    { default := ⟨Projectivization.mk k v₀ hv₀,
        (hhom.mem_projectiveZeroSet_mk_iff hv₀).mpr (by simp [C_form, v₀])⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        induction x using Projectivization.ind with | h v hv =>
        have hvC : eval v C_form = 0 := by simpa using (hhom.mem_projectiveZeroSet_mk_iff hv).mp hx
        simp only [C_form, map_add, map_mul, map_pow, eval_X, eval_C] at hvC
        have hv1 : v 1 = 0 := by
          by_contra hv1
          have ht : p_quad.eval (v 0 / v 1) = 0 := by
            simp only [p_quad, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
              Polynomial.eval_X, Polynomial.eval_C]; field_simp [hv1]; linear_combination hvC
          have h1 : p_quad.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
            (Polynomial.degree_eq_one_of_irreducible_of_root hirr ht)
          omega
        have hv0 : v 0 = 0 := by rw [hv1] at hvC; simpa using hvC
        exact (Projectivization.mk_eq_mk_iff' k v v₀ hv hv₀).mpr ⟨v 2,
          _root_.funext fun i ↦ by fin_cases i <;> simp [v₀, hv0, hv1]⟩ }
  exact Nat.card_unique

end SingularConicComparison
end MvPolynomial
end
