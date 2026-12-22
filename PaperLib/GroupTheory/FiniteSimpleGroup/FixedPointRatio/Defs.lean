module

public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import PaperLib.GroupTheory.Perm.PermutationBase.FixedPointRatio
public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Permutation Equivalences, Projective Semilinear Actions, and Fixed-Point-Ratio Action Models

This module provides the foundational permutation-group definitions and theorems (proved under
standard Lean axioms) for fixed-point-ratio bounds on finite primitive and $2$-transitive
permutation groups:

1. **Permutation equivalence transfer (`MulAction.IsPermActionEquiv`)**: transfer APIs for
   `MulAction.fixedPointRatio`, multiple pretransitivity, preprimitivity, faithfulness, and
   containment of `alternatingGroup`.
2. **Projective action of $\mathrm{P\Gamma L}_d(K)$ on $\mathbb{P}_K(K^d)$**: semilinear action of
   `Matrix.GammaLinearGroup d K` and quotient action of `Matrix.ProjectiveGammaLinearGroup d K` on
   `Projectivization K (Fin d → K)`, faithfulness for $d \ge 2$, canonical embedding of
   `Matrix.ProjectiveSpecialLinearGroup`, and isomorphism `equivPGL` with
   `Matrix.ProjGenLinGroup (Fin d) K` when `RingAut K` is a subsingleton.
3. **Symplectic quadratic forms over $\mathbb{F}_2$ and $\mathrm{O}^\varepsilon_{2m}(2)$**:
   hyperbolic ($\varepsilon = \mathrm{true}$) and elliptic ($\varepsilon = \mathrm{false}$)
   quadratic forms `Matrix.SymplecticGroup.symplecticStandardQuad` polarizing to `stdSympForm`,
   their orthogonal subgroups `Matrix.SymplecticGroup.symplecticOrthogonalSubgroup` inside
   $\mathrm{Sp}_{2m}(2)$, and exact cardinalities at $m = 1$.
4. **Alternating product/subset actions, $2$-transitive collapse, and Cameron Table 7.4 actions**:
   `MulAction.IsAltProductAction`, `MulAction.IsAltSubsetAction`, collapse of $2$-pretransitive
   product and subset actions to natural alternating containment, and the full action-level
   predicate `MulAction.IsAlmostSimpleTwoTransitiveAction`.

## Main declarations

- `MulAction.IsPermActionEquiv.fixedPointRatio_eq`,
  `MulAction.IsPermActionEquiv.isMultiplyPretransitive_iff`,
  `MulAction.IsPermActionEquiv.isPreprimitive_iff`,
  `MulAction.IsPermActionEquiv.faithfulSMul_iff`,
  `MulAction.isPermActionEquiv_range_toPermHom`,
  `MulAction.IsPermActionEquiv.alternatingGroup_le_range`.
- `Matrix.instMulActionGammaLinearGroupProjectivization`,
  `Matrix.instMulActionProjectiveGammaLinearGroupProjectivization`,
  `Matrix.ProjectiveGammaLinearGroup.mk_smul_mk`,
  `Matrix.ProjectiveGammaLinearGroup.linearToProjectiveGamma_smul_mk`,
  `Matrix.ProjectiveGammaLinearGroup.faithfulSMul`,
  `Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear`,
  `Matrix.ProjectiveGammaLinearGroup.equivPGL`,
  `Matrix.ProjectiveGammaLinearGroup.isPermActionEquiv_pgl`.
- `Matrix.SymplecticGroup.symplecticStandardQuad`,
  `Matrix.SymplecticGroup.polar_symplecticStandardQuad`,
  `Matrix.SymplecticGroup.symplecticOrthogonalSubgroup`,
  `Matrix.SymplecticGroup.mem_symplecticOrthogonalSubgroup_iff`,
  `Matrix.SymplecticGroup.natCard_symplecticOrthogonalSubgroup_true_one`,
  `Matrix.SymplecticGroup.natCard_symplecticOrthogonalSubgroup_false_one`.
- `MulAction.IsAltProductAction`, `MulAction.IsAltSubsetAction`,
  `MulAction.IsAltSubsetAction.isAltProductAction`,
  `MulAction.alternatingGroup_le_range_of_twoPretransitive_of_isAltSubsetAction`,
  `MulAction.alternatingGroup_le_range_of_twoPretransitive_of_isAltProductAction`,
  `MulAction.IsAlmostSimpleTwoTransitiveAction`.

## References

* Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete
  Classification*, arXiv:2608.12526 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Permutation-equivalence transfer API (`MulAction.IsPermActionEquiv`) -/

namespace MulAction

section PermActionEquivTransfer

variable {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁] [Group G₂] [MulAction G₂ Ω₂]

/-- A permutation equivalence induces a group isomorphism preserving
`PaperLib.MulAction.fixedPointRatio` at every element. -/
theorem IsPermActionEquiv.fixedPointRatio_eq (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    ∃ φ : G₁ ≃* G₂, ∀ x : G₁,
      PaperLib.MulAction.fixedPointRatio G₁ Ω₁ x =
        PaperLib.MulAction.fixedPointRatio G₂ Ω₂ (φ x) := by
  obtain ⟨φ, e, heq⟩ := h
  exact ⟨φ, PaperLib.MulAction.fixedPointRatio_congr φ e heq⟩

/-- Permutationally equivalent actions have the same $n$-pretransitivity for every
$n \in \mathbb{N}$. -/
theorem IsPermActionEquiv.isMultiplyPretransitive_iff (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂)
    {n : ℕ} :
    IsMultiplyPretransitive G₁ Ω₁ n ↔ IsMultiplyPretransitive G₂ Ω₂ n := by
  obtain ⟨φ, e, heq⟩ := h
  let f : Ω₁ →ₑ[φ] Ω₂ := ⟨e, heq⟩
  exact IsPretransitive.of_embedding_congr (f := f) φ.surjective e.bijective

/-- Permutationally equivalent actions are simultaneously preprimitive. -/
theorem IsPermActionEquiv.isPreprimitive_iff (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    IsPreprimitive G₁ Ω₁ ↔ IsPreprimitive G₂ Ω₂ := by
  obtain ⟨φ, e, heq⟩ := h
  let f : Ω₁ →ₑ[φ] Ω₂ := ⟨e, heq⟩
  exact isPreprimitive_congr (f := f) φ.surjective e.bijective

/-- Permutationally equivalent actions are simultaneously faithful. -/
theorem IsPermActionEquiv.faithfulSMul_iff (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    FaithfulSMul G₁ Ω₁ ↔ FaithfulSMul G₂ Ω₂ := by
  obtain ⟨φ, e, heq⟩ := h
  refine ⟨fun h₁ ↦ ⟨fun {a b} hab ↦ ?_⟩, fun h₂ ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  · refine φ.symm.injective (h₁.eq_of_smul_eq_smul fun ω ↦ e.injective ?_)
    rw [heq, heq, φ.apply_symm_apply, φ.apply_symm_apply, hab]
  · exact φ.injective (h₂.eq_of_smul_eq_smul fun ω₂ ↦ by
      have hω := congrArg e (hab (e.symm ω₂))
      rwa [heq, heq, e.apply_symm_apply] at hω)

/-- Transporting containment of `alternatingGroup` in the permutation image across
`IsPermActionEquiv`. -/
theorem IsPermActionEquiv.alternatingGroup_le_range [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂]
    [DecidableEq Ω₂] (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂)
    (halt : alternatingGroup Ω₂ ≤ (toPermHom G₂ Ω₂).range) :
    alternatingGroup Ω₁ ≤ (toPermHom G₁ Ω₁).range := by
  obtain ⟨φ, e, heq⟩ := h
  intro σ hσ
  have hσ₂ : e.permCongr σ ∈ alternatingGroup Ω₂ := by
    rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
    rw [Equiv.Perm.sign_permCongr, hσ]
  obtain ⟨g₂, hg₂⟩ := halt hσ₂
  refine ⟨φ.symm g₂, Equiv.ext fun ω ↦ e.injective ?_⟩
  change e (φ.symm g₂ • ω) = e (σ ω)
  rw [heq, φ.apply_symm_apply]
  change toPermHom G₂ Ω₂ g₂ (e ω) = e (σ ω)
  rw [hg₂, Equiv.permCongr_apply, e.symm_apply_apply]

end PermActionEquivTransfer

/-- Every faithful group action $(G, \Omega)$ is permutationally equivalent to its permutation-image
subgroup `(MulAction.toPermHom G Ω).range` acting naturally on $\Omega$. -/
theorem isPermActionEquiv_range_toPermHom (G Ω : Type*) [Group G] [MulAction G Ω]
    [FaithfulSMul G Ω] :
    IsPermActionEquiv G Ω (toPermHom G Ω).range Ω :=
  ⟨MulEquiv.ofBijective (toPermHom G Ω).rangeRestrict
    ⟨fun _ _ h ↦ toPerm_injective (congrArg Subtype.val h),
      (toPermHom G Ω).rangeRestrict_surjective⟩,
    Equiv.refl Ω, fun _ _ ↦ rfl⟩

end MulAction

/-! ### Section 2: Projective action of `ProjectiveGammaLinearGroup d K` on `ℙ K (Fin d → K)` -/

namespace Matrix

section ProjectiveGammaAction

/-- The semilinear action of `GammaLinearGroup d K` preserves the zero vector of $K^d$. -/
@[simp, grind =]
theorem gammaLinearGroup_smul_zero {d : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup d K) :
    g • (0 : Fin d → K) = 0 := by
  simpa only [zero_smul, map_zero] using gammaLinearGroup_smul_scalar g 0 (0 : Fin d → K)

/-- Nonzero vectors in $K^d$ remain nonzero under the semilinear action of `GammaLinearGroup d K`.
-/
theorem gammaLinearGroup_smul_ne_zero {d : ℕ} {K : Type*} [CommRing K] (g : GammaLinearGroup d K)
    {v : Fin d → K} (hv : v ≠ 0) : g • v ≠ 0 := fun h0 ↦
  hv (by simpa only [inv_smul_smul, gammaLinearGroup_smul_zero] using congrArg (g⁻¹ • ·) h0)

/-- Canonical projective semilinear `MulAction` of $\Gamma\mathrm{L}_d(K)$ on
$\mathbb{P}_K(K^d)$. -/
instance instMulActionGammaLinearGroupProjectivization (d : ℕ) (K : Type*) [Field K] :
    MulAction (GammaLinearGroup d K) (Projectivization K (Fin d → K)) where
  smul g := Projectivization.lift
    (fun v ↦ Projectivization.mk K (g • v.val) (gammaLinearGroup_smul_ne_zero g v.property))
    fun a b t hab ↦ (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨g.right t, by rw [← gammaLinearGroup_smul_scalar, ← hab]⟩
  one_smul x := by
    induction x using Projectivization.ind with | h v hv =>
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, one_smul]⟩
  mul_smul g₁ g₂ x := by
    induction x using Projectivization.ind with | h v hv =>
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, mul_smul]⟩

/-- Evaluation of the `GammaLinearGroup` action on `Projectivization.mk`. -/
@[simp, grind =]
theorem GammaLinearGroup.smul_mk {d : ℕ} {K : Type*} [Field K] (g : GammaLinearGroup d K)
    {v : Fin d → K} (hv : v ≠ 0) :
    g • Projectivization.mk K v hv =
      Projectivization.mk K (g • v) (gammaLinearGroup_smul_ne_zero g hv) := rfl

/-- Scalar elements `scalarToGammaLinear d K u` act trivially on $\mathbb{P}_K(K^d)$. -/
@[simp, grind =]
theorem scalarToGammaLinear_smul_projectivization {d : ℕ} {K : Type*} [Field K] (u : Kˣ)
    (x : Projectivization K (Fin d → K)) :
    scalarToGammaLinear d K u • x = x := by
  induction x using Projectivization.ind with | h v hv =>
  rw [GammaLinearGroup.smul_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨u, (scalarToGammaLinear_smul u v).symm⟩

/-- The scalar subgroup `gammaScalarSubgroup d K` lies in the kernel of the permutation action of
`GammaLinearGroup d K` on `Projectivization K (Fin d → K)`. -/
theorem gammaScalarSubgroup_le_ker_toPermHom (d : ℕ) (K : Type*) [Field K] :
    gammaScalarSubgroup d K ≤
      (MulAction.toPermHom (GammaLinearGroup d K) (Projectivization K (Fin d → K))).ker := by
  intro g hg
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, scalarToGammaLinear d K u = g := hg
  rw [MonoidHom.mem_ker]
  ext x
  exact scalarToGammaLinear_smul_projectivization u x

/-- Induced permutation representation of $\mathrm{P\Gamma L}_d(K)$ on $\mathbb{P}_K(K^d)$. -/
def ProjectiveGammaLinearGroup.toPermHom (d : ℕ) (K : Type*) [Field K] :
    ProjectiveGammaLinearGroup d K →* Equiv.Perm (Projectivization K (Fin d → K)) :=
  QuotientGroup.lift (gammaScalarSubgroup d K)
    (MulAction.toPermHom (GammaLinearGroup d K) (Projectivization K (Fin d → K)))
    (gammaScalarSubgroup_le_ker_toPermHom d K)

/-- Canonical `MulAction` of $\mathrm{P\Gamma L}_d(K)$ on $\mathbb{P}_K(K^d)$, factored from
$\Gamma\mathrm{L}_d(K)$ via `QuotientGroup.lift` and `MulAction.compHom`. -/
instance instMulActionProjectiveGammaLinearGroupProjectivization (d : ℕ) (K : Type*) [Field K] :
    MulAction (ProjectiveGammaLinearGroup d K) (Projectivization K (Fin d → K)) :=
  MulAction.compHom (Projectivization K (Fin d → K)) (ProjectiveGammaLinearGroup.toPermHom d K)

/-- Linear automorphisms embedded via `linearToGammaLinear` act on $K^d$ by the standard
$\mathrm{GL}_d(K)$ scalar action. -/
@[simp, grind =]
theorem linearToGammaLinear_smul_eq {d : ℕ} {K : Type*} [CommRing K] (A : GL (Fin d) K)
    (v : Fin d → K) : linearToGammaLinear d K A • v = A • v := rfl

namespace ProjectiveGammaLinearGroup

/-- Quotient-map evaluation of the $\mathrm{P\Gamma L}_d(K)$ action on `Projectivization.mk`. -/
@[simp, grind =]
theorem mk_smul_mk {d : ℕ} {K : Type*} [Field K] (g : GammaLinearGroup d K) {v : Fin d → K}
    (hv : v ≠ 0) :
    mkProjectiveGammaLinear d K g • Projectivization.mk K v hv =
      Projectivization.mk K (g • v) (gammaLinearGroup_smul_ne_zero g hv) := by
  change ProjectiveGammaLinearGroup.toPermHom d K (mkProjectiveGammaLinear d K g)
    (Projectivization.mk K v hv) = _
  unfold ProjectiveGammaLinearGroup.toPermHom
  change QuotientGroup.lift (gammaScalarSubgroup d K)
    (MulAction.toPermHom (GammaLinearGroup d K) (Projectivization K (Fin d → K)))
    (gammaScalarSubgroup_le_ker_toPermHom d K) (QuotientGroup.mk' (gammaScalarSubgroup d K) g)
    (Projectivization.mk K v hv) = _
  rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk']
  rfl

/-- Coercion-coset evaluation of the $\mathrm{P\Gamma L}_d(K)$ action on `Projectivization.mk`. -/
@[simp, grind =]
theorem coe_smul_mk {d : ℕ} {K : Type*} [Field K] (g : GammaLinearGroup d K) {v : Fin d → K}
    (hv : v ≠ 0) :
    (g : ProjectiveGammaLinearGroup d K) • Projectivization.mk K v hv =
      Projectivization.mk K (g • v) (gammaLinearGroup_smul_ne_zero g hv) :=
  mk_smul_mk g hv

/-- Linear elements embedded via `linearToProjectiveGamma` act on `Projectivization.mk` by the
standard $\mathrm{GL}_d(K)$ action. -/
@[grind =]
theorem linearToProjectiveGamma_smul_mk {d : ℕ} {K : Type*} [Field K] (A : GL (Fin d) K)
    {v : Fin d → K} (hv : v ≠ 0) :
    linearToProjectiveGamma d K A • Projectivization.mk K v hv =
      Projectivization.mk K (A • v) ((smul_ne_zero_iff_ne A).mpr hv) := by
  rw [linearToProjectiveGamma_apply]
  exact mk_smul_mk (linearToGammaLinear d K A) hv

/-- For $d \ge 2$ over a field $K$, $\mathrm{P\Gamma L}_d(K)$ acts faithfully on
$\mathbb{P}_K(K^d)$. -/
theorem faithfulSMul {d : ℕ} {K : Type*} [Field K] (hd : 2 ≤ d) :
    FaithfulSMul (ProjectiveGammaLinearGroup d K) (Projectivization K (Fin d → K)) := by
  classical
  rw [faithfulSMul_iff]
  intro q hq
  induction q using QuotientGroup.induction_on with | H g =>
  suffices g ∈ gammaScalarSubgroup d K from (QuotientGroup.eq_one_iff g).mpr this
  let e : Fin d → (Fin d → K) := fun i ↦ Pi.single i 1
  have he_ne : ∀ i : Fin d, e i ≠ 0 := fun i h0 ↦
    one_ne_zero (by simpa only [e, Pi.single_eq_same, Pi.zero_apply] using congrFun h0 i)
  have hge : ∀ i : Fin d, g • e i = g.left.val.mulVec (e i) := fun i ↦ by
    rw [gammaLinearGroup_smul_def]
    congr 1; funext j; simp only [e]
    by_cases hij : j = i <;> simp [hij]
  have hex_col : ∀ i : Fin d, ∃ u : Kˣ, g • e i = (u : K) • e i := fun i ↦ by
    have hi := hq (Projectivization.mk K (e i) (he_ne i))
    rw [coe_smul_mk, Projectivization.mk_eq_mk_iff] at hi
    obtain ⟨u, hu⟩ := hi
    exact ⟨u, hu.symm⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  obtain ⟨u, hu₀⟩ := hex_col i₀
  have hu_all : ∀ i : Fin d, g • e i = (u : K) • e i := fun i ↦ by
    by_cases hii₀ : i = i₀
    · subst hii₀; exact hu₀
    · obtain ⟨ui, hui⟩ := hex_col i
      have hv_ne : e i₀ + e i ≠ 0 := fun h0 ↦
        one_ne_zero (by
          simpa only [Pi.add_apply, Pi.zero_apply, e, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hii₀), add_zero] using congrFun h0 i₀)
      have hv := hq (Projectivization.mk K (e i₀ + e i) hv_ne)
      rw [coe_smul_mk, Projectivization.mk_eq_mk_iff] at hv
      obtain ⟨w, hw⟩ := hv
      have hadd : (w : K) • (e i₀ + e i) = (u : K) • e i₀ + (ui : K) • e i := by
        rw [← Units.smul_def, hw, gammaLinearGroup_smul_add, hu₀, hui]
      have hw₀ : (w : K) = (u : K) := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hii₀), mul_one, mul_zero, add_zero] using congrFun hadd i₀
      have hwi : (w : K) = (ui : K) := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
          Pi.single_eq_of_ne hii₀, mul_one, mul_zero, zero_add] using congrFun hadd i
      rw [hui, ← hwi, hw₀]
  have hσ : g.right = 1 := by
    ext c
    have hv_ne : e i₀ + c • e i₁ ≠ 0 := fun h0 ↦
      one_ne_zero (by
        simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e, Pi.single_eq_same,
          Pi.single_eq_of_ne hi₀₁, mul_zero, add_zero] using congrFun h0 i₀)
    have hv := hq (Projectivization.mk K (e i₀ + c • e i₁) hv_ne)
    rw [coe_smul_mk, Projectivization.mk_eq_mk_iff] at hv
    obtain ⟨w, hw⟩ := hv
    have hadd : (w : K) • (e i₀ + c • e i₁) =
        (u : K) • e i₀ + g.right c • ((u : K) • e i₁) := by
      rw [← Units.smul_def, hw, gammaLinearGroup_smul_add, gammaLinearGroup_smul_scalar, hu₀,
        hu_all i₁]
    have hw₀ : (w : K) = (u : K) := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
        Pi.single_eq_of_ne hi₀₁, mul_one, mul_zero, add_zero] using congrFun hadd i₀
    have hwi₁ : (w : K) * c = g.right c * (u : K) := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
        Pi.single_eq_of_ne hi₀₁.symm, mul_one, mul_zero, zero_add] using congrFun hadd i₁
    rw [hw₀, mul_comm (g.right c)] at hwi₁
    exact (mul_left_cancel₀ u.ne_zero hwi₁).symm
  have hleft : g.left = (scalarToGammaLinear d K u).left := by
    ext r s
    have hcol := congrFun ((hge s).symm.trans (hu_all s)) r
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    change g.left.val r s = Matrix.diagonal (fun _ : Fin d ↦ (u : K)) r s
    simpa only [e, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero] using hcol
  exact ⟨u, SemidirectProduct.ext hleft.symm hσ.symm⟩

end ProjectiveGammaLinearGroup

/-- Canonical homomorphism $\mathrm{SL}_d(K) \to \mathrm{P\Gamma L}_d(K)$ obtained by composing
`SpecialLinearGroup.toGL` with `linearToProjectiveGamma`. -/
@[expose]
def SpecialLinearGroup.toProjectiveGammaLinear (d : ℕ) (K : Type*) [CommRing K] :
    SpecialLinearGroup (Fin d) K →* ProjectiveGammaLinearGroup d K :=
  (linearToProjectiveGamma d K).comp SpecialLinearGroup.toGL

/-- The kernel of `SpecialLinearGroup.toProjectiveGammaLinear` is the center of $\mathrm{SL}_d(K)$.
-/
theorem SpecialLinearGroup.toProjectiveGammaLinear_ker (d : ℕ) (K : Type*) [CommRing K] :
    (SpecialLinearGroup.toProjectiveGammaLinear d K).ker =
      Subgroup.center (SpecialLinearGroup (Fin d) K) := by
  ext A
  rw [MonoidHom.mem_ker, SpecialLinearGroup.toProjectiveGammaLinear, MonoidHom.comp_apply,
    linearToProjectiveGamma_apply]
  change QuotientGroup.mk' (gammaScalarSubgroup d K) (linearToGammaLinear d K A.toGL) = 1 ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← SpecialLinearGroup.toGL_mem_center_iff,
    GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u : Kˣ, scalarToGammaLinear d K u = linearToGammaLinear d K A.toGL := h
    exact ⟨u, (congrArg SemidirectProduct.left hu)⟩
  · exact ⟨u, SemidirectProduct.ext hu rfl⟩

/-- Canonical injective group homomorphism $\mathrm{PSL}_d(K) \to \mathrm{P\Gamma L}_d(K)$. -/
@[expose]
def ProjectiveSpecialLinearGroup.toProjectiveGammaLinear (d : ℕ) (K : Type*) [CommRing K] :
    ProjectiveSpecialLinearGroup (Fin d) K →* ProjectiveGammaLinearGroup d K :=
  QuotientGroup.lift (Subgroup.center (SpecialLinearGroup (Fin d) K))
    (SpecialLinearGroup.toProjectiveGammaLinear d K)
    (le_of_eq (SpecialLinearGroup.toProjectiveGammaLinear_ker d K).symm)

/-- Evaluation of `ProjectiveSpecialLinearGroup.toProjectiveGammaLinear` on a coset of
$\mathrm{SL}_d(K)$. -/
@[simp, grind =]
theorem ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_mk {d : ℕ} {K : Type*} [CommRing K]
    (A : SpecialLinearGroup (Fin d) K) :
    ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d K
        (A : ProjectiveSpecialLinearGroup (Fin d) K) =
      mkProjectiveGammaLinear d K (linearToGammaLinear d K A.toGL) := rfl

/-- `ProjectiveSpecialLinearGroup.toProjectiveGammaLinear` embeds $\mathrm{PSL}_d(K)$ injectively
into $\mathrm{P\Gamma L}_d(K)$. -/
theorem ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_injective (d : ℕ) (K : Type*)
    [CommRing K] :
    Function.Injective (ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d K) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr
    (SpecialLinearGroup.toProjectiveGammaLinear_ker d K).symm

/-- Compatibility of `ProjectiveSpecialLinearGroup.toProjectiveGammaLinear` with the actions of
$\mathrm{PSL}_d(K)$ and $\mathrm{P\Gamma L}_d(K)$ on $\mathbb{P}_K(K^d)$. -/
@[simp, grind =]
theorem ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_smul {d : ℕ} {K : Type*} [Field K]
    (g : ProjectiveSpecialLinearGroup (Fin d) K) (x : Projectivization K (Fin d → K)) :
    ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d K g • x = g • x := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction x using Projectivization.ind with | h v hv =>
  rw [ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_mk,
    ProjectiveGammaLinearGroup.mk_smul_mk]
  rfl

namespace ProjectiveGammaLinearGroup

section EquivPGL

/-- Left-projection homomorphism $\Gamma\mathrm{L}_d(K) \to \mathrm{GL}_d(K)$ when
`Subsingleton (RingAut K)`. -/
@[expose]
def leftHom (d : ℕ) (K : Type*) [CommRing K] [Subsingleton (RingAut K)] :
    GammaLinearGroup d K →* GL (Fin d) K where
  toFun g := g.left
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rw [SemidirectProduct.mul_left, Subsingleton.elim g₁.right 1, map_one, MulAut.one_apply]

/-- Evaluation of `ProjectiveGammaLinearGroup.leftHom`. -/
@[simp, grind =]
theorem leftHom_apply {d : ℕ} {K : Type*} [CommRing K] [Subsingleton (RingAut K)]
    (g : GammaLinearGroup d K) : leftHom d K g = g.left := rfl

/-- Canonical homomorphism $\mathrm{P\Gamma L}_d(K) \to \mathrm{PGL}_d(K)$ when
`Subsingleton (RingAut K)`. -/
def toPGL (d : ℕ) (K : Type*) [CommRing K] [Subsingleton (RingAut K)] :
    ProjectiveGammaLinearGroup d K →* ProjGenLinGroup (Fin d) K :=
  QuotientGroup.lift (gammaScalarSubgroup d K) (ProjGenLinGroup.mk.comp (leftHom d K)) fun g hg ↦ by
    obtain ⟨u, rfl⟩ : ∃ u : Kˣ, scalarToGammaLinear d K u = g := hg
    exact ProjGenLinGroup.mk_scalar u

/-- Canonical homomorphism $\mathrm{PGL}_d(K) \to \mathrm{P\Gamma L}_d(K)$. -/
def ofPGL (d : ℕ) (K : Type*) [CommRing K] :
    ProjGenLinGroup (Fin d) K →* ProjectiveGammaLinearGroup d K :=
  ProjGenLinGroup.lift (linearToProjectiveGamma d K) <| by
    ext u
    have hsc : linearToGammaLinear d K (GeneralLinearGroup.scalar (Fin d) u) =
        scalarToGammaLinear d K u := SemidirectProduct.ext rfl rfl
    change QuotientGroup.mk' (gammaScalarSubgroup d K)
      (linearToGammaLinear d K (GeneralLinearGroup.scalar (Fin d) u)) = 1
    rw [hsc, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩

/-- Evaluation of `toPGL` on `mkProjectiveGammaLinear`. -/
@[simp, grind =]
theorem toPGL_mk {d : ℕ} {K : Type*} [CommRing K] [Subsingleton (RingAut K)]
    (g : GammaLinearGroup d K) :
    toPGL d K (mkProjectiveGammaLinear d K g) = ProjGenLinGroup.mk g.left := by
  change QuotientGroup.lift _ _ _ (QuotientGroup.mk' _ g) = _
  rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk', MonoidHom.comp_apply, leftHom_apply]

/-- Evaluation of `ofPGL` on `ProjGenLinGroup.mk`. -/
@[simp, grind =]
theorem ofPGL_mk {d : ℕ} {K : Type*} [CommRing K] (A : GL (Fin d) K) :
    ofPGL d K (ProjGenLinGroup.mk A) = mkProjectiveGammaLinear d K (linearToGammaLinear d K A) := by
  change ProjGenLinGroup.lift _ _ (ProjGenLinGroup.mk A) = _
  rw [ProjGenLinGroup.lift_mk, linearToProjectiveGamma_apply]

/-- When `RingAut K` is a subsingleton (e.g. over any prime field $\mathbb{F}_p$),
$\mathrm{P\Gamma L}_d(K)$ is canonically isomorphic to `Matrix.ProjGenLinGroup (Fin d) K`
($\mathrm{PGL}_d(K)$). -/
def equivPGL (d : ℕ) (K : Type*) [CommRing K] [Subsingleton (RingAut K)] :
    ProjectiveGammaLinearGroup d K ≃* ProjGenLinGroup (Fin d) K where
  toFun := toPGL d K
  invFun := ofPGL d K
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H g =>
    have hmk : (g : ProjectiveGammaLinearGroup d K) = mkProjectiveGammaLinear d K g := rfl
    have hg : linearToGammaLinear d K g.left = g :=
      SemidirectProduct.ext rfl (Subsingleton.elim 1 g.right)
    rw [hmk, toPGL_mk, ofPGL_mk, hg]
  right_inv q := by
    induction q using ProjGenLinGroup.induction_on with | mk A =>
    rw [ofPGL_mk, toPGL_mk, linearToGammaLinear_left]
  map_mul' := map_mul (toPGL d K)

/-- Forward evaluation of `equivPGL` on `mkProjectiveGammaLinear`. -/
@[simp, grind =]
theorem equivPGL_mk {d : ℕ} {K : Type*} [CommRing K] [Subsingleton (RingAut K)]
    (g : GammaLinearGroup d K) :
    equivPGL d K (mkProjectiveGammaLinear d K g) = ProjGenLinGroup.mk g.left :=
  toPGL_mk g

/-- Inverse evaluation of `equivPGL` on `ProjGenLinGroup.mk`. -/
@[simp, grind =]
theorem equivPGL_symm_mk {d : ℕ} {K : Type*} [CommRing K] [Subsingleton (RingAut K)]
    (A : GL (Fin d) K) :
    (equivPGL d K).symm (ProjGenLinGroup.mk A) =
      mkProjectiveGammaLinear d K (linearToGammaLinear d K A) :=
  ofPGL_mk A

/-- `equivPGL` intertwines the actions of $\mathrm{P\Gamma L}_d(K)$ and $\mathrm{PGL}_d(K)$ on
$\mathbb{P}_K(K^d)$. -/
@[simp, grind =]
theorem equivPGL_smul {d : ℕ} {K : Type*} [Field K] [Subsingleton (RingAut K)]
    (g : ProjectiveGammaLinearGroup d K) (x : Projectivization K (Fin d → K)) :
    equivPGL d K g • x = g • x := by
  induction g using QuotientGroup.induction_on with | H ĝ =>
  induction x using Projectivization.ind with | h v hv =>
  have hmk : (ĝ : ProjectiveGammaLinearGroup d K) = mkProjectiveGammaLinear d K ĝ := rfl
  have hĝ : linearToGammaLinear d K ĝ.left = ĝ :=
    SemidirectProduct.ext rfl (Subsingleton.elim 1 ĝ.right)
  rw [hmk, equivPGL_mk, ← hĝ]
  rfl

/-- When `RingAut K` is a subsingleton, the actions of $\mathrm{P\Gamma L}_d(K)$ and
$\mathrm{PGL}_d(K)$ on $\mathbb{P}_K(K^d)$ are permutationally equivalent via `equivPGL`. -/
theorem isPermActionEquiv_pgl (d : ℕ) (K : Type*) [Field K] [Subsingleton (RingAut K)] :
    MulAction.IsPermActionEquiv (ProjectiveGammaLinearGroup d K) (Projectivization K (Fin d → K))
      (ProjGenLinGroup (Fin d) K) (Projectivization K (Fin d → K)) :=
  ⟨equivPGL d K, Equiv.refl _, fun g x ↦ (equivPGL_smul g x).symm⟩

end EquivPGL

end ProjectiveGammaLinearGroup

end ProjectiveGammaAction

end Matrix

/-! ### Section 3: Symplectic quadratic forms over `ZMod 2` and $\mathrm{O}^\varepsilon(2m, 2)$ -/

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-- Standard split hyperbolic ($\varepsilon = \mathrm{true}$, Witt sign $+$) and elliptic
($\varepsilon = \mathrm{false}$, Witt sign $-$) quadratic forms on $\mathbb{F}_2^{2m} =
(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m) \to \mathbb{Z}/2\mathbb{Z}$ polarizing to `stdSympForm`.
-/
@[expose]
def symplecticStandardQuad (ε : Bool) (m : ℕ) :
    QuadraticForm (ZMod 2) ((Fin m ⊕ Fin m) → ZMod 2) :=
  match ε, m with
  | true, m =>
      ∑ i : Fin m, QuadraticMap.linMulLin
        (LinearMap.proj (R := ZMod 2) (Sum.inl i))
        (LinearMap.proj (R := ZMod 2) (Sum.inr i))
  | false, 0 => 0
  | false, m' + 1 =>
      (∑ i : Fin m', QuadraticMap.linMulLin
        (LinearMap.proj (R := ZMod 2) (Sum.inl i.castSucc))
        (LinearMap.proj (R := ZMod 2) (Sum.inr i.castSucc))) +
      (QuadraticMap.linMulLin
          (LinearMap.proj (R := ZMod 2) (Sum.inl (Fin.last m')))
          (LinearMap.proj (R := ZMod 2) (Sum.inl (Fin.last m'))) +
        QuadraticMap.linMulLin
          (LinearMap.proj (R := ZMod 2) (Sum.inl (Fin.last m')))
          (LinearMap.proj (R := ZMod 2) (Sum.inr (Fin.last m'))) +
        QuadraticMap.linMulLin
          (LinearMap.proj (R := ZMod 2) (Sum.inr (Fin.last m')))
          (LinearMap.proj (R := ZMod 2) (Sum.inr (Fin.last m'))))

/-- Pointwise evaluation of the hyperbolic quadratic form `symplecticStandardQuad true m`. -/
@[simp, grind =]
theorem symplecticStandardQuad_true_apply (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticStandardQuad true m v = ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr i) := by
  simp [symplecticStandardQuad]

/-- At genus $0$, the elliptic quadratic form `symplecticStandardQuad false 0` is $0$. -/
@[simp, grind =]
theorem symplecticStandardQuad_false_zero : symplecticStandardQuad false 0 = 0 := by
  unfold symplecticStandardQuad; rfl

/-- Pointwise evaluation of the elliptic quadratic form `symplecticStandardQuad false (m' + 1)`. -/
@[simp, grind =]
theorem symplecticStandardQuad_false_succ_apply (m' : ℕ)
    (v : (Fin (m' + 1) ⊕ Fin (m' + 1)) → ZMod 2) :
    symplecticStandardQuad false (m' + 1) v =
      (∑ i : Fin m', v (Sum.inl i.castSucc) * v (Sum.inr i.castSucc)) +
        (v (Sum.inl (Fin.last m')) * v (Sum.inl (Fin.last m')) +
          v (Sum.inl (Fin.last m')) * v (Sum.inr (Fin.last m')) +
          v (Sum.inr (Fin.last m')) * v (Sum.inr (Fin.last m'))) := by
  simp [symplecticStandardQuad]

private lemma zmod_two_polar_mul (a₁ b₁ a₂ b₂ : ZMod 2) :
    (a₁ + a₂) * (b₁ + b₂) - a₁ * b₁ - a₂ * b₂ = a₁ * b₂ + b₁ * a₂ := by
  ring

private lemma zmod_two_polar_sq (a₁ a₂ : ZMod 2) :
    (a₁ + a₂) * (a₁ + a₂) - a₁ * a₁ - a₂ * a₂ = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc (a₁ + a₂) * (a₁ + a₂) - a₁ * a₁ - a₂ * a₂
      = 2 * (a₁ * a₂) := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma stdSympForm_zmod_two_eq_sum (m : ℕ) (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) u v =
      ∑ i : Fin m, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  rw [stdSympForm_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib, mul_neg]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  rw [hneg, ← Finset.sum_add_distrib]

/-- Both `symplecticStandardQuad true m` and `symplecticStandardQuad false m` have polar bilinear
form equal to `stdSympForm m (ZMod 2)`. -/
@[simp, grind =]
theorem polar_symplecticStandardQuad (ε : Bool) (m : ℕ) (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    QuadraticMap.polar ⇑(symplecticStandardQuad ε m) u v = stdSympForm m (ZMod 2) u v := by
  rw [stdSympForm_zmod_two_eq_sum]
  cases ε with
  | true =>
    rw [QuadraticMap.polar, symplecticStandardQuad_true_apply, symplecticStandardQuad_true_apply,
      symplecticStandardQuad_true_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa only [Pi.add_apply, mul_comm (u (Sum.inr i))] using
        zmod_two_polar_mul (u (Sum.inl i)) (u (Sum.inr i)) (v (Sum.inl i)) (v (Sum.inr i))
  | false =>
    cases m with
    | zero => simp [QuadraticMap.polar]
    | succ m' =>
      rw [QuadraticMap.polar, symplecticStandardQuad_false_succ_apply,
        symplecticStandardQuad_false_succ_apply, symplecticStandardQuad_false_succ_apply,
        Fin.sum_univ_castSucc]
      have hsum : (∑ i : Fin m', (u + v) (Sum.inl i.castSucc) * (u + v) (Sum.inr i.castSucc)) -
          (∑ i : Fin m', u (Sum.inl i.castSucc) * u (Sum.inr i.castSucc)) -
          (∑ i : Fin m', v (Sum.inl i.castSucc) * v (Sum.inr i.castSucc)) =
          ∑ i : Fin m', (u (Sum.inl i.castSucc) * v (Sum.inr i.castSucc) +
            u (Sum.inr i.castSucc) * v (Sum.inl i.castSucc)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simpa only [Pi.add_apply, mul_comm (u (Sum.inr i.castSucc))] using
            zmod_two_polar_mul (u (Sum.inl i.castSucc)) (u (Sum.inr i.castSucc))
              (v (Sum.inl i.castSucc)) (v (Sum.inr i.castSucc))
      have hlast :
          ((u + v) (Sum.inl (Fin.last m')) * (u + v) (Sum.inl (Fin.last m')) +
            (u + v) (Sum.inl (Fin.last m')) * (u + v) (Sum.inr (Fin.last m')) +
            (u + v) (Sum.inr (Fin.last m')) * (u + v) (Sum.inr (Fin.last m'))) -
          (u (Sum.inl (Fin.last m')) * u (Sum.inl (Fin.last m')) +
            u (Sum.inl (Fin.last m')) * u (Sum.inr (Fin.last m')) +
            u (Sum.inr (Fin.last m')) * u (Sum.inr (Fin.last m'))) -
          (v (Sum.inl (Fin.last m')) * v (Sum.inl (Fin.last m')) +
            v (Sum.inl (Fin.last m')) * v (Sum.inr (Fin.last m')) +
            v (Sum.inr (Fin.last m')) * v (Sum.inr (Fin.last m'))) =
          u (Sum.inl (Fin.last m')) * v (Sum.inr (Fin.last m')) +
            u (Sum.inr (Fin.last m')) * v (Sum.inl (Fin.last m')) := by
        have hsq₁ := zmod_two_polar_sq (u (Sum.inl (Fin.last m'))) (v (Sum.inl (Fin.last m')))
        have hsq₂ := zmod_two_polar_sq (u (Sum.inr (Fin.last m'))) (v (Sum.inr (Fin.last m')))
        have hmid := zmod_two_polar_mul (u (Sum.inl (Fin.last m'))) (u (Sum.inr (Fin.last m')))
          (v (Sum.inl (Fin.last m'))) (v (Sum.inr (Fin.last m')))
        simp only [Pi.add_apply]
        linear_combination hsq₁ + hmid + hsq₂
      linear_combination hsum + hlast

/-- The orthogonal subgroup $\mathrm{O}^\varepsilon(2m, 2) \le \mathrm{Sp}_{2m}(2)$ preserving
`symplecticStandardQuad ε m` under matrix-vector multiplication. -/
def symplecticOrthogonalSubgroup (ε : Bool) (m : ℕ) :
    Subgroup (Matrix.symplecticGroup (Fin m) (ZMod 2)) where
  carrier := {g | ∀ v, symplecticStandardQuad ε m (g.val.mulVec v) = symplecticStandardQuad ε m v}
  one_mem' v := by simp
  mul_mem' {a b} ha hb v := by
    change symplecticStandardQuad ε m ((a.val * b.val).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, ha, hb]
  inv_mem' {a} ha v := by
    have hmul : a.val * (a⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a)
    simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using (ha ((a⁻¹).val.mulVec v)).symm

/-- Membership characterization for `Matrix.SymplecticGroup.symplecticOrthogonalSubgroup`. -/
@[simp, grind =]
theorem mem_symplecticOrthogonalSubgroup_iff {ε : Bool} {m : ℕ}
    {g : Matrix.symplecticGroup (Fin m) (ZMod 2)} :
    g ∈ symplecticOrthogonalSubgroup ε m ↔
      ∀ v, symplecticStandardQuad ε m (g.val.mulVec v) = symplecticStandardQuad ε m v := by
  unfold symplecticOrthogonalSubgroup; rfl

/-- Definitional carrier equality for `symplecticOrthogonalSubgroup`. -/
theorem symplecticOrthogonalSubgroup_def (ε : Bool) (m : ℕ) :
    (symplecticOrthogonalSubgroup ε m : Set (Matrix.symplecticGroup (Fin m) (ZMod 2))) =
      {g | ∀ v, symplecticStandardQuad ε m (g.val.mulVec v) = symplecticStandardQuad ε m v} := by
  ext g
  exact mem_symplecticOrthogonalSubgroup_iff

private def symplecticOrthogonalMatrixEquiv (ε : Bool) (m : ℕ) :
    ↥(symplecticOrthogonalSubgroup ε m) ≃
      {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) //
        M * Matrix.J (Fin m) (ZMod 2) * Mᵀ = Matrix.J (Fin m) (ZMod 2) ∧
          ∀ v, symplecticStandardQuad ε m (M.mulVec v) = symplecticStandardQuad ε m v} where
  toFun g := ⟨g.val.val, _root_.SymplecticGroup.mem_iff.mp g.val.property, g.property⟩
  invFun M := ⟨⟨M.val, _root_.SymplecticGroup.mem_iff.mpr M.property.1⟩, M.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Concrete finite witness at $m = 1$: $|\mathrm{O}^+(2, 2)| = 2$. -/
theorem natCard_symplecticOrthogonalSubgroup_true_one :
    Nat.card (symplecticOrthogonalSubgroup true 1) = 2 := by
  rw [Nat.card_congr (symplecticOrthogonalMatrixEquiv true 1), Nat.card_eq_fintype_card]
  decide

/-- Concrete finite witness at $m = 1$: $|\mathrm{O}^-(2, 2)| = 6$. -/
theorem natCard_symplecticOrthogonalSubgroup_false_one :
    Nat.card (symplecticOrthogonalSubgroup false 1) = 6 := by
  rw [Nat.card_congr (symplecticOrthogonalMatrixEquiv false 1), Nat.card_eq_fintype_card]
  decide

end Matrix.SymplecticGroup

/-! ### Section 4: Product & subset actions, $2$-transitive collapse, and Cameron Table 7.4 -/

namespace MulAction

section ProductAndSubsetActions

/-- A group action $(G, \Omega)$ is an **alternating product action** (as in Burness–Guralnick
Corollary 2) if there exist $M, e, \ell \in \mathbb{N}$ with $1 \le e$, $1 \le \ell$,
$2 \ell < M$, $5 \le M$, and a subgroup $K \le \mathrm{Sym}(M) \wr \mathrm{Sym}(e)$ containing
$\mathrm{Alt}(M)^e$ in the base group such that $(G, \Omega)$ is permutationally equivalent to
$K$ acting in product action on $\binom{[M]}{\ell}^e$. -/
def IsAltProductAction (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  ∃ (M e ℓ : ℕ), 1 ≤ e ∧ 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧
    ∃ K : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin e)),
      (∀ (i : Fin e) (a : Equiv.Perm (Fin M)),
        a ∈ alternatingGroup (Fin M) → SemidirectProduct.inl (Pi.mulSingle i a) ∈ K) ∧
      IsPermActionEquiv G Ω K (Fin e → Set.powersetCard (Fin M) ℓ)

/-- Definitional equality unfolding `MulAction.IsAltProductAction`. -/
theorem isAltProductAction_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAltProductAction G Ω =
      (∃ (M e ℓ : ℕ), 1 ≤ e ∧ 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧
        ∃ K : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin e)),
          (∀ (i : Fin e) (a : Equiv.Perm (Fin M)),
            a ∈ alternatingGroup (Fin M) → SemidirectProduct.inl (Pi.mulSingle i a) ∈ K) ∧
          IsPermActionEquiv G Ω K (Fin e → Set.powersetCard (Fin M) ℓ)) := by
  unfold IsAltProductAction; rfl

/-- Characterization of `MulAction.IsAltProductAction`. -/
@[grind =]
theorem isAltProductAction_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAltProductAction G Ω ↔
      ∃ (M e ℓ : ℕ), 1 ≤ e ∧ 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧
        ∃ K : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin e)),
          (∀ (i : Fin e) (a : Equiv.Perm (Fin M)),
            a ∈ alternatingGroup (Fin M) → SemidirectProduct.inl (Pi.mulSingle i a) ∈ K) ∧
          IsPermActionEquiv G Ω K (Fin e → Set.powersetCard (Fin M) ℓ) := by
  unfold IsAltProductAction; rfl

/-- Permutationally equivalent actions simultaneously satisfy `MulAction.IsAltProductAction`. -/
theorem IsPermActionEquiv.isAltProductAction_iff {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    IsAltProductAction G₁ Ω₁ ↔ IsAltProductAction G₂ Ω₂ :=
  ⟨fun ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hB, hI⟩ ↦ ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hB, h.symm.trans hI⟩,
    fun ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hB, hI⟩ ↦ ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hB, h.trans hI⟩⟩

/-- A group action $(G, \Omega)$ is an **alternating subset action** if there exist
$M, \ell \in \mathbb{N}$ with $1 \le \ell$, $2 \ell < M$, $5 \le M$, and a subgroup
$\mathrm{Alt}(M) \le K \le \mathrm{Sym}(M)$ such that $(G, \Omega)$ is permutationally equivalent
to $K$ acting on $\binom{[M]}{\ell}$. -/
def IsAltSubsetAction (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  ∃ (M ℓ : ℕ), 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧ ∃ K : Subgroup (Equiv.Perm (Fin M)),
    alternatingGroup (Fin M) ≤ K ∧ IsPermActionEquiv G Ω K (Set.powersetCard (Fin M) ℓ)

/-- Definitional equality unfolding `MulAction.IsAltSubsetAction`. -/
theorem isAltSubsetAction_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAltSubsetAction G Ω =
      (∃ (M ℓ : ℕ), 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧ ∃ K : Subgroup (Equiv.Perm (Fin M)),
        alternatingGroup (Fin M) ≤ K ∧
          IsPermActionEquiv G Ω K (Set.powersetCard (Fin M) ℓ)) := by
  unfold IsAltSubsetAction; rfl

/-- Characterization of `MulAction.IsAltSubsetAction`. -/
@[grind =]
theorem isAltSubsetAction_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAltSubsetAction G Ω ↔
      ∃ (M ℓ : ℕ), 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧ ∃ K : Subgroup (Equiv.Perm (Fin M)),
        alternatingGroup (Fin M) ≤ K ∧
          IsPermActionEquiv G Ω K (Set.powersetCard (Fin M) ℓ) := by
  unfold IsAltSubsetAction; rfl

/-- Permutationally equivalent actions simultaneously satisfy `MulAction.IsAltSubsetAction`. -/
theorem IsPermActionEquiv.isAltSubsetAction_iff {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    IsAltSubsetAction G₁ Ω₁ ↔ IsAltSubsetAction G₂ Ω₂ :=
  ⟨fun ⟨M, ℓ, hℓ, h2ℓ, hM, K, hA, hI⟩ ↦ ⟨M, ℓ, hℓ, h2ℓ, hM, K, hA, h.symm.trans hI⟩,
    fun ⟨M, ℓ, hℓ, h2ℓ, hM, K, hA, hI⟩ ↦ ⟨M, ℓ, hℓ, h2ℓ, hM, K, hA, h.trans hI⟩⟩

/-- Every alternating subset action is an alternating product action with $e = 1$. -/
theorem IsAltSubsetAction.isAltProductAction {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsAltSubsetAction G Ω) : IsAltProductAction G Ω := by
  obtain ⟨M, ℓ, hℓ, h2ℓ, hM, K, hAltK, hIso⟩ := h
  let ψ : TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin 1) ≃* Equiv.Perm (Fin M) :=
    TauCeti.WreathProduct.finOneEquiv
  let K' : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin 1)) := K.comap ψ.toMonoidHom
  have hBase : ∀ (i : Fin 1) (a : Equiv.Perm (Fin M)),
      a ∈ alternatingGroup (Fin M) → SemidirectProduct.inl (Pi.mulSingle i a) ∈ K' := by
    intro i a ha; rw [Subsingleton.elim i 0]
    change ψ (SemidirectProduct.inl (Pi.mulSingle (0 : Fin 1) a)) ∈ K
    simpa only [ψ, TauCeti.WreathProduct.finOneEquiv_apply, SemidirectProduct.left_inl,
      Pi.mulSingle_eq_same] using hAltK ha
  let φK : K' ≃* K :=
    { toFun := fun w ↦ ⟨ψ w.val, w.property⟩
      invFun := fun k ↦ ⟨ψ.symm k.val, by
        change ψ (ψ.symm k.val) ∈ K; rw [ψ.apply_symm_apply]; exact k.property⟩
      left_inv := fun w ↦ Subtype.ext (ψ.symm_apply_apply w.val)
      right_inv := fun k ↦ Subtype.ext (ψ.apply_symm_apply k.val)
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (map_mul ψ w₁.val w₂.val) }
  let eΩ : (Fin 1 → Set.powersetCard (Fin M) ℓ) ≃ Set.powersetCard (Fin M) ℓ :=
    Equiv.funUnique (Fin 1) (Set.powersetCard (Fin M) ℓ)
  have hIsoOne : IsPermActionEquiv K' (Fin 1 → Set.powersetCard (Fin M) ℓ)
      K (Set.powersetCard (Fin M) ℓ) := ⟨φK, eΩ, fun w f ↦ by
    change (w.val • f) 0 = ψ w.val • f 0
    rw [TauCeti.WreathProduct.product_smul, Subsingleton.elim (w.val.right⁻¹ 0) 0,
      TauCeti.WreathProduct.finOneEquiv_apply]⟩
  exact ⟨M, 1, ℓ, le_rfl, hℓ, h2ℓ, hM, K', hBase, hIso.trans hIsoOne.symm⟩

/-- **Subset-action $2$-transitivity collapse**: if $(G, \Omega)$ is $2$-pretransitive and is an
alternating subset action on $\binom{[M]}{\ell}$ ($1 \le \ell < M / 2$, $M \ge 5$), then
$\ell = 1$ and $\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
theorem alternatingGroup_le_range_of_twoPretransitive_of_isAltSubsetAction {G Ω : Type*}
    [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (h2 : IsMultiplyPretransitive G Ω 2) (hSub : IsAltSubsetAction G Ω) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range := by
  obtain ⟨M, ℓ, hℓ, h2ℓ, _, K, hAltK, hIso⟩ := hSub
  have h2K : IsMultiplyPretransitive K (Set.powersetCard (Fin M) ℓ) 2 :=
    hIso.isMultiplyPretransitive_iff.mp h2
  have hℓ1 : ℓ = 1 := by
    by_contra hne
    have hℓ2 : 2 ≤ ℓ := by omega
    let fA : Fin ℓ ↪ Fin M := ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let fB : Fin ℓ ↪ Fin M :=
      ⟨fun i ↦ ⟨i.val + ℓ, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    let fC : Fin ℓ ↪ Fin M :=
      ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    have hfA : ∀ i : Fin ℓ, (fA i).val = i.val := fun _ ↦ rfl
    have hfB : ∀ i : Fin ℓ, (fB i).val = i.val + ℓ := fun _ ↦ rfl
    have hfC : ∀ i : Fin ℓ, (fC i).val = i.val + 1 := fun _ ↦ rfl
    let A : Set.powersetCard (Fin M) ℓ := Set.powersetCard.ofFinEmb ℓ (Fin M) fA
    let B : Set.powersetCard (Fin M) ℓ := Set.powersetCard.ofFinEmb ℓ (Fin M) fB
    let C : Set.powersetCard (Fin M) ℓ := Set.powersetCard.ofFinEmb ℓ (Fin M) fC
    let p₀ : Fin M := ⟨0, by omega⟩
    let p₁ : Fin M := ⟨1, by omega⟩
    have hp₀ : p₀.val = 0 := rfl
    have hp₀A : p₀ ∈ A :=
      (Set.powersetCard.mem_ofFinEmb_iff_mem_range ℓ (Fin M) fA p₀).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hp₀B : p₀ ∉ B := by
      rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
      rintro ⟨i, hi⟩; have hval := congrArg Fin.val hi; rw [hfB, hp₀] at hval; omega
    have hp₀C : p₀ ∉ C := by
      rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
      rintro ⟨i, hi⟩; have hval := congrArg Fin.val hi; rw [hfC, hp₀] at hval; omega
    obtain ⟨k, hkA, hkC⟩ := is_two_pretransitive_iff.mp h2K
      (fun h : A = C ↦ hp₀C (h ▸ hp₀A)) (fun h : A = B ↦ hp₀B (h ▸ hp₀A))
    have hp₁A : p₁ ∈ A.val := Set.powersetCard.mem_coe_iff.mpr <|
      (Set.powersetCard.mem_ofFinEmb_iff_mem_range ℓ (Fin M) fA p₁).mpr ⟨⟨1, by omega⟩, rfl⟩
    have hp₁C : p₁ ∈ C.val := Set.powersetCard.mem_coe_iff.mpr <|
      (Set.powersetCard.mem_ofFinEmb_iff_mem_range ℓ (Fin M) fC p₁).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hk_memA : k.val • p₁ ∈ A := by
      have hvalA : ((k.val • A : Set.powersetCard (Fin M) ℓ) : Finset (Fin M)) = A.val :=
        congrArg Subtype.val hkA
      rw [Set.powersetCard.coe_smul] at hvalA
      exact Set.powersetCard.mem_coe_iff.mp (hvalA ▸ Finset.smul_mem_smul_finset hp₁A)
    have hk_memB : k.val • p₁ ∈ B := by
      have hvalC : ((k.val • C : Set.powersetCard (Fin M) ℓ) : Finset (Fin M)) = B.val :=
        congrArg Subtype.val hkC
      rw [Set.powersetCard.coe_smul] at hvalC
      exact Set.powersetCard.mem_coe_iff.mp (hvalC ▸ Finset.smul_mem_smul_finset hp₁C)
    obtain ⟨iA, hiA⟩ := (Set.powersetCard.mem_ofFinEmb_iff_mem_range ℓ (Fin M) fA _).mp hk_memA
    obtain ⟨iB, hiB⟩ := (Set.powersetCard.mem_ofFinEmb_iff_mem_range ℓ (Fin M) fB _).mp hk_memB
    have hcontra := congrArg Fin.val (hiA.trans hiB.symm); rw [hfA, hfB] at hcontra; omega
  subst hℓ1
  let eSing : Fin M ≃ Set.powersetCard (Fin M) 1 :=
    Equiv.ofBijective (Set.powersetCard.mulActionHom_singleton K (Fin M))
      (Set.powersetCard.mulActionHom_singleton_bijective K (Fin M))
  have hIsoSing : IsPermActionEquiv K (Fin M) K (Set.powersetCard (Fin M) 1) :=
    ⟨MulEquiv.refl K, eSing,
      fun k x ↦ (Set.powersetCard.mulActionHom_singleton K (Fin M)).map_smul' k x⟩
  exact (hIso.trans hIsoSing.symm).alternatingGroup_le_range fun σ hσ ↦ ⟨⟨σ, hAltK hσ⟩, rfl⟩

/-- **Product-action $2$-transitivity collapse**: if $(G, \Omega)$ is $2$-pretransitive and is an
alternating product action on $\binom{[M]}{\ell}^e$ ($e \ge 1$, $1 \le \ell < M / 2$, $M \ge 5$),
then $e = \ell = 1$ and $\mathrm{Alt}(\Omega) \le \mathrm{im}(G \to \mathrm{Sym}(\Omega))$. -/
theorem alternatingGroup_le_range_of_twoPretransitive_of_isAltProductAction {G Ω : Type*}
    [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (h2 : IsMultiplyPretransitive G Ω 2) (hProd : IsAltProductAction G Ω) :
    alternatingGroup Ω ≤ (toPermHom G Ω).range := by
  obtain ⟨M, e, ℓ, he, hℓ, h2ℓ, hM, K, hBaseK, hIso⟩ := hProd
  have h2K : IsMultiplyPretransitive K (Fin e → Set.powersetCard (Fin M) ℓ) 2 :=
    hIso.isMultiplyPretransitive_iff.mp h2
  have he1 : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hNontriv : Nontrivial (Set.powersetCard (Fin M) ℓ) :=
      Set.powersetCard.nontrivial' (by omega) (by rw [Nat.card_fin]; omega)
    obtain ⟨A, B, hAB⟩ := exists_pair_ne (Set.powersetCard (Fin M) ℓ)
    let i₀ : Fin e := ⟨0, by omega⟩
    let i₁ : Fin e := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    let x₀ : Fin e → Set.powersetCard (Fin M) ℓ := fun _ ↦ A
    let x₁ : Fin e → Set.powersetCard (Fin M) ℓ := Function.update x₀ i₀ B
    let x₂ : Fin e → Set.powersetCard (Fin M) ℓ := fun i ↦ if i = i₀ ∨ i = i₁ then B else A
    obtain ⟨k, hk₀, hk₁⟩ := is_two_pretransitive_iff.mp h2K
      (fun h : x₀ = x₁ ↦ hAB (by simpa [x₀, x₁] using congrFun h i₀))
      (fun h : x₀ = x₂ ↦ hAB (by simpa [x₀, x₂] using congrFun h i₀))
    have hdiff : ∀ j : Fin e, x₀ j ≠ x₂ j → k.val.right⁻¹ j = i₀ := fun j hj ↦ by
      by_contra hne_j
      have heq_in : x₁ (k.val.right⁻¹ j) = x₀ (k.val.right⁻¹ j) := Function.update_of_ne hne_j B x₀
      have hj₀ : (k.val • x₀) j = x₀ j := congrFun hk₀ j
      have hj₁ : (k.val • x₁) j = x₂ j := congrFun hk₁ j
      rw [TauCeti.WreathProduct.product_smul] at hj₀ hj₁
      rw [heq_in, hj₀] at hj₁; exact hj hj₁
    exact hi₀₁ (k.val.right⁻¹.injective
      ((hdiff i₀ (by simpa [x₀, x₂] using hAB)).trans
        (hdiff i₁ (by simpa [x₀, x₂] using hAB)).symm))
  subst he1
  let ψ : TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin 1) ≃* Equiv.Perm (Fin M) :=
    TauCeti.WreathProduct.finOneEquiv
  let K₁ : Subgroup (Equiv.Perm (Fin M)) := K.map ψ.toMonoidHom
  have hAltK₁ : alternatingGroup (Fin M) ≤ K₁ := fun a ha ↦
    ⟨SemidirectProduct.inl (Pi.mulSingle 0 a), hBaseK 0 a ha, by simp [ψ]⟩
  let φK : K ≃* K₁ :=
    { toFun := fun w ↦ ⟨ψ w.val, ⟨w.val, w.property, rfl⟩⟩
      invFun := fun k ↦ ⟨ψ.symm k.val, by
        obtain ⟨w, hw, hψw⟩ :=
            k.property; change ψ w = k.val at hψw; rwa [← hψw, ψ.symm_apply_apply]⟩
      left_inv := fun w ↦ Subtype.ext (ψ.symm_apply_apply w.val)
      right_inv := fun k ↦ Subtype.ext (ψ.apply_symm_apply k.val)
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (map_mul ψ w₁.val w₂.val) }
  let eΩ : (Fin 1 → Set.powersetCard (Fin M) ℓ) ≃ Set.powersetCard (Fin M) ℓ :=
    Equiv.funUnique (Fin 1) (Set.powersetCard (Fin M) ℓ)
  have hIsoOne : IsPermActionEquiv K (Fin 1 → Set.powersetCard (Fin M) ℓ)
      K₁ (Set.powersetCard (Fin M) ℓ) := ⟨φK, eΩ, fun w f ↦ by
    change (w.val • f) 0 = ψ w.val • f 0
    rw [TauCeti.WreathProduct.product_smul, Subsingleton.elim (w.val.right⁻¹ 0) 0,
      TauCeti.WreathProduct.finOneEquiv_apply]⟩
  exact alternatingGroup_le_range_of_twoPretransitive_of_isAltSubsetAction h2
    ⟨M, ℓ, hℓ, h2ℓ, hM, K₁, hAltK₁, hIso.trans hIsoOne⟩

end ProductAndSubsetActions

section CameronTable74

/-- Exhaustive action-level Cameron Table 7.4 classification predicate for finite faithful almost
simple $2$-transitive permutation actions $(G, \Omega)$, recording the ten exact families:
natural alternating/symmetric ($|\Omega| \ge 5$), $\mathrm{Alt}(7)$ of degree $15$, projective
linear/semilinear $\mathrm{PSL}_d(q) \le K \le \mathrm{P\Gamma L}_d(q)$ on
$\mathbb{P}_{\mathbb{F}_q}(\mathbb{F}_q^d)$, $\mathrm{PSL}_2(11)$ of degree $11$,
$\mathrm{P\Gamma L}_2(8) \cong \mathrm{Aut}(\mathrm{PSL}_2(8))$ of degree $28$, symplectic
$\mathrm{Sp}_{2m}(2)$ on $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ ($m \ge 3$),
$\mathrm{PSU}_3(q)$ ($q \ge 3$), $\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$), ${}^2 G_2(3^{2m+1})$
($m \ge 1$), and the eight sporadic pairs. -/
def IsAlmostSimpleTwoTransitiveAction (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  Finite Ω ∧ FaithfulSMul G Ω ∧ IsMultiplyPretransitive G Ω 2 ∧ Group.IsAlmostSimple G ∧
    ((5 ≤ Nat.card Ω ∧
        ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (toPermHom G Ω).range) ∨
      (Nat.card Ω = 15 ∧ Nonempty (Subgroup.socle G ≃* alternatingGroup (Fin 7))) ∨
      (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ (d = 2 → 4 ≤ q.card) ∧
        (have : Fact q.p.Prime := ⟨q.prime_p⟩
         ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
           (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
             (GaloisField q.p q.exponent)).range ≤ K ∧
           IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
             (Fin d → GaloisField q.p q.exponent)))) ∨
      (Nat.card Ω = 11 ∧
        Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) ∨
      (Nat.card Ω = 28 ∧
        Nonempty (Subgroup.socle G ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group) ∧
        Nonempty (G ≃* MulAut (Subgroup.socle G))) ∨
      (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
        IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
            Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
      (∃ (q : TauCeti.PrimePower) (hq : 3 ≤ q.card), Nat.card Ω = q.card ^ 3 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.psuThree q hq).Group)) ∨
      (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (2 ^ (2 * m + 1)) ^ 2 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
      (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (3 ^ (2 * m + 1)) ^ 3 + 1 ∧
        Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)) ∨
      (∃ s : TauCeti.SporadicName,
        ((s = .M11 ∧ (Nat.card Ω = 11 ∨ Nat.card Ω = 12)) ∨ (s = .M12 ∧ Nat.card Ω = 12) ∨
          (s = .M22 ∧ Nat.card Ω = 22) ∨ (s = .M23 ∧ Nat.card Ω = 23) ∨
          (s = .M24 ∧ Nat.card Ω = 24) ∨ (s = .HS ∧ Nat.card Ω = 176) ∨
          (s = .Co3 ∧ Nat.card Ω = 276)) ∧ Nonempty (Subgroup.socle G ≃* s.Group)))

/-- Definitional equality unfolding `MulAction.IsAlmostSimpleTwoTransitiveAction`. -/
theorem isAlmostSimpleTwoTransitiveAction_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAlmostSimpleTwoTransitiveAction G Ω =
      (Finite Ω ∧ FaithfulSMul G Ω ∧ IsMultiplyPretransitive G Ω 2 ∧ Group.IsAlmostSimple G ∧
        ((5 ≤ Nat.card Ω ∧
            ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (toPermHom G Ω).range) ∨
          (Nat.card Ω = 15 ∧ Nonempty (Subgroup.socle G ≃* alternatingGroup (Fin 7))) ∨
          (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ (d = 2 → 4 ≤ q.card) ∧
            (have : Fact q.p.Prime := ⟨q.prime_p⟩
             ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
               (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
                 (GaloisField q.p q.exponent)).range ≤ K ∧
               IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
                 (Fin d → GaloisField q.p q.exponent)))) ∨
          (Nat.card Ω = 11 ∧
            Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) ∨
          (Nat.card Ω = 28 ∧
            Nonempty (Subgroup.socle G ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group) ∧
            Nonempty (G ≃* MulAut (Subgroup.socle G))) ∨
          (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
            IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
              (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
                Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
          (∃ (q : TauCeti.PrimePower) (hq : 3 ≤ q.card), Nat.card Ω = q.card ^ 3 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.psuThree q hq).Group)) ∨
          (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (2 ^ (2 * m + 1)) ^ 2 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
          (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (3 ^ (2 * m + 1)) ^ 3 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)) ∨
          (∃ s : TauCeti.SporadicName,
            ((s = .M11 ∧ (Nat.card Ω = 11 ∨ Nat.card Ω = 12)) ∨ (s = .M12 ∧ Nat.card Ω = 12) ∨
              (s = .M22 ∧ Nat.card Ω = 22) ∨ (s = .M23 ∧ Nat.card Ω = 23) ∨
              (s = .M24 ∧ Nat.card Ω = 24) ∨ (s = .HS ∧ Nat.card Ω = 176) ∨
              (s = .Co3 ∧ Nat.card Ω = 276)) ∧ Nonempty (Subgroup.socle G ≃* s.Group)))) := by
  unfold IsAlmostSimpleTwoTransitiveAction; rfl

/-- Characterization of `MulAction.IsAlmostSimpleTwoTransitiveAction`. -/
@[grind =]
theorem isAlmostSimpleTwoTransitiveAction_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsAlmostSimpleTwoTransitiveAction G Ω ↔
      Finite Ω ∧ FaithfulSMul G Ω ∧ IsMultiplyPretransitive G Ω 2 ∧ Group.IsAlmostSimple G ∧
        ((5 ≤ Nat.card Ω ∧
            ∀ [Fintype Ω] [DecidableEq Ω], alternatingGroup Ω ≤ (toPermHom G Ω).range) ∨
          (Nat.card Ω = 15 ∧ Nonempty (Subgroup.socle G ≃* alternatingGroup (Fin 7))) ∨
          (∃ (d : ℕ) (q : TauCeti.PrimePower), 2 ≤ d ∧ (d = 2 → 4 ≤ q.card) ∧
            (have : Fact q.p.Prime := ⟨q.prime_p⟩
             ∃ K : Subgroup (Matrix.ProjectiveGammaLinearGroup d (GaloisField q.p q.exponent)),
               (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
                 (GaloisField q.p q.exponent)).range ≤ K ∧
               IsPermActionEquiv G Ω K (Projectivization (GaloisField q.p q.exponent)
                 (Fin d → GaloisField q.p q.exponent)))) ∨
          (Nat.card Ω = 11 ∧
            Nonempty (Subgroup.socle G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) ∨
          (Nat.card Ω = 28 ∧
            Nonempty (Subgroup.socle G ≃* PaperLib.ValidLieTypeIndex.pslTwoEight.Group) ∧
            Nonempty (G ≃* MulAut (Subgroup.socle G))) ∨
          (∃ (m : ℕ) (ε : Bool), 3 ≤ m ∧
            IsPermActionEquiv G Ω (Matrix.symplecticGroup (Fin m) (ZMod 2))
              (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
                Matrix.SymplecticGroup.symplecticOrthogonalSubgroup ε m)) ∨
          (∃ (q : TauCeti.PrimePower) (hq : 3 ≤ q.card), Nat.card Ω = q.card ^ 3 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.psuThree q hq).Group)) ∨
          (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (2 ^ (2 * m + 1)) ^ 2 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.suzukiOfPos m hm).Group)) ∨
          (∃ (m : ℕ) (hm : 1 ≤ m), Nat.card Ω = (3 ^ (2 * m + 1)) ^ 3 + 1 ∧
            Nonempty (Subgroup.socle G ≃* (PaperLib.ValidLieTypeIndex.reeG2OfPos m hm).Group)) ∨
          (∃ s : TauCeti.SporadicName,
            ((s = .M11 ∧ (Nat.card Ω = 11 ∨ Nat.card Ω = 12)) ∨ (s = .M12 ∧ Nat.card Ω = 12) ∨
              (s = .M22 ∧ Nat.card Ω = 22) ∨ (s = .M23 ∧ Nat.card Ω = 23) ∨
              (s = .M24 ∧ Nat.card Ω = 24) ∨ (s = .HS ∧ Nat.card Ω = 176) ∨
              (s = .Co3 ∧ Nat.card Ω = 276)) ∧
            Nonempty (Subgroup.socle G ≃* s.Group))) := by
  unfold IsAlmostSimpleTwoTransitiveAction; rfl

/-- Mutual exclusivity: no group action $(G, \Omega)$ is simultaneously affine $2$-transitive and
almost simple $2$-transitive in `IsAlmostSimpleTwoTransitiveAction`. -/
theorem not_isAlmostSimpleTwoTransitiveAction_of_isAffineTwoTransitive {G Ω : Type*} [Group G]
    [MulAction G Ω] (hAff : PaperLib.MulAction.IsAffineTwoTransitive G Ω) :
    ¬ IsAlmostSimpleTwoTransitiveAction G Ω :=
  fun hAS ↦ (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
    hAS.2.2.2.1).isNonabelianSimple.not_isMulCommutative hAff.isMulCommutative_socle

/-- Symmetric mutual exclusivity: `IsAlmostSimpleTwoTransitiveAction` excludes
`PaperLib.MulAction.IsAffineTwoTransitive`. -/
theorem not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitiveAction {G Ω : Type*} [Group G]
    [MulAction G Ω] (hAS : IsAlmostSimpleTwoTransitiveAction G Ω) :
    ¬ PaperLib.MulAction.IsAffineTwoTransitive G Ω :=
  fun hAff ↦ not_isAlmostSimpleTwoTransitiveAction_of_isAffineTwoTransitive hAff hAS

end CameronTable74

end MulAction
