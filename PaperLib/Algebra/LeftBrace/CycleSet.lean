module

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import Mathlib.Data.ZMod.Basic

/-!
# Rump Cycle Sets, Yang--Baxter Correspondence, and Congruences

This module formalizes Rump's cycle sets (`YangBaxter.CycleSet`), the squaring map and
non-degeneracy (`YangBaxter.CycleSet.sqMap`, `YangBaxter.CycleSet.IsNondegenerate`), Rump's
bijection between non-degenerate cycle sets and involutive non-degenerate set-theoretic Yang--Baxter
solutions (`YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE`), cycle set
homomorphisms and isomorphisms (`YangBaxter.CycleSetHom`, `YangBaxter.CycleSetEquiv`), two-sided
congruences and arbitrary-cardinality quotient cycle sets on `Quotient c`
(`YangBaxter.CycleSet.IsCongruence`, `YangBaxter.CycleSet.instCycleSetQuotient`), and nontrivial
separation witnesses.

## Main declarations

- `YangBaxter.CycleSet`, `YangBaxter.IsCycleSetMul`, `YangBaxter.CycleSet.sqMap`,
  `YangBaxter.CycleSet.IsNondegenerate`, `YangBaxter.CycleSet.sqEquiv`: cycle sets, squaring map,
  and non-degeneracy.
- `YangBaxter.CycleSet.trivial`, `YangBaxter.CycleSet.intSubPos`,
  `YangBaxter.IsNondegenerateCycleSetMul`: trivial non-degenerate and infinite degenerate examples.
- `YangBaxter.CycleSet.toYBE`, `YangBaxter.CycleSet.ybeRightPerm`,
  `YangBaxter.NondegenerateCycleSet`, `YangBaxter.InvolutiveNondegenerateYBESolution`,
  `YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE`: Rump's correspondence.
- `YangBaxter.CycleSetHom`, `YangBaxter.CycleSetEquiv`,
  `YangBaxter.CycleSetEquiv.isNondegenerate_iff`, `YangBaxter.CycleSet.IsCongruence`,
  `YangBaxter.CycleSet.instCycleSetQuotient`, `YangBaxter.CycleSet.instIsNondegenerateQuotient`,
  `YangBaxter.CycleSet.quotientMk`: morphisms, isomorphisms, congruences, and quotients.
- `YangBaxter.exists_nontrivial_isCycleSetMul`, `YangBaxter.exists_nontrivial_not_isCycleSetMul`,
  `YangBaxter.exists_nontrivial_isNondegenerateCycleSetMul`,
  `YangBaxter.exists_nontrivial_not_isNondegenerateCycleSetMul`,
  `YangBaxter.exists_nontrivial_isNondegenerate`,
  `YangBaxter.exists_nontrivial_not_isNondegenerate`,
  `YangBaxter.exists_nontrivial_isCongruence`, `YangBaxter.exists_nontrivial_not_isCongruence`,
  `YangBaxter.exists_nontrivial_isEpimorphism`, `YangBaxter.exists_nontrivial_not_isEpimorphism`:
  nontrivial separation witnesses.

## Source correspondence

- `subsec:leftbrace-ybe-cycleset`: Rump cycle sets, Yang--Baxter correspondence, morphisms, and
  congruence quotients.
- `def:ybe-cycle-set`: `YangBaxter.CycleSet`, `YangBaxter.CycleSet.ext`,
  `YangBaxter.IsCycleSetMul`, `YangBaxter.CycleSet.ofIsCycleSetMul`,
  `YangBaxter.CycleSet.isCycleSetMul_sigma`, `YangBaxter.CycleSet.sqMap`,
  `YangBaxter.CycleSet.IsNondegenerate`, `YangBaxter.CycleSet.isNondegenerate_iff`,
  `YangBaxter.CycleSet.sqEquiv`, `YangBaxter.CycleSet.trivial`,
  `YangBaxter.CycleSet.isNondegenerate_trivial`, `YangBaxter.IsNondegenerateCycleSetMul`.
- `lem:ybe-cycle-set-identities`: `YangBaxter.CycleSet.sigma_mul_sigma`,
  `YangBaxter.CycleSet.inv_mul_inv`, `YangBaxter.CycleSet.sqMap_sigma`,
  `YangBaxter.CycleSet.sqMap_sigma_symm_self`, `YangBaxter.CycleSet.isNondegenerate_iff_injective`,
  `YangBaxter.CycleSet.isNondegenerate_iff_surjective`, `YangBaxter.CycleSet.intSubPos`,
  `YangBaxter.CycleSet.not_isNondegenerate_intSubPos`,
  `YangBaxter.exists_nontrivial_isCycleSetMul`, `YangBaxter.exists_nontrivial_not_isCycleSetMul`,
  `YangBaxter.exists_nontrivial_isNondegenerateCycleSetMul`,
  `YangBaxter.exists_nontrivial_not_isNondegenerateCycleSetMul`,
  `YangBaxter.exists_nontrivial_isNondegenerate`,
  `YangBaxter.exists_nontrivial_not_isNondegenerate`.
- `thm:ybe-rump-correspondence`: `YangBaxter.CycleSet.toYBE`,
  `YangBaxter.CycleSet.toYBE_involutive`, `YangBaxter.CycleSet.isYBESolution_toYBE`,
  `YangBaxter.CycleSet.isInvolutiveYBESolution_toYBE`,
  `YangBaxter.CycleSet.bijective_ybeLeft_toYBE`, `YangBaxter.CycleSet.ybeRightInv`,
  `YangBaxter.CycleSet.ybeRightPerm`, `YangBaxter.CycleSet.bijective_ybeRight_toYBE`,
  `YangBaxter.CycleSet.isNondegenerateYBESolution_toYBE`, `YangBaxter.NondegenerateCycleSet`,
  `YangBaxter.InvolutiveNondegenerateYBESolution`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.rightPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.sigmaPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.rightPerm_eq_sigmaPerm_leftPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.cycle_eq_sigmaPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.bijective_sqMap_sigmaPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.sqEquiv_toCycleSet_symm_apply`,
  `YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution`,
  `YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE`.
- `def:ybe-cycleset-morphisms-congruences`: `YangBaxter.CycleSetHom`,
  `YangBaxter.CycleSetHom.map_sigma_symm`, `YangBaxter.CycleSetHom.map_sqMap`,
  `YangBaxter.CycleSetHom.id`, `YangBaxter.CycleSetHom.comp`, `YangBaxter.CycleSetHom.comp_id`,
  `YangBaxter.CycleSetHom.id_comp`, `YangBaxter.CycleSetHom.comp_assoc`,
  `YangBaxter.CycleSetHom.IsEpimorphism`, `YangBaxter.CycleSetEquiv`,
  `YangBaxter.CycleSetEquiv.toCycleSetHom`, `YangBaxter.CycleSetEquiv.refl`,
  `YangBaxter.CycleSetEquiv.symm`, `YangBaxter.CycleSetEquiv.trans`,
  `YangBaxter.CycleSet.IsCongruence`, `YangBaxter.CycleSet.isCongruence_iff`,
  `YangBaxter.CycleSet.instIsCongruenceBot`, `YangBaxter.CycleSet.instIsCongruenceTop`,
  `YangBaxter.CycleSetHom.instIsCongruenceKer`, `YangBaxter.exists_nontrivial_isCongruence`,
  `YangBaxter.exists_nontrivial_not_isCongruence`, `YangBaxter.exists_nontrivial_isEpimorphism`,
  `YangBaxter.exists_nontrivial_not_isEpimorphism`.
- `lem:ybe-cycleset-equiv-nondegenerate`: `YangBaxter.CycleSetEquiv.isNondegenerate_iff`.
- `prop:ybe-cycleset-quotient`: `YangBaxter.CycleSet.IsCongruence.of_finite`,
  `YangBaxter.CycleSet.quotSigmaPerm`, `YangBaxter.CycleSet.instCycleSetQuotient`,
  `YangBaxter.CycleSet.instIsNondegenerateQuotient`, `YangBaxter.CycleSet.quotientMk`,
  `YangBaxter.CycleSet.isEpimorphism_quotientMk`, `YangBaxter.CycleSet.ker_quotientMk`.
- `rem:cycleset-infinite-congruence`: two-sided congruence requirements (`sigma_rel` and
  `sigma_symm_rel` in `YangBaxter.CycleSet.IsCongruence`) across infinite versus finite cycle sets
  (`YangBaxter.CycleSet.IsCongruence.of_finite`).

## References

* Valeriy Bardakov, Mahender Singh, *A Wells type exact sequence for non-degenerate unitary
  solutions of the Yang--Baxter equation*, arXiv:2102.12709 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace YangBaxter

/-- A cycle set is a type $X$ equipped with bijective left multiplications
$\sigma_x \in \mathrm{Sym}(X)$ ($x \cdot y = \sigma_x(y)$) satisfying Rump's cycle identity
$(x \cdot y) \cdot (x \cdot z) = (y \cdot x) \cdot (y \cdot z)$ for all $x, y, z \in X$. -/
class CycleSet (X : Type*) where
  /-- The bijective left multiplication map $\sigma_x : X \simeq X$, $y \mapsto x \cdot y$. -/
  sigma : X → Equiv.Perm X
  /-- Rump's cycle identity $\sigma_{\sigma_x(y)}(\sigma_x(z)) =
  \sigma_{\sigma_y(x)}(\sigma_y(z))$. -/
  cycle_eq : ∀ x y z : X, sigma (sigma x y) (sigma x z) = sigma (sigma y x) (sigma y z)

/-- Two `YangBaxter.CycleSet` structures on $X$ coincide iff their left multiplications agree. -/
@[ext] theorem CycleSet.ext {X : Type*} {c₁ c₂ : CycleSet X}
    (h : ∀ x y : X, @CycleSet.sigma X c₁ x y = @CycleSet.sigma X c₂ x y) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  exact funext fun x ↦ Equiv.ext (h x)

/-- Predicate that $\mathrm{op} : X \to X \to X$ defines a cycle set: every left translation is
bijective and Rump's cycle identity holds. -/
def IsCycleSetMul {X : Type*} (op : X → X → X) : Prop :=
  (∀ x : X, Function.Bijective (op x)) ∧
    ∀ x y z : X, op (op x y) (op x z) = op (op y x) (op y z)

/-- Definitional equality for `YangBaxter.IsCycleSetMul`. -/
lemma isCycleSetMul_def {X : Type*} (op : X → X → X) :
    IsCycleSetMul op = ((∀ x : X, Function.Bijective (op x)) ∧
      ∀ x y z : X, op (op x y) (op x z) = op (op y x) (op y z)) := rfl

@[simp, grind =] lemma isCycleSetMul_iff {X : Type*} (op : X → X → X) :
    IsCycleSetMul op ↔ (∀ x : X, Function.Bijective (op x)) ∧
      ∀ x y z : X, op (op x y) (op x z) = op (op y x) (op y z) := Iff.rfl

/-- Construct a `YangBaxter.CycleSet` structure from `YangBaxter.IsCycleSetMul`. -/
@[instance_reducible] noncomputable def CycleSet.ofIsCycleSetMul {X : Type*} {op : X → X → X}
    (h : IsCycleSetMul op) : CycleSet X where
  sigma x := Equiv.ofBijective (op x) (h.1 x)
  cycle_eq x y z := h.2 x y z

@[simp] lemma CycleSet.ofIsCycleSetMul_sigma_apply {X : Type*} {op : X → X → X}
    (h : IsCycleSetMul op) (x y : X) :
    @CycleSet.sigma X (CycleSet.ofIsCycleSetMul h) x y = op x y := rfl

/-- For any `YangBaxter.CycleSet`, $(x, y) \mapsto \sigma_x(y)$ satisfies
`YangBaxter.IsCycleSetMul`. -/
theorem CycleSet.isCycleSetMul_sigma (X : Type*) [CycleSet X] :
    IsCycleSetMul (fun x y : X ↦ CycleSet.sigma x y) :=
  ⟨fun x ↦ (CycleSet.sigma x).bijective, CycleSet.cycle_eq⟩

namespace CycleSet

section Identities

variable {X : Type*} [CycleSet X]

/-- In any cycle set $X$, $\sigma_{\sigma_x(y)} \circ \sigma_x = \sigma_{\sigma_y(x)} \circ
\sigma_y$ in $\mathrm{Sym}(X)$. -/
theorem sigma_mul_sigma (x y : X) :
    sigma (sigma x y) * sigma x = sigma (sigma y x) * sigma y :=
  Equiv.ext (cycle_eq x y)

/-- In any cycle set $X$, $\sigma_x^{-1} \circ \sigma_{\sigma_x(y)}^{-1} =
\sigma_y^{-1} \circ \sigma_{\sigma_y(x)}^{-1}$ in $\mathrm{Sym}(X)$. -/
theorem inv_mul_inv (x y : X) :
    (sigma x)⁻¹ * (sigma (sigma x y))⁻¹ = (sigma y)⁻¹ * (sigma (sigma y x))⁻¹ := by
  rw [← mul_inv_rev, ← mul_inv_rev, sigma_mul_sigma]

variable (X) in
/-- The squaring map $T : X \to X$, $x \mapsto x \cdot x = \sigma_x(x)$, of a cycle set $X$. -/
def sqMap (x : X) : X := sigma x x

variable (X) in
/-- Definitional equality for `YangBaxter.CycleSet.sqMap`. -/
lemma sqMap_def : sqMap X = fun x ↦ sigma x x := rfl

@[simp, grind =] lemma sqMap_apply (x : X) : sqMap X x = sigma x x := rfl

/-- In any cycle set $X$, $T(x \cdot y) = (y \cdot x) \cdot T(y)$ for all $x, y \in X$. -/
theorem sqMap_sigma (x y : X) : sqMap X (sigma x y) = sigma (sigma y x) (sqMap X y) :=
  cycle_eq x y y

/-- In any cycle set $X$, $T(\sigma_x^{-1}(y) \cdot x) = y \cdot T(x)$ for all $x, y \in X$. -/
theorem sqMap_sigma_symm_self (y x : X) :
    sqMap X (sigma ((sigma x).symm y) x) = sigma y (sqMap X x) := by
  simpa only [Equiv.apply_symm_apply] using sqMap_sigma ((sigma x).symm y) x

end Identities

/-- A cycle set $X$ is non-degenerate if the squaring map $x \mapsto x \cdot x$ is bijective. -/
class IsNondegenerate (X : Type*) [CycleSet X] : Prop where
  /-- Bijectivity of the squaring map $x \mapsto x \cdot x$. -/
  bijective_sqMap : Function.Bijective (sqMap X)

section Nondegenerate

variable {X : Type*} [CycleSet X]

/-- Characterization of `IsNondegenerate` by bijectivity of `sqMap`. -/
theorem isNondegenerate_iff : IsNondegenerate X ↔ Function.Bijective (sqMap X) :=
  ⟨fun h ↦ h.bijective_sqMap, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- The squaring map of a non-degenerate cycle set packaged as a permutation of $X$. -/
noncomputable def sqEquiv [IsNondegenerate X] : Equiv.Perm X :=
  Equiv.ofBijective (sqMap X) IsNondegenerate.bijective_sqMap

/-- Definitional equality for `YangBaxter.CycleSet.sqEquiv`. -/
lemma sqEquiv_def [IsNondegenerate X] :
    sqEquiv X = Equiv.ofBijective (sqMap X) IsNondegenerate.bijective_sqMap := rfl

@[simp, grind =] lemma sqEquiv_apply [IsNondegenerate X] (x : X) :
    sqEquiv X x = sigma x x := rfl

@[simp, grind =] lemma sigma_sqEquiv_symm [IsNondegenerate X] (x : X) :
    sigma ((sqEquiv X).symm x) ((sqEquiv X).symm x) = x := (sqEquiv X).apply_symm_apply x

@[simp, grind =] lemma sqEquiv_symm_sigma_self [IsNondegenerate X] (x : X) :
    (sqEquiv X).symm (sigma x x) = x := (sqEquiv X).symm_apply_apply x

/-- On a finite cycle set $X$, non-degeneracy is equivalent to injectivity of `sqMap`. -/
theorem isNondegenerate_iff_injective [Finite X] :
    IsNondegenerate X ↔ Function.Injective (sqMap X) :=
  isNondegenerate_iff.trans Finite.injective_iff_bijective.symm

/-- On a finite cycle set $X$, non-degeneracy is equivalent to surjectivity of `sqMap`. -/
theorem isNondegenerate_iff_surjective [Finite X] :
    IsNondegenerate X ↔ Function.Surjective (sqMap X) :=
  isNondegenerate_iff.trans Finite.surjective_iff_bijective.symm

end Nondegenerate

/-- The trivial cycle set structure on any type $Y$, with $\sigma_x = \mathrm{id}_Y$. -/
@[instance_reducible] def trivial (Y : Type*) : CycleSet Y where
  sigma _ := 1
  cycle_eq _ _ _ := rfl

@[simp, grind =] lemma trivial_sigma_apply (Y : Type*) (x y : Y) :
    @sigma Y (trivial Y) x y = y := rfl

/-- The trivial cycle set on any type $Y$ is non-degenerate. -/
theorem isNondegenerate_trivial (Y : Type*) : @IsNondegenerate Y (trivial Y) :=
  @IsNondegenerate.mk Y (trivial Y) Function.bijective_id

/-- Infinite cycle set on $\mathbb{Z}$ with $\sigma_x(y) := y - \max(x, 0)$ ($T(0) = T(1) = 0$). -/
@[instance_reducible] def intSubPos : CycleSet ℤ where
  sigma x := Equiv.addRight (-max x 0)
  cycle_eq x y z := by simp only [Equiv.coe_addRight]; omega

@[simp, grind =] lemma intSubPos_sigma_apply (x y : ℤ) :
    @sigma ℤ intSubPos x y = y - max x 0 := (sub_eq_add_neg y (max x 0)).symm

/-- The infinite cycle set `YangBaxter.CycleSet.intSubPos` on $\mathbb{Z}$ is not non-degenerate. -/
theorem not_isNondegenerate_intSubPos : ¬ @IsNondegenerate ℤ intSubPos :=
  fun h ↦ zero_ne_one (@h.bijective_sqMap.1 (0 : ℤ) 1 rfl)

section ToYBE

variable {X : Type*} [CycleSet X]

variable (X) in
/-- Rump's associated set-theoretic solution of the Yang--Baxter equation for a cycle set $X$,
given by $r(x, y) = (\sigma_x^{-1}(y), \sigma_x^{-1}(y) \cdot x)$. -/
def toYBE (p : X × X) : X × X := ((sigma p.1).symm p.2, sigma ((sigma p.1).symm p.2) p.1)

/-- Definitional equality for `YangBaxter.CycleSet.toYBE`. -/
lemma toYBE_def (p : X × X) :
    toYBE X p = ((sigma p.1).symm p.2, sigma ((sigma p.1).symm p.2) p.1) := rfl

@[simp, grind =] lemma toYBE_apply (x y : X) :
    toYBE X (x, y) = ((sigma x).symm y, sigma ((sigma x).symm y) x) := rfl

@[simp, grind =] lemma ybeLeft_toYBE (x y : X) : ybeLeft (toYBE X) x y = (sigma x).symm y := rfl

@[simp, grind =] lemma ybeRight_toYBE (y x : X) :
    ybeRight (toYBE X) y x = sigma ((sigma x).symm y) x := rfl

/-- Rump's associated map $r(x, y) = (\sigma_x^{-1}(y), \sigma_x^{-1}(y) \cdot x)$ is
involutive. -/
@[simp, grind =] theorem toYBE_involutive (p : X × X) : toYBE X (toYBE X p) = p := by
  rcases p with ⟨x, y⟩
  simp only [toYBE_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Rump's associated map `YangBaxter.CycleSet.toYBE` satisfies the Yang--Baxter equation. -/
theorem isYBESolution_toYBE : IsYBESolution (toYBE X) := by
  rw [isYBESolution_iff_forall]
  intro x y z
  let u : X := (sigma x).symm y
  let t : X := (sigma u).symm ((sigma (sigma u x)).symm z)
  have hy : y = sigma x u := ((sigma x).apply_symm_apply y).symm
  have hz : z = sigma (sigma u x) (sigma u t) := by simp only [t, Equiv.apply_symm_apply]
  rw [hy, hz]
  simp only [map12_apply, map23_apply, toYBE_apply, Equiv.symm_apply_apply]
  rw [cycle_eq u x t]
  simp only [Equiv.symm_apply_apply]
  rw [cycle_eq x t u]
  simp only [Equiv.symm_apply_apply, cycle_eq u t x]

/-- Rump's associated map `YangBaxter.CycleSet.toYBE` is an involutive Yang--Baxter solution. -/
theorem isInvolutiveYBESolution_toYBE : IsInvolutiveYBESolution (toYBE X) :=
  ⟨isYBESolution_toYBE, toYBE_involutive⟩

/-- Every left component map $\lambda_x(y) = \sigma_x^{-1}(y)$ of `toYBE` is bijective. -/
theorem bijective_ybeLeft_toYBE (x : X) : Function.Bijective (ybeLeft (toYBE X) x) :=
  (sigma x).symm.bijective

end ToYBE

section NondegenerateToYBE

variable {X : Type*} [CycleSet X] [IsNondegenerate X]

variable (X) in
/-- Explicit inverse $z \mapsto \sigma_{T^{-1}(\sigma_z^{-1}(T(y)))}^{-1}(z)$ of $\rho_y$ for a
non-degenerate cycle set $X$. -/
noncomputable def ybeRightInv (y z : X) : X :=
  (sigma ((sqEquiv X).symm ((sigma z).symm (sqMap X y)))).symm z

variable (X) in
/-- Definitional equality for `YangBaxter.CycleSet.ybeRightInv`. -/
lemma ybeRightInv_def (y : X) :
    ybeRightInv X y = fun z ↦ (sigma ((sqEquiv X).symm ((sigma z).symm (sqMap X y)))).symm z := rfl

@[simp, grind =] lemma ybeRightInv_apply (y z : X) :
    ybeRightInv X y z = (sigma ((sqEquiv X).symm ((sigma z).symm (sqMap X y)))).symm z := rfl

variable (X) in
/-- Right component permutation $\rho_y \in \mathrm{Sym}(X)$ of `toYBE` with inverse
`ybeRightInv`. -/
noncomputable def ybeRightPerm (y : X) : Equiv.Perm X where
  toFun := ybeRight (toYBE X) y
  invFun := ybeRightInv X y
  left_inv x := by
    let u := (sigma x).symm y
    have hsq : sqMap X y = sigma (sigma u x) (sqMap X u) := by
      rw [← (sigma x).apply_symm_apply y, sqMap_sigma]
    have hu : (sqEquiv X).symm ((sigma (sigma u x)).symm (sqMap X y)) = u := by
      rw [hsq, Equiv.symm_apply_apply, sqMap_apply, sqEquiv_symm_sigma_self]
    rw [ybeRight_apply, toYBE_apply, ybeRightInv_apply, hu, Equiv.symm_apply_apply]
  right_inv z := by
    let u := (sqEquiv X).symm ((sigma z).symm (sqMap X y))
    let x := (sigma u).symm z
    have hzx : sigma u x = z := (sigma u).apply_symm_apply z
    have hu : sqMap X u = (sigma z).symm (sqMap X y) := (sqEquiv X).apply_symm_apply _
    have hxu : sigma x u = y :=
      IsNondegenerate.bijective_sqMap.1 (by rw [sqMap_sigma, hzx, hu, Equiv.apply_symm_apply])
    have hxy : (sigma x).symm y = u := by rw [← hxu, Equiv.symm_apply_apply]
    rw [ybeRight_apply, toYBE_apply, ybeRightInv_apply, hxy, hzx]

/-- Definitional equality for `YangBaxter.CycleSet.ybeRightPerm`. -/
lemma ybeRightPerm_def (y : X) : (ybeRightPerm X y : X → X) = ybeRight (toYBE X) y := rfl

@[simp, grind =] lemma ybeRightPerm_apply (y x : X) :
    ybeRightPerm X y x = sigma ((sigma x).symm y) x := rfl

@[simp, grind =] lemma ybeRightPerm_symm_apply (y z : X) :
    (ybeRightPerm X y).symm z = ybeRightInv X y z := rfl

/-- If $X$ is non-degenerate, every right component map $\rho_y$ of `toYBE` is bijective. -/
theorem bijective_ybeRight_toYBE (y : X) : Function.Bijective (ybeRight (toYBE X) y) :=
  (ybeRightPerm X y).bijective

/-- If $X$ is non-degenerate, `toYBE` is a non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_toYBE : IsNondegenerateYBESolution (toYBE X) :=
  ⟨isYBESolution_toYBE, bijective_ybeLeft_toYBE, bijective_ybeRight_toYBE⟩

end NondegenerateToYBE

end CycleSet

/-- Predicate that $\mathrm{op} : X \to X \to X$ defines a non-degenerate cycle set. -/
def IsNondegenerateCycleSetMul {X : Type*} (op : X → X → X) : Prop :=
  IsCycleSetMul op ∧ Function.Bijective (fun x : X ↦ op x x)

/-- Definitional equality for `YangBaxter.IsNondegenerateCycleSetMul`. -/
lemma isNondegenerateCycleSetMul_def {X : Type*} (op : X → X → X) :
    IsNondegenerateCycleSetMul op =
      (IsCycleSetMul op ∧ Function.Bijective (fun x : X ↦ op x x)) := rfl

@[simp, grind =] lemma isNondegenerateCycleSetMul_iff {X : Type*} (op : X → X → X) :
    IsNondegenerateCycleSetMul op ↔
      IsCycleSetMul op ∧ Function.Bijective (fun x : X ↦ op x x) := Iff.rfl

/-- A bundled non-degenerate cycle set structure on a type $X$. -/
@[ext] structure NondegenerateCycleSet (X : Type*) extends CycleSet X where
  /-- Bijectivity of the squaring map $x \mapsto \sigma_x(x)$. -/
  bijective_sqMap : Function.Bijective (fun x : X ↦ sigma x x)

/-- Reinterpret a bundled `YangBaxter.NondegenerateCycleSet` as a `YangBaxter.CycleSet`. -/
add_decl_doc NondegenerateCycleSet.toCycleSet

/-- Canonical `IsNondegenerate` instance on a bundled `NondegenerateCycleSet`. -/
instance NondegenerateCycleSet.instIsNondegenerate {X : Type*}
    (cs : NondegenerateCycleSet X) : @CycleSet.IsNondegenerate X cs.toCycleSet :=
  @CycleSet.IsNondegenerate.mk X cs.toCycleSet cs.bijective_sqMap

/-- A bundled involutive non-degenerate set-theoretic solution of the Yang--Baxter equation on
$X$. -/
structure InvolutiveNondegenerateYBESolution (X : Type*) where
  /-- The underlying map $r : X \times X \to X \times X$. -/
  toFun : X × X → X × X
  /-- The map $r$ satisfies the set-theoretic Yang--Baxter equation. -/
  isYBESolution' : IsYBESolution toFun
  /-- The map $r$ is involutive: $r(r(p)) = p$. -/
  involutive' : ∀ p : X × X, toFun (toFun p) = p
  /-- Every left component map $\lambda_x$ is bijective. -/
  bijective_left' : ∀ x : X, Function.Bijective (ybeLeft toFun x)
  /-- Every right component map $\rho_y$ is bijective. -/
  bijective_right' : ∀ y : X, Function.Bijective (ybeRight toFun y)

namespace InvolutiveNondegenerateYBESolution

variable {X : Type*} (r : InvolutiveNondegenerateYBESolution X)

/-- `FunLike` instance coercing a bundled involutive non-degenerate Yang--Baxter solution to a map
$X \times X \to X \times X$. -/
instance instFunLike : FunLike (InvolutiveNondegenerateYBESolution X) (X × X) (X × X) where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for `YangBaxter.InvolutiveNondegenerateYBESolution`. -/
@[ext] lemma ext {r₁ r₂ : InvolutiveNondegenerateYBESolution X}
    (h : ∀ p : X × X, r₁ p = r₂ p) : r₁ = r₂ := DFunLike.ext r₁ r₂ h

@[simp, grind =] lemma toFun_eq_coe : r.toFun = r := rfl

@[simp, grind =] lemma mk_coe (f : X × X → X × X) (h₁ : IsYBESolution f) (h₂ : ∀ p, f (f p) = p)
    (h₃ : ∀ x, Function.Bijective (ybeLeft f x)) (h₄ : ∀ y, Function.Bijective (ybeRight f y))
    (p : X × X) : (⟨f, h₁, h₂, h₃, h₄⟩ : InvolutiveNondegenerateYBESolution X) p = f p := rfl

@[simp, grind =] lemma apply_apply (p : X × X) : r (r p) = p := r.involutive' p

/-- Every `InvolutiveNondegenerateYBESolution` satisfies `IsYBESolution`. -/
theorem isYBESolution : IsYBESolution r := r.isYBESolution'

/-- Every `InvolutiveNondegenerateYBESolution` satisfies `IsInvolutiveYBESolution`. -/
theorem isInvolutiveYBESolution : IsInvolutiveYBESolution r := ⟨r.isYBESolution', r.involutive'⟩

/-- Every `InvolutiveNondegenerateYBESolution` satisfies `IsNondegenerateYBESolution`. -/
theorem isNondegenerateYBESolution : IsNondegenerateYBESolution r :=
  ⟨r.isYBESolution', r.bijective_left', r.bijective_right'⟩

/-- The left component permutation $\lambda_x \in \mathrm{Sym}(X)$ of $r$. -/
noncomputable def leftPerm (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeLeft r x) (r.bijective_left' x)

/-- Definitional equality for `YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm`. -/
lemma leftPerm_def (x : X) :
    r.leftPerm x = Equiv.ofBijective (ybeLeft r x) (r.bijective_left' x) := rfl

@[simp, grind =] lemma leftPerm_apply (x y : X) : r.leftPerm x y = (r (x, y)).1 := rfl

/-- The right component permutation $\rho_y \in \mathrm{Sym}(X)$ of $r$. -/
noncomputable def rightPerm (y : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeRight r y) (r.bijective_right' y)

/-- Definitional equality for `YangBaxter.InvolutiveNondegenerateYBESolution.rightPerm`. -/
lemma rightPerm_def (y : X) :
    r.rightPerm y = Equiv.ofBijective (ybeRight r y) (r.bijective_right' y) := rfl

@[simp, grind =] lemma rightPerm_apply (y x : X) : r.rightPerm y x = (r (x, y)).2 := rfl

/-- The cycle set left multiplication $\sigma_x = \lambda_x^{-1}$ associated to $r$. -/
noncomputable def sigmaPerm (x : X) : Equiv.Perm X := (r.leftPerm x).symm

/-- Definitional equality for `YangBaxter.InvolutiveNondegenerateYBESolution.sigmaPerm`. -/
lemma sigmaPerm_def (x : X) : r.sigmaPerm x = (r.leftPerm x).symm := rfl

@[simp, grind =] lemma leftPerm_symm_apply (x y : X) :
    (r.leftPerm x).symm y = r.sigmaPerm x y := rfl

@[simp, grind =] lemma sigmaPerm_symm_apply (x y : X) :
    (r.sigmaPerm x).symm y = (r (x, y)).1 := rfl

/-- Left inverse cancellation $\sigma_x(\lambda_x(y)) = y$. -/
lemma sigmaPerm_leftPerm (x y : X) : r.sigmaPerm x (r.leftPerm x y) = y :=
  (r.leftPerm x).symm_apply_apply y

/-- Right inverse cancellation $\lambda_x(\sigma_x(y)) = y$. -/
lemma leftPerm_sigmaPerm (x y : X) : r.leftPerm x (r.sigmaPerm x y) = y :=
  (r.leftPerm x).apply_symm_apply y

/-- For any involutive non-degenerate Yang--Baxter solution $r$,
$\rho_y(x) = \sigma_{\lambda_x(y)}(x)$. -/
theorem rightPerm_eq_sigmaPerm_leftPerm (x y : X) :
    r.rightPerm y x = r.sigmaPerm (r.leftPerm x y) x := by
  rw [← r.sigmaPerm_leftPerm (r.leftPerm x y) (r.rightPerm y x)]
  exact congr_arg (r.sigmaPerm (r.leftPerm x y)) (congr_arg Prod.fst (r.apply_apply (x, y)))

/-- The cycle identity $\sigma_{\sigma_x(y)}(\sigma_x(z)) = \sigma_{\sigma_y(x)}(\sigma_y(z))$ for
$\sigma_x = \lambda_x^{-1}$. -/
theorem cycle_eq_sigmaPerm (x y z : X) :
    r.sigmaPerm (r.sigmaPerm x y) (r.sigmaPerm x z) =
      r.sigmaPerm (r.sigmaPerm y x) (r.sigmaPerm y z) := by
  let c := r.sigmaPerm (r.sigmaPerm x y) (r.sigmaPerm x z)
  have hybe := (isYBESolution_iff_forall r).mp r.isYBESolution' x (r.sigmaPerm x y) c
  simp only [map12_apply, map23_apply] at hybe
  have h1 : r.leftPerm (r.leftPerm x (r.sigmaPerm x y))
      (r.leftPerm (r.rightPerm (r.sigmaPerm x y) x) c) =
      r.leftPerm x (r.leftPerm (r.sigmaPerm x y) c) :=
    congr_arg (Prod.fst : X × X × X → X) hybe
  rw [r.leftPerm_sigmaPerm, r.rightPerm_eq_sigmaPerm_leftPerm, r.leftPerm_sigmaPerm] at h1
  have hc : r.leftPerm (r.sigmaPerm x y) c = r.sigmaPerm x z := r.leftPerm_sigmaPerm _ _
  rw [hc, r.leftPerm_sigmaPerm] at h1
  calc
    c = r.sigmaPerm (r.sigmaPerm y x) (r.leftPerm (r.sigmaPerm y x) c) :=
      (r.sigmaPerm_leftPerm (r.sigmaPerm y x) c).symm
    _ = r.sigmaPerm (r.sigmaPerm y x)
          (r.sigmaPerm y (r.leftPerm y (r.leftPerm (r.sigmaPerm y x) c))) :=
      congr_arg (r.sigmaPerm (r.sigmaPerm y x))
        (r.sigmaPerm_leftPerm y (r.leftPerm (r.sigmaPerm y x) c)).symm
    _ = r.sigmaPerm (r.sigmaPerm y x) (r.sigmaPerm y z) := by rw [h1]

/-- For every $y \in X$, $\sigma_{\rho_y^{-1}(y)}(\rho_y^{-1}(y)) = y$. -/
lemma sigmaPerm_rightPerm_symm_self (y : X) :
    r.sigmaPerm ((r.rightPerm y).symm y) ((r.rightPerm y).symm y) = y := by
  let x := (r.rightPerm y).symm y
  have hrx : r.rightPerm y x = y := (r.rightPerm y).apply_symm_apply y
  have hinvol : r.rightPerm (r.rightPerm y x) (r.leftPerm x y) = y :=
    congr_arg Prod.snd (r.apply_apply (x, y))
  rw [hrx] at hinvol
  have hlx : r.leftPerm x y = x := (r.rightPerm y).injective (hinvol.trans hrx.symm)
  exact (congr_arg (r.sigmaPerm x) hlx).symm.trans (r.sigmaPerm_leftPerm x y)

/-- Bijectivity of the squaring map $x \mapsto \sigma_x(x)$ associated to $r$. -/
theorem bijective_sqMap_sigmaPerm : Function.Bijective (fun x : X ↦ r.sigmaPerm x x) := by
  refine ⟨fun x₁ x₂ hsq ↦ ?_, fun y ↦ ⟨(r.rightPerm y).symm y, r.sigmaPerm_rightPerm_symm_self y⟩⟩
  dsimp only at hsq
  let y := r.sigmaPerm x₁ x₁
  have hr1 : r.rightPerm y x₁ = y := by rw [r.rightPerm_eq_sigmaPerm_leftPerm, r.leftPerm_sigmaPerm]
  have hr2 : r.rightPerm y x₂ = y := by
    dsimp only [y]; rw [r.rightPerm_eq_sigmaPerm_leftPerm, hsq, r.leftPerm_sigmaPerm]
  exact (r.rightPerm y).injective (hr1.trans hr2.symm)

/-- The bundled non-degenerate cycle set associated to $r$. -/
noncomputable def toNondegenerateCycleSet : NondegenerateCycleSet X where
  sigma := r.sigmaPerm
  cycle_eq := r.cycle_eq_sigmaPerm
  bijective_sqMap := r.bijective_sqMap_sigmaPerm

/-- Definitional equality for
`YangBaxter.InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet`. -/
lemma toNondegenerateCycleSet_def :
    r.toNondegenerateCycleSet =
      ⟨⟨r.sigmaPerm, r.cycle_eq_sigmaPerm⟩, r.bijective_sqMap_sigmaPerm⟩ := rfl

@[simp] lemma toNondegenerateCycleSet_sigma (x : X) :
    r.toNondegenerateCycleSet.sigma x = r.sigmaPerm x := rfl

/-- The inverse of the squaring map $x \mapsto \sigma_x(x)$ of `toNondegenerateCycleSet` is
$y \mapsto \rho_y^{-1}(y)$. -/
theorem sqEquiv_toCycleSet_symm_apply (y : X) :
    (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
      r.toNondegenerateCycleSet.instIsNondegenerate).symm y = (r.rightPerm y).symm y :=
  (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
    r.toNondegenerateCycleSet.instIsNondegenerate).injective
    ((Equiv.apply_symm_apply _ y).trans (r.sigmaPerm_rightPerm_symm_self y).symm)

end InvolutiveNondegenerateYBESolution

namespace NondegenerateCycleSet

variable {X : Type*}

/-- Bundled involutive non-degenerate Yang--Baxter solution of a `NondegenerateCycleSet`. -/
def toInvolutiveNondegenerateYBESolution (cs : NondegenerateCycleSet X) :
    InvolutiveNondegenerateYBESolution X where
  toFun := @CycleSet.toYBE X cs.toCycleSet
  isYBESolution' := @CycleSet.isYBESolution_toYBE X cs.toCycleSet
  involutive' := @CycleSet.toYBE_involutive X cs.toCycleSet
  bijective_left' := @CycleSet.bijective_ybeLeft_toYBE X cs.toCycleSet
  bijective_right' := @CycleSet.bijective_ybeRight_toYBE X cs.toCycleSet cs.instIsNondegenerate

/-- Definitional equality for
`YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution`. -/
lemma toInvolutiveNondegenerateYBESolution_def (cs : NondegenerateCycleSet X) :
    (cs.toInvolutiveNondegenerateYBESolution : X × X → X × X) =
      @CycleSet.toYBE X cs.toCycleSet := rfl

@[simp, grind =] lemma toInvolutiveNondegenerateYBESolution_apply
    (cs : NondegenerateCycleSet X) (x y : X) :
    cs.toInvolutiveNondegenerateYBESolution (x, y) =
      ((cs.sigma x).symm y, cs.sigma ((cs.sigma x).symm y) x) := rfl

variable (X) in
/-- Rump's canonical bijection between non-degenerate cycle sets on $X$ and involutive
non-degenerate Yang--Baxter solutions on $X$. -/
noncomputable def equivInvolutiveNondegenerateYBE :
    NondegenerateCycleSet X ≃ InvolutiveNondegenerateYBESolution X where
  toFun := toInvolutiveNondegenerateYBESolution
  invFun := InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet
  left_inv cs := by
    ext x y
    apply (cs.toInvolutiveNondegenerateYBESolution.leftPerm x).injective
    exact (cs.toInvolutiveNondegenerateYBESolution.leftPerm_sigmaPerm x y).trans
      ((cs.sigma x).symm_apply_apply y).symm
  right_inv r := InvolutiveNondegenerateYBESolution.ext fun ⟨x, y⟩ ↦
    Prod.ext rfl (r.rightPerm_eq_sigmaPerm_leftPerm x y).symm

/-- Definitional equality for
`YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE`. -/
lemma equivInvolutiveNondegenerateYBE_def (X : Type*) :
    (equivInvolutiveNondegenerateYBE X :
      NondegenerateCycleSet X → InvolutiveNondegenerateYBESolution X) =
        toInvolutiveNondegenerateYBESolution := rfl

@[simp, grind =] lemma equivInvolutiveNondegenerateYBE_apply (cs : NondegenerateCycleSet X) :
    equivInvolutiveNondegenerateYBE X cs = cs.toInvolutiveNondegenerateYBESolution := rfl

@[simp, grind =] lemma equivInvolutiveNondegenerateYBE_symm_apply
    (r : InvolutiveNondegenerateYBESolution X) :
    (equivInvolutiveNondegenerateYBE X).symm r = r.toNondegenerateCycleSet := rfl

end NondegenerateCycleSet

/-- A homomorphism of cycle sets $f : X \to Y$ is a map satisfying
$f(x \cdot y) = f(x) \cdot f(y)$ for all $x, y \in X$. -/
structure CycleSetHom (X Y : Type*) [CycleSet X] [CycleSet Y] where
  /-- The underlying function of a cycle set homomorphism. -/
  toFun : X → Y
  /-- Preservation of the cycle set operation: $f(\sigma_x(y)) = \sigma_{f(x)}(f(y))$. -/
  map_sigma' : ∀ x y : X, toFun (CycleSet.sigma x y) = CycleSet.sigma (toFun x) (toFun y)

namespace CycleSetHom

variable {X Y Z W : Type*} [CycleSet X] [CycleSet Y] [CycleSet Z] [CycleSet W]

/-- `FunLike` instance for cycle set homomorphisms. -/
instance instFunLike : FunLike (CycleSetHom X Y) X Y where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Extensionality for `YangBaxter.CycleSetHom`. -/
@[ext] lemma ext {f₁ f₂ : CycleSetHom X Y} (h : ∀ x : X, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =] lemma toFun_eq_coe (f : CycleSetHom X Y) : f.toFun = f := rfl

@[simp, grind =]
lemma mk_coe (f : X → Y) (h : ∀ x y : X, f (CycleSet.sigma x y) = CycleSet.sigma (f x) (f y))
    (x : X) : (⟨f, h⟩ : CycleSetHom X Y) x = f x := rfl

@[simp, grind =] lemma map_sigma (f : CycleSetHom X Y) (x y : X) :
    f (CycleSet.sigma x y) = CycleSet.sigma (f x) (f y) := f.map_sigma' x y

/-- Every cycle set homomorphism commutes with inverse left multiplications $\sigma_x^{-1}$. -/
@[simp, grind =] theorem map_sigma_symm (f : CycleSetHom X Y) (x y : X) :
    f ((CycleSet.sigma x).symm y) = (CycleSet.sigma (f x)).symm (f y) :=
  (CycleSet.sigma (f x)).injective (by
    rw [← f.map_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- Every cycle set homomorphism commutes with `YangBaxter.CycleSet.sqMap`. -/
@[grind =] theorem map_sqMap (f : CycleSetHom X Y) (x : X) :
    f (CycleSet.sqMap X x) = CycleSet.sqMap Y (f x) := f.map_sigma x x

variable (X) in
/-- The identity homomorphism of a cycle set $X$. -/
def id : CycleSetHom X X where
  toFun x := x
  map_sigma' _ _ := rfl

/-- Definitional equality for `YangBaxter.CycleSetHom.id`. -/
lemma id_def : (CycleSetHom.id X : X → X) = _root_.id := rfl

@[simp, grind =] lemma id_apply (x : X) : CycleSetHom.id X x = x := rfl

/-- Composition of cycle set homomorphisms. -/
def comp (g : CycleSetHom Y Z) (f : CycleSetHom X Y) : CycleSetHom X Z where
  toFun x := g (f x)
  map_sigma' x y := by rw [f.map_sigma, g.map_sigma]

/-- Definitional equality for `YangBaxter.CycleSetHom.comp`. -/
lemma comp_def (g : CycleSetHom Y Z) (f : CycleSetHom X Y) : (g.comp f : X → Z) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : CycleSetHom Y Z) (f : CycleSetHom X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

/-- Right identity law for composition of cycle set homomorphisms. -/
@[simp, grind =] theorem comp_id (f : CycleSetHom X Y) : f.comp (CycleSetHom.id X) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for composition of cycle set homomorphisms. -/
@[simp, grind =] theorem id_comp (f : CycleSetHom X Y) : (CycleSetHom.id Y).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of cycle set homomorphisms. -/
theorem comp_assoc (h : CycleSetHom Z W) (g : CycleSetHom Y Z) (f : CycleSetHom X Y) :
    h.comp (g.comp f) = (h.comp g).comp f := ext fun _ ↦ rfl

/-- A cycle set homomorphism $f : X \to Y$ is an epimorphism if it is surjective. -/
def IsEpimorphism (f : CycleSetHom X Y) : Prop := Function.Surjective f

/-- Definitional equality for `YangBaxter.CycleSetHom.IsEpimorphism`. -/
lemma isEpimorphism_def (f : CycleSetHom X Y) : f.IsEpimorphism = Function.Surjective f := rfl

@[simp, grind =] lemma isEpimorphism_iff (f : CycleSetHom X Y) :
    f.IsEpimorphism ↔ Function.Surjective f := Iff.rfl

end CycleSetHom

/-- An isomorphism (equivalence) of cycle sets $e : X \simeq Y$ is a bijection commuting with left
multiplications: $e(\sigma_x(y)) = \sigma_{e(x)}(e(y))$ for all $x, y \in X$. -/
structure CycleSetEquiv (X Y : Type*) [CycleSet X] [CycleSet Y] extends X ≃ Y where
  /-- Preservation of the cycle set operation: $e(\sigma_x(y)) = \sigma_{e(x)}(e(y))$. -/
  map_sigma' : ∀ x y : X, toFun (CycleSet.sigma x y) = CycleSet.sigma (toFun x) (toFun y)

/-- Reinterpret a `YangBaxter.CycleSetEquiv` as an `Equiv`. -/
add_decl_doc CycleSetEquiv.toEquiv

namespace CycleSetEquiv

variable {X Y Z : Type*} [CycleSet X] [CycleSet Y] [CycleSet Z]

/-- `EquivLike` instance for cycle set equivalences. -/
instance instEquivLike : EquivLike (CycleSetEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.ext (congr_fun h₁)

/-- Extensionality for `YangBaxter.CycleSetEquiv`. -/
@[ext] lemma ext {e₁ e₂ : CycleSetEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma toEquiv_apply (e : CycleSetEquiv X Y) (x : X) : e.toEquiv x = e x := rfl

/-- Underlying `YangBaxter.CycleSetHom` of a cycle set equivalence. -/
def toCycleSetHom (e : CycleSetEquiv X Y) : CycleSetHom X Y where
  toFun := e
  map_sigma' := e.map_sigma'

/-- Definitional equality for `YangBaxter.CycleSetEquiv.toCycleSetHom`. -/
lemma toCycleSetHom_def (e : CycleSetEquiv X Y) : (e.toCycleSetHom : X → Y) = e := rfl

@[simp, grind =] lemma toCycleSetHom_apply (e : CycleSetEquiv X Y) (x : X) :
    e.toCycleSetHom x = e x := rfl

@[simp, grind =] lemma map_sigma (e : CycleSetEquiv X Y) (x y : X) :
    e (CycleSet.sigma x y) = CycleSet.sigma (e x) (e y) := e.map_sigma' x y

@[simp, grind =] lemma map_sigma_symm (e : CycleSetEquiv X Y) (x y : X) :
    e ((CycleSet.sigma x).symm y) = (CycleSet.sigma (e x)).symm (e y) :=
  e.toCycleSetHom.map_sigma_symm x y

/-- Every cycle set equivalence commutes with `YangBaxter.CycleSet.sqMap`. -/
@[grind =] lemma map_sqMap (e : CycleSetEquiv X Y) (x : X) :
    e (CycleSet.sqMap X x) = CycleSet.sqMap Y (e x) := e.map_sigma x x

variable (X) in
/-- Identity cycle set equivalence on $X$. -/
def refl : CycleSetEquiv X X where
  toEquiv := Equiv.refl X
  map_sigma' _ _ := rfl

/-- Definitional equality for `YangBaxter.CycleSetEquiv.refl`. -/
lemma refl_def : (CycleSetEquiv.refl X).toEquiv = Equiv.refl X := rfl

@[simp, grind =] lemma refl_apply (x : X) : CycleSetEquiv.refl X x = x := rfl

/-- Inverse of a cycle set equivalence $e : X \simeq Y$. -/
def symm (e : CycleSetEquiv X Y) : CycleSetEquiv Y X where
  toEquiv := e.toEquiv.symm
  map_sigma' y₁ y₂ := by
    have h := congr_arg e.invFun (e.map_sigma' (e.invFun y₁) (e.invFun y₂))
    rw [e.left_inv, e.right_inv, e.right_inv] at h
    exact h.symm

/-- Definitional equality for `YangBaxter.CycleSetEquiv.symm`. -/
lemma symm_def (e : CycleSetEquiv X Y) : e.symm.toEquiv = e.toEquiv.symm := rfl

@[simp, grind =] lemma toEquiv_symm_apply (e : CycleSetEquiv X Y) (y : Y) :
    e.toEquiv.symm y = e.symm y := rfl

@[simp, grind =] lemma refl_symm : (CycleSetEquiv.refl X).symm = CycleSetEquiv.refl X := rfl

@[simp, grind =] lemma apply_symm_apply (e : CycleSetEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp, grind =] lemma symm_apply_apply (e : CycleSetEquiv X Y) (x : X) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma symm_symm (e : CycleSetEquiv X Y) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Transitive composition of cycle set equivalences $e_1 : X \simeq Y$ and $e_2 : Y \simeq Z$. -/
def trans (e₁ : CycleSetEquiv X Y) (e₂ : CycleSetEquiv Y Z) : CycleSetEquiv X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_sigma' x y := (congr_arg e₂.toFun (e₁.map_sigma' x y)).trans (e₂.map_sigma' _ _)

/-- Definitional equality for `YangBaxter.CycleSetEquiv.trans`. -/
lemma trans_def (e₁ : CycleSetEquiv X Y) (e₂ : CycleSetEquiv Y Z) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

@[simp, grind =] lemma trans_apply (e₁ : CycleSetEquiv X Y) (e₂ : CycleSetEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] lemma trans_symm_apply (e₁ : CycleSetEquiv X Y) (e₂ : CycleSetEquiv Y Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Non-degeneracy of cycle sets is invariant under cycle set equivalences. -/
theorem isNondegenerate_iff (e : CycleSetEquiv X Y) :
    CycleSet.IsNondegenerate X ↔ CycleSet.IsNondegenerate Y := by
  have h : CycleSet.sqMap Y ∘ e = e ∘ CycleSet.sqMap X := funext fun x ↦ (e.map_sqMap x).symm
  rw [CycleSet.isNondegenerate_iff, CycleSet.isNondegenerate_iff,
    ← (EquivLike.bijective e).of_comp_iff, ← (EquivLike.bijective e).of_comp_iff', h]

end CycleSetEquiv

namespace CycleSet

/-- A congruence on an arbitrary cycle set $X$ is an equivalence relation compatible with both
left multiplication $\sigma_x$ and inverse left multiplication $\sigma_x^{-1}$. -/
class IsCongruence (X : Type*) [CycleSet X] (c : Setoid X) : Prop where
  /-- Compatibility with left multiplication $\sigma_x$. -/
  sigma_rel : ∀ ⦃x y x' y' : X⦄, c x y → c x' y' → c (sigma x x') (sigma y y')
  /-- Compatibility with inverse left multiplication $\sigma_x^{-1}$. -/
  sigma_symm_rel :
    ∀ ⦃x y x' y' : X⦄, c x y → c x' y' → c ((sigma x).symm x') ((sigma y).symm y')

section CongruenceAPI

variable {X Y : Type*} [CycleSet X] [CycleSet Y]

/-- Characterization of `IsCongruence` by compatibility with $\sigma_x$ and $\sigma_x^{-1}$. -/
theorem isCongruence_iff (c : Setoid X) :
    IsCongruence X c ↔
      (∀ ⦃x y x' y' : X⦄, c x y → c x' y' → c (sigma x x') (sigma y y')) ∧
        ∀ ⦃x y x' y' : X⦄, c x y → c x' y' → c ((sigma x).symm x') ((sigma y).symm y') :=
  ⟨fun h ↦ ⟨h.sigma_rel, h.sigma_symm_rel⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The equality relation $\bot$ is a congruence on any cycle set $X$. -/
instance instIsCongruenceBot : IsCongruence X (⊥ : Setoid X) where
  sigma_rel _ _ _ _ (h₁ : _ = _) (h₂ : _ = _) := h₁ ▸ h₂ ▸ rfl
  sigma_symm_rel _ _ _ _ (h₁ : _ = _) (h₂ : _ = _) := h₁ ▸ h₂ ▸ rfl

/-- The universal relation $\top$ is a congruence on any cycle set $X$. -/
instance instIsCongruenceTop : IsCongruence X (⊤ : Setoid X) where
  sigma_rel _ _ _ _ _ _ := _root_.trivial
  sigma_symm_rel _ _ _ _ _ _ := _root_.trivial

/-- The kernel equivalence relation of any cycle set homomorphism is a congruence. -/
instance _root_.YangBaxter.CycleSetHom.instIsCongruenceKer (f : CycleSetHom X Y) :
    IsCongruence X (Setoid.ker f) where
  sigma_rel x y x' y' (h₁ : f x = f y) (h₂ : f x' = f y') := by
    rw [Setoid.ker_def, f.map_sigma, f.map_sigma, h₁, h₂]
  sigma_symm_rel x y x' y' (h₁ : f x = f y) (h₂ : f x' = f y') := by
    rw [Setoid.ker_def, f.map_sigma_symm, f.map_sigma_symm, h₁, h₂]

/-- On a finite cycle set $X$, forward compatibility with $\sigma_x$ automatically implies
$\sigma_x^{-1}$-compatibility and hence `IsCongruence`. -/
theorem IsCongruence.of_finite [Finite X] {c : Setoid X}
    (h : ∀ ⦃x y x' y' : X⦄, c x y → c x' y' → c (sigma x x') (sigma y y')) :
    IsCongruence X c where
  sigma_rel := h
  sigma_symm_rel x y x' y' hxy hx'y' := by
    let qf : X → Quotient c → Quotient c := fun a ↦
      Quotient.map (sigma a) (fun _ _ hab ↦ h (c.refl a) hab)
    have hsurj : Function.Surjective (qf x) := fun q ↦
      Quotient.inductionOn q fun z ↦
        ⟨⟦(sigma x).symm z⟧, Quotient.sound (by rw [Equiv.apply_symm_apply])⟩
    have hinj : Function.Injective (qf x) := (Finite.surjective_iff_bijective.mp hsurj).1
    have hqeq : qf x = qf y :=
      funext fun q ↦ Quotient.inductionOn q fun z ↦ Quotient.sound (h hxy (c.refl z))
    refine Quotient.exact (hinj ?_)
    calc
      qf x ⟦(sigma x).symm x'⟧ = ⟦x'⟧ := Quotient.sound (by rw [Equiv.apply_symm_apply])
      _ = ⟦y'⟧ := Quotient.sound hx'y'
      _ = qf y ⟦(sigma y).symm y'⟧ := (Quotient.sound (by rw [Equiv.apply_symm_apply])).symm
      _ = qf x ⟦(sigma y).symm y'⟧ := by rw [hqeq]

/-- Permutation $[y] \mapsto [x \cdot y]$ of `Quotient c` induced by $\sigma_x$. -/
def quotSigmaPerm (c : Setoid X) [IsCongruence X c] (x : X) : Equiv.Perm (Quotient c) where
  toFun := Quotient.map (sigma x) (fun _ _ hab ↦ IsCongruence.sigma_rel (c.refl x) hab)
  invFun := Quotient.map (sigma x).symm (fun _ _ hab ↦ IsCongruence.sigma_symm_rel (c.refl x) hab)
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound (by rw [Equiv.symm_apply_apply])
  right_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound (by rw [Equiv.apply_symm_apply])

/-- Definitional equality for `YangBaxter.CycleSet.quotSigmaPerm`. -/
lemma quotSigmaPerm_def (c : Setoid X) [IsCongruence X c] (x : X) :
    (quotSigmaPerm c x : Quotient c → Quotient c) =
      Quotient.map (sigma x) (fun _ _ hab ↦ IsCongruence.sigma_rel (c.refl x) hab) := rfl

@[simp, grind =] lemma quotSigmaPerm_mk (c : Setoid X) [IsCongruence X c] (x y : X) :
    quotSigmaPerm c x (Quotient.mk c y) = Quotient.mk c (sigma x y) := rfl

@[simp, grind =] lemma quotSigmaPerm_symm_mk (c : Setoid X) [IsCongruence X c] (x y : X) :
    (quotSigmaPerm c x).symm (Quotient.mk c y) = Quotient.mk c ((sigma x).symm y) := rfl

/-- Canonical quotient cycle set structure on `Quotient c` for a congruence $c$ on any cycle set
$X$ of arbitrary cardinality. -/
instance instCycleSetQuotient (c : Setoid X) [IsCongruence X c] : CycleSet (Quotient c) where
  sigma := Quotient.lift (quotSigmaPerm c) fun _ _ hxy ↦
    Equiv.ext fun q ↦ Quotient.inductionOn q fun z ↦
      Quotient.sound (IsCongruence.sigma_rel hxy (c.refl z))
  cycle_eq q₁ q₂ q₃ :=
    Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ Quotient.sound (by rw [cycle_eq])

@[simp, grind =] lemma sigma_quotientMk (c : Setoid X) [IsCongruence X c] (x y : X) :
    sigma (Quotient.mk c x) (Quotient.mk c y) = Quotient.mk c (sigma x y) := rfl

@[simp, grind =] lemma sigma_symm_quotientMk (c : Setoid X) [IsCongruence X c] (x y : X) :
    (sigma (Quotient.mk c x)).symm (Quotient.mk c y) = Quotient.mk c ((sigma x).symm y) := rfl

@[simp, grind =] lemma sqMap_quotientMk (c : Setoid X) [IsCongruence X c] (x : X) :
    sqMap (Quotient c) (Quotient.mk c x) = Quotient.mk c (sqMap X x) := rfl

/-- If $X$ is finite and non-degenerate, the quotient cycle set `Quotient c` is non-degenerate. -/
instance instIsNondegenerateQuotient [Finite X] [IsNondegenerate X]
    (c : Setoid X) [IsCongruence X c] : IsNondegenerate (Quotient c) :=
  isNondegenerate_iff_surjective.mpr fun q ↦
    Quotient.inductionOn q fun y ↦
      (IsNondegenerate.bijective_sqMap.2 y).elim fun x hx ↦
        ⟨Quotient.mk c x, by rw [sqMap_quotientMk, hx]⟩

/-- Canonical quotient epimorphism $\pi_c : X \to X/c$ onto `Quotient c`. -/
def quotientMk (c : Setoid X) [IsCongruence X c] : CycleSetHom X (Quotient c) where
  toFun := Quotient.mk c
  map_sigma' _ _ := rfl

/-- Definitional equality for `YangBaxter.CycleSet.quotientMk`. -/
lemma quotientMk_def (c : Setoid X) [IsCongruence X c] :
    (quotientMk (X := X) c : X → Quotient c) = Quotient.mk c := rfl

@[simp, grind =] lemma quotientMk_apply (c : Setoid X) [IsCongruence X c] (x : X) :
    quotientMk c x = Quotient.mk c x := rfl

/-- The canonical projection `quotientMk` is an epimorphism of cycle sets. -/
theorem isEpimorphism_quotientMk (c : Setoid X) [IsCongruence X c] :
    (quotientMk (X := X) c).IsEpimorphism := Quotient.mk_surjective

/-- The kernel congruence of `quotientMk` is $c$. -/
@[simp, grind =] theorem ker_quotientMk (c : Setoid X) [IsCongruence X c] :
    Setoid.ker (quotientMk (X := X) c) = c := Setoid.ext fun _ _ ↦ Quotient.eq

end CongruenceAPI

end CycleSet

/-- Positive witness for `YangBaxter.IsCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_isCycleSetMul :
    ∃ (Y : Type) (op : Y → Y → Y), Nontrivial Y ∧ IsCycleSetMul op :=
  ⟨ℤ, fun _ y ↦ y + 1, inferInstance,
    ⟨fun _ ↦ (Equiv.addRight (1 : ℤ)).bijective, fun _ _ _ ↦ rfl⟩⟩

/-- Negative witness for `YangBaxter.IsCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isCycleSetMul :
    ∃ (Y : Type) (op : Y → Y → Y), Nontrivial Y ∧ ¬ IsCycleSetMul op :=
  ⟨ℤ, fun _ _ ↦ 0, inferInstance, fun h ↦ zero_ne_one (@(h.1 0).1 0 1 rfl)⟩

/-- Positive witness for `YangBaxter.IsNondegenerateCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_isNondegenerateCycleSetMul :
    ∃ (Y : Type) (op : Y → Y → Y), Nontrivial Y ∧ IsNondegenerateCycleSetMul op :=
  ⟨ℤ, fun _ y ↦ y + 1, inferInstance,
    ⟨⟨fun _ ↦ (Equiv.addRight (1 : ℤ)).bijective, fun _ _ _ ↦ rfl⟩,
      (Equiv.addRight (1 : ℤ)).bijective⟩⟩

/-- Negative witness for `YangBaxter.IsNondegenerateCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isNondegenerateCycleSetMul :
    ∃ (Y : Type) (op : Y → Y → Y), Nontrivial Y ∧ ¬ IsNondegenerateCycleSetMul op :=
  ⟨ℤ, fun x y ↦ @CycleSet.sigma ℤ CycleSet.intSubPos x y, inferInstance,
    fun h ↦ CycleSet.not_isNondegenerate_intSubPos
      (@CycleSet.IsNondegenerate.mk ℤ CycleSet.intSubPos h.2)⟩

/-- Positive witness for `YangBaxter.CycleSet.IsNondegenerate` on a nontrivial carrier. -/
theorem exists_nontrivial_isNondegenerate :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ @CycleSet.IsNondegenerate Y inst := by
  let iz : CycleSet ℤ := ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩
  exact ⟨ℤ, iz, inferInstance, @CycleSet.IsNondegenerate.mk ℤ iz (Equiv.addRight (1 : ℤ)).bijective⟩

/-- Negative witness for `YangBaxter.CycleSet.IsNondegenerate` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isNondegenerate :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @CycleSet.IsNondegenerate Y inst :=
  ⟨ℤ, CycleSet.intSubPos, inferInstance, CycleSet.not_isNondegenerate_intSubPos⟩

/-- Positive witness for `YangBaxter.CycleSet.IsCongruence` on a nontrivial carrier. -/
theorem exists_nontrivial_isCongruence :
    ∃ (Y : Type) (inst : CycleSet Y) (c : Setoid Y),
      Nontrivial Y ∧ @CycleSet.IsCongruence Y inst c := by
  let iz : CycleSet ℤ := ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩
  let iz2 : CycleSet (ZMod 2) := ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩
  let f : @CycleSetHom ℤ (ZMod 2) iz iz2 := ⟨Int.cast, fun _ y ↦ Int.cast_add y 1⟩
  exact ⟨ℤ, iz, Setoid.ker f, inferInstance, @CycleSetHom.instIsCongruenceKer ℤ (ZMod 2) iz iz2 f⟩

/-- Negative witness for `YangBaxter.CycleSet.IsCongruence` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isCongruence :
    ∃ (Y : Type) (inst : CycleSet Y) (c : Setoid Y),
      Nontrivial Y ∧ ¬ @CycleSet.IsCongruence Y inst c :=
  ⟨ZMod 3, ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩,
    Setoid.ker (fun x : ZMod 3 ↦ decide (x = 2)), ⟨⟨0, 1, by decide⟩⟩,
    fun hc ↦ Bool.false_ne_true (@hc.sigma_rel 0 0 0 1 rfl rfl)⟩

/-- Positive witness for `YangBaxter.CycleSetHom.IsEpimorphism` between nontrivial carriers. -/
theorem exists_nontrivial_isEpimorphism :
    ∃ (X Y : Type) (ix : CycleSet X) (iy : CycleSet Y) (f : @CycleSetHom X Y ix iy),
      Nontrivial X ∧ Nontrivial Y ∧ @CycleSetHom.IsEpimorphism X Y ix iy f := by
  let iz : CycleSet ℤ := ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩
  let iz2 : CycleSet (ZMod 2) := ⟨fun _ ↦ Equiv.addRight 1, fun _ _ _ ↦ rfl⟩
  let f : @CycleSetHom ℤ (ZMod 2) iz iz2 := ⟨Int.cast, fun _ y ↦ Int.cast_add y 1⟩
  exact ⟨ℤ, ZMod 2, iz, iz2, f, inferInstance, inferInstance, ZMod.intCast_surjective⟩

/-- Negative witness for `YangBaxter.CycleSetHom.IsEpimorphism` between nontrivial carriers. -/
theorem exists_nontrivial_not_isEpimorphism :
    ∃ (X Y : Type) (ix : CycleSet X) (iy : CycleSet Y) (f : @CycleSetHom X Y ix iy),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ @CycleSetHom.IsEpimorphism X Y ix iy f :=
  ⟨ℤ, ℤ, CycleSet.trivial ℤ, CycleSet.trivial ℤ,
    @CycleSetHom.mk ℤ ℤ (CycleSet.trivial ℤ) (CycleSet.trivial ℤ) (fun _ ↦ 0) (fun _ _ ↦ rfl),
    inferInstance, inferInstance, fun h ↦ Exists.elim (h 1) fun _ h01 ↦ zero_ne_one h01⟩

end YangBaxter
