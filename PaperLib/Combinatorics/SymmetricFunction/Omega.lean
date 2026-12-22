module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# The Fundamental Involution, Forgotten Symmetric Functions, and the Hopf Antipode

Over a commutative ring `R`, `SymmetricFunction R` is freely generated both by `e₁, e₂, …`
(`SymmetricFunction.esymmAlgEquiv`) and by `h₁, h₂, …` (`SymmetricFunction.hsymmAlgEquiv`).
Complementing the fundamental involution `ω`, forgotten symmetric functions, Hall inner product,
and Hopf algebra structure in `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.*` and
`TauCeti.Algebra.HopfAlgebra.Antipode`, this module develops:

- uniqueness characterizations of `ω` and forgotten-basis coordinate and dual Kostka identities;
- Hall adjointness and `ω`-conjugation for `PaperLib`'s `stableSkewSchur`;
- bialgebra compatibility (`SymmetricFunction.omegaBialgEquiv`), the graded sign automorphism
  (`SymmetricFunction.degreeSignAlgEquiv`), the factorization `S = σ_± ∘ ω`, and explicit Hopf
  antipode formulas across the classical partition bases.

## Main declarations

- `SymmetricFunction.omega_def`, `SymmetricFunction.algHom_eq_omega_iff`, `stableForgotten_zero`
- `stableHallInner_stableOmega_left`, `stableForgottenBasis_repr_apply`,
  `stableHallInner_stableEsymmPart_left`,
  `stableSchur_eq_sum_kostkaNumber_smul_stableForgotten`,
  `stableForgottenBasis_repr_stableSchur`
- `stableHallInner_stableSkewSchur_left`, `stableHallInner_stableSkewSchur_right`,
  `SymmetricFunction.hallInner_of_stableSkewSchur_left`,
  `SymmetricFunction.omega_of_stableSkewSchur`, `stableOmega_stableSkewSchur`
- `SymmetricFunction.omegaBialgEquiv`, `SymmetricFunction.degreeSignAlgEquiv`,
  `SymmetricFunction.antipode_eq_degreeSignAlgEquiv_omega`,
  `SymmetricFunction.antipodeAlgEquiv_eq_omega_trans_degreeSignAlgEquiv`,
  `SymmetricFunction.antipode_of_stableSchur`, `SymmetricFunction.antipode_of_stableSkewSchur`
-/

public section

namespace TauCeti
open DirectSum Finset MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

/-! ### The fundamental involution `ω` and its homogeneous components -/

namespace SymmetricFunction
section Omega
variable (R : Type*) [CommRing R]

/-- Characterization of `omega` as `(esymmAlgEquiv R).symm.trans (hsymmAlgEquiv R)`. -/
theorem omega_def : omega R = (esymmAlgEquiv R).symm.trans (hsymmAlgEquiv R) :=
  AlgEquiv.ext fun x ↦ by
    obtain ⟨p, rfl⟩ := (esymmAlgEquiv R).surjective x
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, esymmAlgEquiv_apply,
      hsymmAlgEquiv_apply, omega_esymmAlgHom]
variable {R}

/-- Uniqueness of `omega`: an $R$-algebra endomorphism of $\Lambda_R$ equals $\omega$ iff it sends
$e_{r+1}$ to $h_{r+1}$ for all $r \in \mathbb{N}$. -/
theorem algHom_eq_omega_iff {φ : SymmetricFunction R →ₐ[R] SymmetricFunction R} :
    φ = (omega R).toAlgHom ↔ ∀ r : ℕ, φ (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) =
      DirectSum.of _ (r + 1) (stableHsymm R (r + 1)) :=
  ⟨fun h r ↦ by rw [h]; exact omega_of_stableEsymm R (r + 1),
    fun h ↦ algHom_ext fun r ↦ (h r).trans (omega_of_stableEsymm R (r + 1)).symm⟩
end Omega
end SymmetricFunction

section StableOmegaAndForgotten
variable {R : Type*} [CommRing R]

/-- Evaluating `stableOmega R n f` reads the degree-$n$ component of `omega R (of _ n f)`. -/
theorem stableOmega_apply_eq_omega_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    stableOmega R n f = SymmetricFunction.omega R (DirectSum.of _ n f) n := by
  rw [SymmetricFunction.omega_of, DirectSum.of_eq_same]

/-- In degree $0$, the forgotten symmetric function $f_{\emptyset}$ equals $1$. -/
@[simp, grind =] theorem stableForgotten_zero (μ : (0 : ℕ).Partition) :
    stableForgotten R μ = stableSymmetricOne R := by
  rw [← stableOmega_stableMsymm, stableMsymm_zero, stableOmega_stableSymmetricOne]
end StableOmegaAndForgotten

/-! ### Hall adjointness, forgotten basis coordinates, dual Kostka rules, and skew conjugation -/

section ForgottenDuality
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Self-adjointness of `stableOmega` with respect to `stableHallInner`. -/
theorem stableHallInner_stableOmega_left (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableOmega R n f) g = stableHallInner R n f (stableOmega R n g) := by
  conv_lhs => rw [← stableOmega_stableOmega R n g]
  exact stableHallInner_stableOmega R f (stableOmega R n g)

/-- Coordinates of `stableForgotten R μ` in `stableForgottenBasis R n`. -/
@[simp, grind =] theorem stableForgottenBasis_repr_stableForgotten (μ : n.Partition) :
    (stableForgottenBasis R n).repr (stableForgotten R μ) = Finsupp.single μ 1 := by
  rw [← stableForgottenBasis_apply R, Module.Basis.repr_self]

/-- Coordinates in `stableForgottenBasis` agree with `stableMsymmBasis` after `stableOmega`. -/
theorem stableForgottenBasis_repr_apply (f : stableSymmetricSubmodule R n) (μ : n.Partition) :
    (stableForgottenBasis R n).repr f μ = (stableMsymmBasis R n).repr (stableOmega R n f) μ := by
  have hb : stableForgottenBasis R n = (stableMsymmBasis R n).map (stableOmega R n) :=
    Module.Basis.eq_of_apply_eq fun ν ↦ by
      rw [stableForgottenBasis_apply, Module.Basis.map_apply, stableMsymmBasis_apply,
        stableOmega_stableMsymm]
  rw [hb, Module.Basis.map_repr, LinearEquiv.trans_apply, stableOmega_symm]

/-- Pairing $e_\lambda$ on the left extracts the $\lambda$-coordinate in `stableForgottenBasis`. -/
@[simp, grind =] theorem stableHallInner_stableEsymmPart_left (lam : n.Partition)
    (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableEsymmPart R lam) f = (stableForgottenBasis R n).repr f lam := by
  rw [← stableOmega_stableHsymmPart R lam, stableHallInner_stableOmega_left,
    stableHallInner_stableHsymmPart_left, stableForgottenBasis_repr_apply]

/-- **Stable dual Kostka expansion**: $s_\lambda = \sum_{\nu \vdash n} K_{\lambda',\nu} f_\nu$ in
$\Lambda_R^n$. -/
theorem stableSchur_eq_sum_kostkaNumber_smul_stableForgotten (lam : n.Partition) :
    stableSchur R lam =
      ∑ ν : n.Partition, (kostkaNumber lam.conjugate ν : R) • stableForgotten R ν := by
  have h := congrArg (stableOmega R n)
    (stableSchur_eq_sum_kostkaNumber_smul_stableMsymm (R := R) lam.conjugate)
  simpa only [stableOmega_stableSchur, _root_.Nat.Partition.conjugate_conjugate, map_sum, map_smul,
    stableOmega_stableMsymm] using h

/-- The forgotten-basis $\nu$-coordinate of $s_\lambda$ is the Kostka number $K_{\lambda',\nu}$. -/
@[simp, grind =] theorem stableForgottenBasis_repr_stableSchur (lam ν : n.Partition) :
    (stableForgottenBasis R n).repr (stableSchur R lam) ν = (kostkaNumber lam.conjugate ν : R) := by
  rw [stableForgottenBasis_repr_apply, stableOmega_stableSchur, stableMsymmBasis_repr_stableSchur]

/-- **Stable Hall adjointness of skewing (left)** when `inner ≤ outer`. -/
theorem stableHallInner_stableSkewSchur_left {inner outer : YoungDiagram} (h : inner ≤ outer)
    (f : stableSymmetricSubmodule R (outer.card - inner.card)) :
    stableHallInner R (outer.card - inner.card) (stableSkewSchur R inner outer) f =
      stableHallInner R outer.card (stableSchur R (shapePartition outer))
        (((DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) inner.card
              (stableSchur R (shapePartition inner)) *
            DirectSum.of (fun m ↦ stableSymmetricSubmodule R m)
              (outer.card - inner.card) f : SymmetricFunction R)) outer.card) := by
  let d := outer.card
  rw [← hallInner_stableSymmetricProj (Nat.sub_le outer.card inner.card),
    ← hallInner_stableSymmetricProj (le_rfl : d ≤ d)]
  have hskew : stableSymmetricProj R (outer.card - inner.card) d (stableSkewSchur R inner outer) =
      ⟨skewSchurPoly d R inner outer,
        skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableSkewSchur d inner outer)
  have houter : stableSymmetricProj R d d (stableSchur R (shapePartition outer)) =
      ⟨diagramSchurPoly d R outer, diagramSchurPoly_mem_symmetricHomogeneousSubmodule d R outer⟩ :=
    Subtype.ext ((coe_stableSymmetricProj_stableSchur d (shapePartition outer)).trans
      (schurPoly_fin_shapePartition d outer))
  have hmul : stableSymmetricProj R d d
        (((DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) inner.card
              (stableSchur R (shapePartition inner)) *
            DirectSum.of (fun m ↦ stableSymmetricSubmodule R m)
              (outer.card - inner.card) f : SymmetricFunction R)) d) =
      ⟨diagramSchurPoly d R inner *
          (stableSymmetricProj R (outer.card - inner.card) d f : MvPolynomial (Fin d) R),
        diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule h d _⟩ := by
    refine Subtype.ext ?_
    rw [← SymmetricFunction.homogeneousComponent_specialization, map_mul,
      SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
      homogeneousComponent_of_mem
        (mem_symmetricHomogeneousSubmodule.mp
          (diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule h d _)).2,
      ite_eq_left rfl]
  rw [hskew, houter, hmul]
  exact hallInner_skewSchurPoly_left h le_rfl _

/-- **Stable Hall adjointness of skewing (right)** when `inner ≤ outer`. -/
theorem stableHallInner_stableSkewSchur_right {inner outer : YoungDiagram} (h : inner ≤ outer)
    (f : stableSymmetricSubmodule R (outer.card - inner.card)) :
    stableHallInner R (outer.card - inner.card) f (stableSkewSchur R inner outer) =
      stableHallInner R outer.card
        (((DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) inner.card
              (stableSchur R (shapePartition inner)) *
            DirectSum.of (fun m ↦ stableSymmetricSubmodule R m)
              (outer.card - inner.card) f : SymmetricFunction R)) outer.card)
        (stableSchur R (shapePartition outer)) := by
  rw [stableHallInner_comm, stableHallInner_stableSkewSchur_left h f, stableHallInner_comm]

/-- **Graded Hall adjointness of skewing** on `SymmetricFunction R` when `inner ≤ outer`. -/
theorem SymmetricFunction.hallInner_of_stableSkewSchur_left {inner outer : YoungDiagram}
    (h : inner ≤ outer) (y : SymmetricFunction R) :
    SymmetricFunction.hallInner R
        (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) y =
      SymmetricFunction.hallInner R
        (DirectSum.of _ outer.card (stableSchur R (shapePartition outer)))
        ((DirectSum.of _ inner.card (stableSchur R (shapePartition inner)) :
          SymmetricFunction R) * y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of m g =>
    have hle : inner.card ≤ outer.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)
    obtain rfl | hne := eq_or_ne m (outer.card - inner.card)
    · rw [SymmetricFunction.hallInner_of_of, SymmetricFunction.hallInner_of_left,
        stableHallInner_stableSkewSchur_left h g]
    · have hne' : outer.card ≠ inner.card + m := by omega
      rw [SymmetricFunction.hallInner_of_of_of_ne (Ne.symm hne), DirectSum.of_mul_of,
        SymmetricFunction.hallInner_of_of_of_ne hne']
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, mul_add, map_add, hy₁, hy₂]

/-- **Skew Schur conjugation in $\Lambda_R$**: $\omega(s_{\mathrm{outer}/\mathrm{inner}}) =
s_{\mathrm{outer}'/\mathrm{inner}'}$ for all Young diagrams `inner` and `outer`. -/
@[simp, grind =] theorem SymmetricFunction.omega_of_stableSkewSchur (inner outer : YoungDiagram) :
    SymmetricFunction.omega R
        (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) =
      DirectSum.of _ (outer.transpose.card - inner.transpose.card)
        (stableSkewSchur R inner.transpose outer.transpose) := by
  by_cases h : inner ≤ outer
  · have ht : inner.transpose ≤ outer.transpose := YoungDiagram.transpose_mono h
    rw [← sub_eq_zero]
    refine (SymmetricFunction.nondegenerate_hallInner (R := R)).1 _ fun z ↦ ?_
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    conv_lhs => rw [← SymmetricFunction.omega_omega R z, SymmetricFunction.hallInner_omega_omega,
      SymmetricFunction.hallInner_of_stableSkewSchur_left h,
      ← SymmetricFunction.hallInner_omega_omega,
      SymmetricFunction.omega_of_stableSchur_shapePartition, map_mul,
      SymmetricFunction.omega_of_stableSchur_shapePartition, SymmetricFunction.omega_omega,
      ← SymmetricFunction.hallInner_of_stableSkewSchur_left ht]
  · have ht : ¬ inner.transpose ≤ outer.transpose := mt YoungDiagram.transpose_le_iff.mp h
    rw [SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le h,
      SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le ht, map_zero]

private theorem of_apply_eq_cast {k m : ℕ} (hkm : k = m) (g : stableSymmetricSubmodule R k) :
    (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) k g) m = hkm ▸ g := by
  subst hkm; exact DirectSum.of_eq_same _ _

/-- **Skew Schur conjugation in homogeneous degree** along $|\mathrm{outer}'| - |\mathrm{inner}'| =
|\mathrm{outer}| - |\mathrm{inner}|$. -/
theorem stableOmega_stableSkewSchur (inner outer : YoungDiagram) :
    stableOmega R (outer.card - inner.card) (stableSkewSchur R inner outer) =
      congrArg₂ (· - ·) outer.card_transpose inner.card_transpose ▸
        stableSkewSchur R inner.transpose outer.transpose := by
  have h := congrArg (fun x : SymmetricFunction R ↦ x (outer.card - inner.card))
    (SymmetricFunction.omega_of_stableSkewSchur (R := R) inner outer)
  rw [SymmetricFunction.omega_apply, DirectSum.of_eq_same] at h
  exact h.trans (of_apply_eq_cast
    (congrArg₂ (· - ·) outer.card_transpose inner.card_transpose) _)
end ForgottenDuality

/-! ### Bialgebra compatibility, graded sign automorphism, and the Hopf algebra antipode -/

namespace SymmetricFunction
section HopfAntipode
variable (R : Type*) [CommRing R]
private theorem map_omega_comp_comulAlgHom :
    (Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom).comp
        (Bialgebra.comulAlgHom R (SymmetricFunction R)) =
      (Bialgebra.comulAlgHom R (SymmetricFunction R)).comp (omega R).toAlgHom :=
  algHom_ext fun r ↦ by
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stableEsymm, map_sum,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
      comul_of_stableHsymm]

private theorem counitAlgHom_comp_omega :
    (Bialgebra.counitAlgHom R (SymmetricFunction R)).comp (omega R).toAlgHom =
      Bialgebra.counitAlgHom R (SymmetricFunction R) :=
  algHom_ext fun r ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
      Bialgebra.counitAlgHom_apply, counit_of_ne_zero R (Nat.succ_ne_zero r)]

variable {R} in
/-- **Comultiplication compatibility**: $(\omega \otimes \omega)(\Delta(x)) = \Delta(\omega(x))$. -/
theorem comul_omega (x : SymmetricFunction R) :
    Algebra.TensorProduct.map (omega R).toAlgHom (omega R).toAlgHom (Coalgebra.comul x) =
      Coalgebra.comul (omega R x) :=
  DFunLike.congr_fun (map_omega_comp_comulAlgHom R) x

variable {R} in
/-- **Counit compatibility of `omega`**: $\varepsilon(\omega(x)) = \varepsilon(x)$. -/
@[simp, grind =] theorem counit_omega (x : SymmetricFunction R) :
    Coalgebra.counit (R := R) (omega R x) = Coalgebra.counit x :=
  DFunLike.congr_fun (counitAlgHom_comp_omega R) x

/-- **The fundamental involution as an $R$-bialgebra equivalence** on $\Lambda_R$. -/
noncomputable def omegaBialgEquiv : SymmetricFunction R ≃ₐc[R] SymmetricFunction R :=
  BialgEquiv.ofAlgEquiv (omega R) (by exact counitAlgHom_comp_omega R)
    (by exact map_omega_comp_comulAlgHom R)

variable {R} in
/-- Evaluating `omegaBialgEquiv R` agrees with `omega R`. -/
@[simp, grind =] theorem omegaBialgEquiv_apply (x : SymmetricFunction R) :
    omegaBialgEquiv R x = omega R x := (rfl)

/-- The underlying algebra equivalence of `omegaBialgEquiv R` is `omega R`. -/
@[simp] theorem omegaBialgEquiv_toAlgEquiv : (omegaBialgEquiv R).toAlgEquiv = omega R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The inverse of `omegaBialgEquiv R` is `omegaBialgEquiv R` itself. -/
@[simp, grind =] theorem omegaBialgEquiv_symm : (omegaBialgEquiv R).symm = omegaBialgEquiv R :=
  BialgEquiv.ext fun x ↦ by
    conv_lhs => rw [← omega_omega R x, ← omegaBialgEquiv_apply, BialgEquiv.symm_apply_apply]
    exact (omegaBialgEquiv_apply x).symm

private noncomputable def degreeSignComponent (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] SymmetricFunction R :=
  (-1 : R) ^ n • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n

private theorem degreeSignComponent_gOne :
    degreeSignComponent R 0
      (GradedMonoid.GOne.one (A := fun n ↦ stableSymmetricSubmodule R n)) = 1 := by
  change (-1 : R) ^ 0 • (DirectSum.of _ 0 (stableSymmetricOne R) : SymmetricFunction R) = 1
  rw [pow_zero, one_smul, of_stableSymmetricOne]

private theorem degreeSignComponent_gMul {i j : ℕ} (f : stableSymmetricSubmodule R i)
    (g : stableSymmetricSubmodule R j) :
    degreeSignComponent R (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) =
      degreeSignComponent R i f * degreeSignComponent R j g := by
  change (-1 : R) ^ (i + j) •
      (DirectSum.of _ (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) :
          SymmetricFunction R) =
    ((-1 : R) ^ i • (DirectSum.of _ i f : SymmetricFunction R)) *
      ((-1 : R) ^ j • (DirectSum.of _ j g : SymmetricFunction R))
  rw [pow_add, ← DirectSum.of_mul_of, smul_mul_smul_comm]

private noncomputable def degreeSignAlgHom : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  DirectSum.toAlgebra R _ (degreeSignComponent R) (degreeSignComponent_gOne R)
    fun {_ _} f g ↦ degreeSignComponent_gMul R f g

private theorem degreeSignAlgHom_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    degreeSignAlgHom R (DirectSum.of _ n f) =
      (-1 : R) ^ n • (DirectSum.of _ n f : SymmetricFunction R) := by
  rw [degreeSignAlgHom, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i ↦ (degreeSignComponent R i).toAddMonoidHom) _ _ n f

private theorem degreeSignAlgHom_comp_self :
    (degreeSignAlgHom R).comp (degreeSignAlgHom R) = AlgHom.id R (SymmetricFunction R) :=
  algHom_ext fun r ↦ by
    simp only [AlgHom.comp_apply, AlgHom.id_apply, degreeSignAlgHom_of, map_smul, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **The graded sign automorphism** $\sigma_{\pm}$ scaling degree $n$ by $(-1)^n$. -/
noncomputable def degreeSignAlgEquiv : SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (degreeSignAlgHom R) (degreeSignAlgHom R)
    (by exact degreeSignAlgHom_comp_self R) (by exact degreeSignAlgHom_comp_self R)
variable {R}
/-- On a degree-$n$ homogeneous element, `degreeSignAlgEquiv` multiplies by $(-1)^n$. -/
@[simp, grind =] theorem degreeSignAlgEquiv_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    degreeSignAlgEquiv R (DirectSum.of _ n f) =
      (-1 : R) ^ n • (DirectSum.of _ n f : SymmetricFunction R) :=
  degreeSignAlgHom_of R n f

/-- In homogeneous degree $n$, `degreeSignAlgEquiv` scales `x n` by $(-1)^n$. -/
@[simp, grind =] theorem degreeSignAlgEquiv_apply_degree (x : SymmetricFunction R) (n : ℕ) :
    degreeSignAlgEquiv R x n = (-1 : R) ^ n • x n := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [degreeSignAlgEquiv_of, DirectSum.smul_apply]
    obtain rfl | hmn := eq_or_ne m n
    · rfl
    · simp only [DirectSum.of_eq_of_ne _ _ _ hmn.symm, smul_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, smul_add, hx, hy]

/-- Uniqueness of `degreeSignAlgEquiv` as the $R$-algebra endomorphism scaling degree $n$ by
$(-1)^n$. -/
theorem algHom_eq_degreeSignAlgEquiv_iff {φ : SymmetricFunction R →ₐ[R] SymmetricFunction R} :
    φ = (degreeSignAlgEquiv R).toAlgHom ↔ ∀ (n : ℕ) (f : stableSymmetricSubmodule R n),
      φ (DirectSum.of _ n f) = (-1 : R) ^ n • (DirectSum.of _ n f : SymmetricFunction R) :=
  ⟨fun h n f ↦ by rw [h]; exact degreeSignAlgEquiv_of n f,
    fun h ↦ algHom_ext fun r ↦ (h (r + 1) _).trans (degreeSignAlgEquiv_of (r + 1) _).symm⟩

/-- `degreeSignAlgEquiv` is an involution: $\sigma_{\pm}(\sigma_{\pm}(x)) = x$. -/
@[simp, grind =] theorem degreeSignAlgEquiv_apply_degreeSignAlgEquiv (x : SymmetricFunction R) :
    degreeSignAlgEquiv R (degreeSignAlgEquiv R x) = x :=
  DFunLike.congr_fun (degreeSignAlgHom_comp_self R) x

/-- The inverse of `degreeSignAlgEquiv R` is `degreeSignAlgEquiv R` itself. -/
@[simp, grind =] theorem degreeSignAlgEquiv_symm :
    (degreeSignAlgEquiv R).symm = degreeSignAlgEquiv R := AlgEquiv.ext fun _ ↦ rfl

/-- `degreeSignAlgEquiv` commutes with `omega`. -/
theorem degreeSignAlgEquiv_omega (x : SymmetricFunction R) :
    degreeSignAlgEquiv R (omega R x) = omega R (degreeSignAlgEquiv R x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => rw [omega_of, degreeSignAlgEquiv_of, degreeSignAlgEquiv_of, map_smul, omega_of]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- On `SymmetricFunction R`, the Hopf antipode acts as $\sigma_{\pm} \circ \omega$. -/
theorem antipode_eq_degreeSignAlgEquiv_omega (x : SymmetricFunction R) :
    HopfAlgebra.antipode R x = degreeSignAlgEquiv R (omega R x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => rw [antipode_of, omega_of, degreeSignAlgEquiv_of]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable (R) in
/-- On `SymmetricFunction R`, the commutative Hopf antipode equivalence
`TauCeti.HopfAlgebra.antipodeAlgEquiv` factors as $\sigma_{\pm} \circ \omega$. -/
theorem antipodeAlgEquiv_eq_omega_trans_degreeSignAlgEquiv :
    TauCeti.HopfAlgebra.antipodeAlgEquiv (R := R) (A := SymmetricFunction R) =
      (omega R).trans (degreeSignAlgEquiv R) :=
  AlgEquiv.ext fun x ↦ by
    rw [TauCeti.HopfAlgebra.antipodeAlgEquiv_apply, AlgEquiv.trans_apply,
      antipode_eq_degreeSignAlgEquiv_omega]

@[simp, grind =] theorem antipode_apply_degree (x : SymmetricFunction R) (n : ℕ) :
    HopfAlgebra.antipode R x n = (-1 : R) ^ n • stableOmega R n (x n) := by
  rw [antipode_eq_degreeSignAlgEquiv_omega, degreeSignAlgEquiv_apply_degree, omega_apply]

@[simp, grind =] theorem antipode_of_stableEsymmPart {n : ℕ} (μ : n.Partition) :
    HopfAlgebra.antipode R (DirectSum.of _ n (stableEsymmPart R μ) : SymmetricFunction R) =
      (-1 : R) ^ n • (DirectSum.of _ n (stableHsymmPart R μ) : SymmetricFunction R) := by
  rw [antipode_of, omega_of_stableEsymmPart]

@[simp, grind =] theorem antipode_of_stableHsymmPart {n : ℕ} (μ : n.Partition) :
    HopfAlgebra.antipode R (DirectSum.of _ n (stableHsymmPart R μ) : SymmetricFunction R) =
      (-1 : R) ^ n • (DirectSum.of _ n (stableEsymmPart R μ) : SymmetricFunction R) := by
  rw [antipode_of, omega_of_stableHsymmPart]

/-- **Antipode on power-sum partition products**: $S(p_\mu) = (-1)^{\ell(\mu)} p_\mu$. -/
@[simp, grind =] theorem antipode_of_stablePsumPart {n : ℕ} (μ : n.Partition) :
    HopfAlgebra.antipode R (DirectSum.of _ n (stablePsumPart R μ) : SymmetricFunction R) =
      (-1 : R) ^ μ.parts.card •
        (DirectSum.of _ n (stablePsumPart R μ) : SymmetricFunction R) := by
  have hle : μ.parts.card ≤ n := μ.card_parts_le
  rw [antipode_of, omega_of, stableOmega_stablePsumPart, DirectSum.of_smul, smul_smul, ← pow_add,
    show n + (n - μ.parts.card) = μ.parts.card + 2 * (n - μ.parts.card) by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one]

/-- **Antipode on Schur functions**: $S(s_\lambda) = (-1)^n s_{\lambda'}$ for $\lambda \vdash n$. -/
@[simp, grind =] theorem antipode_of_stableSchur {n : ℕ} (lam : n.Partition) :
    HopfAlgebra.antipode R (DirectSum.of _ n (stableSchur R lam) : SymmetricFunction R) =
      (-1 : R) ^ n • (DirectSum.of _ n (stableSchur R lam.conjugate) : SymmetricFunction R) := by
  rw [antipode_of, omega_of_stableSchur]

/-- **Antipode on skew Schur functions**: $S(s_{\mathrm{outer}/\mathrm{inner}}) =
(-1)^{|\mathrm{outer}| - |\mathrm{inner}|} s_{\mathrm{outer}'/\mathrm{inner}'}$. -/
@[simp, grind =] theorem antipode_of_stableSkewSchur (inner outer : YoungDiagram) :
    HopfAlgebra.antipode R
        (DirectSum.of _ (outer.card - inner.card)
          (stableSkewSchur R inner outer) : SymmetricFunction R) =
      (-1 : R) ^ (outer.card - inner.card) •
        (DirectSum.of _ (outer.transpose.card - inner.transpose.card)
          (stableSkewSchur R inner.transpose outer.transpose) : SymmetricFunction R) := by
  rw [antipode_of, omega_of_stableSkewSchur]
end HopfAntipode
end SymmetricFunction

/-! ### Non-vacuity, fixed-point, and separation witnesses -/

section Witnesses
/-- The hook partition $(2, 1)$ is self-conjugate, so `stableOmega R 3` fixes $s_{(2, 1)}$. -/
theorem stableOmega_stableSchur_singletonSecondRow_one (R : Type*) [CommRing R] :
    stableOmega R 3 (stableSchur R (Nat.Partition.singletonSecondRow 1)) =
      stableSchur R (Nat.Partition.singletonSecondRow 1) := by
  rw [stableOmega_stableSchur]
  refine congrArg (stableSchur R) (YoungDiagram.ofPartition_injective
    (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)))
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofPartition, YoungDiagram.rowLen_ofPartition,
    Nat.Partition.sort_parts_singletonSecondRow, Nat.Partition.singletonSecondRow_parts]
  rcases i with _ | _ | i
  · decide
  · simp [List.getD]
  · simp [List.getD]

/-- Over every nontrivial commutative ring $R$, $\omega_2(s_{(2)}) = s_{(1, 1)} \ne s_{(2)}$. -/
theorem stableOmega_stableSchur_indiscrete_two_ne (R : Type*) [CommRing R] [Nontrivial R] :
    stableOmega R 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)) ≠
      stableSchur R (_root_.Nat.Partition.indiscrete 2) := by
  rw [stableOmega_stableSchur, Nat.Partition.conjugate_indiscrete,
    show stableSchur R (Nat.Partition.ones 2) = stableEsymm R 2 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
    show stableSchur R (_root_.Nat.Partition.indiscrete 2) = stableHsymm R 2 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)]
  exact stableEsymm_two_ne_stableHsymm_two R

private theorem univ_partition_two :
    (Finset.univ : Finset (2 : ℕ).Partition) =
      {_root_.Nat.Partition.indiscrete 2, Nat.Partition.ones 2} := by
  ext ν
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hs := Multiset.pairwise_sort ν.parts (· ≥ ·)
  have hp : ∀ x ∈ ν.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ ν.parts_pos (by simpa using hx)
  have hsum : (ν.parts.sort (· ≥ ·)).sum = 2 := ν.sum_sort_parts
  have hlist : ν.parts.sort (· ≥ ·) = [2] ∨ ν.parts.sort (· ≥ ·) = [1, 1] := by
    generalize ν.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  rcases hlist with h2 | h11
  · left; exact _root_.Nat.Partition.ext <| by
      rw [← Multiset.sort_eq ν.parts (· ≥ ·), h2,
        _root_.Nat.Partition.indiscrete_parts (by decide)]; rfl
  · right; exact _root_.Nat.Partition.ext <| by
      rw [← Multiset.sort_eq ν.parts (· ≥ ·), h11, Nat.Partition.ones_parts]; rfl

private theorem indiscrete_two_ne_ones_two :
    _root_.Nat.Partition.indiscrete 2 ≠ Nat.Partition.ones 2 := fun h ↦ by
  have hc := congrArg (fun μ : (2 : ℕ).Partition ↦ μ.parts.card) h
  rw [_root_.Nat.Partition.indiscrete_parts (by decide), Nat.Partition.ones_parts] at hc
  simp at hc

private theorem kostka_ones_two_indiscrete_two :
    kostkaNumber (Nat.Partition.ones 2) (_root_.Nat.Partition.indiscrete 2) = 0 :=
  kostkaNumber_eq_zero_of_not_dominates <| by
    rw [_root_.Nat.Partition.dominates_iff_forall_sum_map_min_le]; push Not
    refine ⟨1, ?_⟩
    rw [_root_.Nat.Partition.indiscrete_parts (by decide), Nat.Partition.ones_parts]; decide

private theorem stableForgotten_ones_two_eq (R : Type*) [CommRing R] :
    stableForgotten R (Nat.Partition.ones 2) = stableHsymm R 2 := by
  have hs := stableSchur_eq_sum_kostkaNumber_smul_stableForgotten (R := R)
    (_root_.Nat.Partition.indiscrete 2)
  rw [Nat.Partition.conjugate_indiscrete, univ_partition_two,
    Finset.sum_pair indiscrete_two_ne_ones_two,
    kostka_ones_two_indiscrete_two, kostkaNumber_self, Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul,
    show stableSchur R (_root_.Nat.Partition.indiscrete 2) = stableHsymm R 2 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)] at hs
  exact hs.symm

/-- Over every nontrivial commutative ring $R$, $f_{(1, 1)} \ne m_{(1, 1)}$. -/
theorem stableForgotten_ones_two_ne_stableMsymm (R : Type*) [CommRing R] [Nontrivial R] :
    stableForgotten R (Nat.Partition.ones 2) ≠ stableMsymm R (Nat.Partition.ones 2) := by
  have hm : stableMsymm R (Nat.Partition.ones 2) = stableEsymm R 2 := by
    rw [← stableOmega_stableForgotten, stableForgotten_ones_two_eq, stableOmega_stableHsymm]
  rw [stableForgotten_ones_two_eq, hm]
  exact (stableEsymm_two_ne_stableHsymm_two R).symm

/-- Over every commutative ring $R$, $f_{(2)} = -m_{(2)}$. -/
theorem stableForgotten_indiscrete_two (R : Type*) [CommRing R] :
    stableForgotten R (_root_.Nat.Partition.indiscrete 2) =
      -stableMsymm R (_root_.Nat.Partition.indiscrete 2) := by
  have hk1 : kostkaNumber (_root_.Nat.Partition.indiscrete 2) (Nat.Partition.ones 2) = 1 := by
    have heh1 : stableEsymm ℤ 1 = stableHsymm ℤ 1 :=
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [esymm_one, hsymm_one])
    have hprod : (DirectSum.of _ 2 (stableHsymmPart ℤ (Nat.Partition.ones 2)) :
        SymmetricFunction ℤ) =
        DirectSum.of _ 1 (stableHsymm ℤ 1) * DirectSum.of _ 1 (stableHsymm ℤ 1) := by
      rw [SymmetricFunction.of_stableHsymmPart, Nat.Partition.ones_parts]
      simp [Multiset.replicate_succ]
    have hc : (DirectSum.of _ 2 (stableEsymm ℤ 2) : SymmetricFunction ℤ) +
        -(DirectSum.of _ 2 (stableHsymmPart ℤ (Nat.Partition.ones 2))) +
        DirectSum.of _ 2 (stableHsymm ℤ 2) = 0 := by
      simpa [Finset.sum_range_succ, heh1, hprod] using
        SymmetricFunction.sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm ℤ 2
    have hc' : (DirectSum.of _ 2 (stableEsymm ℤ 2) : SymmetricFunction ℤ) +
        DirectSum.of _ 2 (stableHsymm ℤ 2) =
        DirectSum.of _ 2 (stableHsymmPart ℤ (Nat.Partition.ones 2)) := by
      refine add_right_cancel (b := -DirectSum.of _ 2 (stableHsymmPart ℤ (Nat.Partition.ones 2))) ?_
      rw [add_neg_cancel, ← hc]; abel
    have hdeg := congrArg (fun x : SymmetricFunction ℤ ↦
      (stableSchurBasis ℤ 2).repr (x 2) (_root_.Nat.Partition.indiscrete 2)) hc'
    rw [show stableEsymm ℤ 2 = stableSchur ℤ (Nat.Partition.ones 2) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      show stableHsymm ℤ 2 = stableSchur ℤ (_root_.Nat.Partition.indiscrete 2) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)] at hdeg
    simp only [DirectSum.add_apply, DirectSum.of_eq_same, map_add, _root_.add_apply,
      stableSchurBasis_repr_stableHsymmPart, ← stableSchurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_self, indiscrete_two_ne_ones_two, ↓reduceIte, zero_add] at hdeg
    exact Int.ofNat.inj hdeg.symm
  have hm11 : stableMsymm R (Nat.Partition.ones 2) = stableEsymm R 2 := by
    rw [← stableOmega_stableForgotten, stableForgotten_ones_two_eq, stableOmega_stableHsymm]
  have hs2 := stableSchur_eq_sum_kostkaNumber_smul_stableMsymm (R := R)
    (_root_.Nat.Partition.indiscrete 2)
  rw [show stableSchur R (_root_.Nat.Partition.indiscrete 2) = stableHsymm R 2 from
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
    univ_partition_two, Finset.sum_pair indiscrete_two_ne_ones_two, kostkaNumber_self, hk1,
    Nat.cast_one, one_smul, one_smul, hm11] at hs2
  have hω := congrArg (stableOmega R 2) hs2
  rw [map_add, stableOmega_stableHsymm, stableOmega_stableMsymm, stableOmega_stableEsymm] at hω
  refine add_right_cancel (b := stableHsymm R 2) ?_
  rw [← hω, hs2]; abel

/-- Over $\mathbb{Z}$, $S$ and $\omega$ disagree on self-conjugate $s_{(2, 1)}$. -/
theorem antipode_of_stableSchur_singletonSecondRow_one_ne_omega :
    HopfAlgebra.antipode ℤ
        (DirectSum.of _ 3
          (stableSchur ℤ (Nat.Partition.singletonSecondRow 1)) : SymmetricFunction ℤ) ≠
      SymmetricFunction.omega ℤ
        (DirectSum.of _ 3 (stableSchur ℤ (Nat.Partition.singletonSecondRow 1))) := by
  rw [SymmetricFunction.antipode_of_stableSchur, SymmetricFunction.omega_of_stableSchur]
  intro h
  have hdeg := congrArg (fun x : SymmetricFunction ℤ ↦
    (stableSchurBasis ℤ 3).repr (x 3) (Nat.Partition.singletonSecondRow 1).conjugate) h
  simp only [DirectSum.smul_apply, DirectSum.of_eq_same, map_smul,
    ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at hdeg
  norm_num at hdeg
end Witnesses
end TauCeti
