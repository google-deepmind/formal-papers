module

public import Mathlib.Algebra.Lie.Basis.Base
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.HarishChandra
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Lie.Basis.Borel
import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism
import TauCeti.Algebra.Lie.Presentation.Serre.Basis
import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
import TauCeti.Algebra.Lie.UniversalEnveloping.Triangular
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# Chevalley Involution and Shapovalov Contravariant Form

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over a field `K` of
characteristic zero, let `H` be a splitting Cartan subalgebra, and let `b : LieAlgebra.Basis ι H`
be a Chevalley--Serre basis of `L` with respect to `H` (with generators `b.h`, `b.e`, `b.f` and
Cartan matrix `b.A`). This module constructs:

1. **The Chevalley involution** `LieAlgebra.Basis.chevalleyInvolution b : L ≃ₗ⁅K⁆ L`, the unique
   Lie automorphism sending `b.e i ↦ -b.f i`, `b.f i ↦ -b.e i`, and `b.h i ↦ -b.h i`, acting as
   `-1` on `H` and exchanging the positive and negative nilradicals `n⁺` and `n⁻`.
2. **The Shapovalov anti-automorphism** `LieAlgebra.Basis.shapovalovAntiAut b : U(L) ≃ₐ[K] U(L)ᵐᵒᵖ`
   and its underlying linear involution `LieAlgebra.Basis.shapovalovRev b : U(L) →ₗ[K] U(L)`,
   sending `ι (b.e i) ↦ ι (b.f i)`, `ι (b.f i) ↦ ι (b.e i)`, and `ι (b.h i) ↦ ι (b.h i)`.
3. **The Shapovalov functional** `LieAlgebra.Basis.shapovalovFunctional b lam : U(L) →ₗ[K] K`,
   obtained by composing the Harish-Chandra Cartan projection `U(L) → U(H)` with evaluation at
   `lam : Module.Dual K H`, and proved invariant under `shapovalovRev`.
4. **The contravariant Shapovalov bilinear form on the Verma module**
   `LieAlgebra.Basis.vermaShapovalovForm b lam : LinearMap.BilinForm K (VermaModule b.base lam)`,
   characterized as symmetric, contravariant (`B ⁅x, u⁆ v = B u ⁅-ω x, v⁆`), normalized to `1`
   on `vermaGenerator b.base lam`, orthogonal on distinct weight spaces, and having radical equal
   to the unique maximal proper submodule `maximalSubmodule H (VermaModule b.base lam) lam`.
5. **The nondegenerate Shapovalov bilinear form on the irreducible quotient**
   `LieAlgebra.Basis.irreducibleShapovalovForm b lam`, obtained by descending `vermaShapovalovForm`
   through `irreducibleQuotientMk`, proved symmetric, contravariant, nondegenerate, orthogonal on
   distinct weight spaces, and unique among normalized contravariant bilinear forms.

## Main declarations

* `LieAlgebra.Basis.chevalleyInvolution`: involutive Lie automorphism exchanging `b.e` and `-b.f`.
* `LieAlgebra.Basis.shapovalovAntiAut`, `LieAlgebra.Basis.shapovalovRev`: contravariant
  anti-involution on `UniversalEnvelopingAlgebra K L`.
* `LieAlgebra.Basis.shapovalovFunctional`: evaluation of the Cartan projection at `lam`.
* `LieAlgebra.Basis.vermaShapovalovForm`: symmetric contravariant form on `VermaModule b.base lam`.
* `LieAlgebra.Basis.vermaShapovalovForm_eq_zero_iff_mem_maximalSubmodule`: the radical of
  `vermaShapovalovForm` equals `maximalSubmodule H (VermaModule b.base lam) lam`.
* `LieAlgebra.Basis.irreducibleShapovalovForm`: unique normalized contravariant bilinear form on
  `irreducibleQuotient b.base lam`, proved symmetric and nondegenerate.

## References

* N. N. Shapovalov, *On a bilinear form on the universal enveloping algebra of a complex semisimple
  Lie algebra*, Funct. Anal. Appl. 6 (1972), 307--312.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, AMS GSM
  94, §3.14.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, §9.4.
* Chuanzhong Li, Zhisheng Liu, Bao Shou, *Inner Product in Highest-Weight Representation*,
  arXiv:1803.02679 (2018) (source licensed under CC0 1.0).
-/

public section

open LieAlgebra LieModule Module TauCeti
open scoped Matrix TensorProduct

namespace LieAlgebra.Basis

universe u v w

local notation "U" => _root_.UniversalEnvelopingAlgebra

/-! ### 1. The Chevalley involution of a Lie algebra basis -/

section ChevalleyInvolution

variable {ι : Type w} [Finite ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}

private noncomputable def serreBasisEquiv (b : LieAlgebra.Basis ι H) :
    let _ := Classical.decEq ι
    Matrix.ToLieAlgebra K b.Aᵀ ≃ₗ⁅K⁆ L := by
  let _ := Classical.decEq ι
  exact LieEquiv.ofBijective (serreLift (isSerreSystem_lieBasis b))
    ⟨b.serreLift_injective, serreLift_lieBasis_surjective b⟩

private lemma serreBasisEquiv_serreH (b : LieAlgebra.Basis ι H) (i : ι) :
    let _ := Classical.decEq ι
    serreBasisEquiv b (serreH K b.Aᵀ i) = b.h i := by
  let _ := Classical.decEq ι
  exact serreLift_serreH (isSerreSystem_lieBasis b) i

private lemma serreBasisEquiv_serreE (b : LieAlgebra.Basis ι H) (i : ι) :
    let _ := Classical.decEq ι
    serreBasisEquiv b (serreE K b.Aᵀ i) = b.e i := by
  let _ := Classical.decEq ι
  exact serreLift_serreE (isSerreSystem_lieBasis b) i

private lemma serreBasisEquiv_serreF (b : LieAlgebra.Basis ι H) (i : ι) :
    let _ := Classical.decEq ι
    serreBasisEquiv b (serreF K b.Aᵀ i) = b.f i := by
  let _ := Classical.decEq ι
  exact serreLift_serreF (isSerreSystem_lieBasis b) i

/-- **The Chevalley involution** `ω : L ≃ₗ⁅K⁆ L` associated to a Chevalley--Serre basis
`b : LieAlgebra.Basis ι H`, sending `b.e i ↦ -b.f i`, `b.f i ↦ -b.e i`, and `b.h i ↦ -b.h i`. -/
noncomputable def chevalleyInvolution (b : LieAlgebra.Basis ι H) : L ≃ₗ⁅K⁆ L := by
  let _ := Classical.decEq ι
  exact ((serreBasisEquiv b).symm.trans
    (serreChevalleyInvolution K b.Aᵀ)).trans (serreBasisEquiv b)

/-- The Chevalley involution negates each Cartan generator `b.h i`. -/
@[simp]
theorem chevalleyInvolution_h (b : LieAlgebra.Basis ι H) (i : ι) :
    b.chevalleyInvolution (b.h i) = -b.h i := by
  let _ := Classical.decEq ι
  dsimp only [chevalleyInvolution]
  simp only [LieEquiv.trans_apply]
  rw [← serreBasisEquiv_serreH b i, LieEquiv.symm_apply_apply,
    serreChevalleyInvolution_serreH, map_neg]

/-- The Chevalley involution sends `b.e i` to `-b.f i`. -/
@[simp]
theorem chevalleyInvolution_e (b : LieAlgebra.Basis ι H) (i : ι) :
    b.chevalleyInvolution (b.e i) = -b.f i := by
  let _ := Classical.decEq ι
  dsimp only [chevalleyInvolution]
  simp only [LieEquiv.trans_apply]
  rw [← serreBasisEquiv_serreE b i, LieEquiv.symm_apply_apply,
    serreChevalleyInvolution_serreE, map_neg, serreBasisEquiv_serreF]

/-- The Chevalley involution sends `b.f i` to `-b.e i`. -/
@[simp]
theorem chevalleyInvolution_f (b : LieAlgebra.Basis ι H) (i : ι) :
    b.chevalleyInvolution (b.f i) = -b.e i := by
  let _ := Classical.decEq ι
  dsimp only [chevalleyInvolution]
  simp only [LieEquiv.trans_apply]
  rw [← serreBasisEquiv_serreF b i, LieEquiv.symm_apply_apply,
    serreChevalleyInvolution_serreF, map_neg, serreBasisEquiv_serreE]

/-- The Chevalley involution is an involution: `ω (ω x) = x`. -/
@[simp]
theorem chevalleyInvolution_chevalleyInvolution (b : LieAlgebra.Basis ι H) (x : L) :
    b.chevalleyInvolution (b.chevalleyInvolution x) = x := by
  let _ := Classical.decEq ι
  dsimp only [chevalleyInvolution]
  simp only [LieEquiv.trans_apply, LieEquiv.symm_apply_apply,
    serreChevalleyInvolution_serreChevalleyInvolution, LieEquiv.apply_symm_apply]

/-- The Chevalley involution is involutive. -/
theorem chevalleyInvolution_involutive (b : LieAlgebra.Basis ι H) :
    Function.Involutive b.chevalleyInvolution :=
  b.chevalleyInvolution_chevalleyInvolution

/-- The inverse of the Chevalley involution is itself. -/
@[simp]
theorem chevalleyInvolution_symm (b : LieAlgebra.Basis ι H) :
    b.chevalleyInvolution.symm = b.chevalleyInvolution := by
  ext x
  exact (LieEquiv.symm_apply_eq _).mpr (b.chevalleyInvolution_chevalleyInvolution x).symm

/-- The Chevalley involution acts as `-1` on the Cartan subalgebra `H`. -/
@[simp]
theorem chevalleyInvolution_cartan (b : LieAlgebra.Basis ι H) (x : H) :
    b.chevalleyInvolution (x : L) = -(x : L) := by
  have hx : ∀ y : L, y ∈ Submodule.span K (Set.range b.h) → b.chevalleyInvolution y = -y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact b.chevalleyInvolution_h i
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, hz, hw, neg_add]
    | smul c z _ hz => rw [map_smul, hz, smul_neg]
  exact hx (x : L) (by rw [← b.coe_cartan_eq_span]; exact x.property)

/-- The Chevalley involution maps each root space `L_χ` into `L_{-χ}`. -/
theorem chevalleyInvolution_mem_rootSpace [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : LieAlgebra.Basis ι H) {χ : H → K} {x : L}
    (hx : x ∈ rootSpace H χ) :
    b.chevalleyInvolution x ∈ rootSpace H (-χ) := by
  refine weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun h ↦ ?_)
  rw [LieSubalgebra.coe_bracket_of_module]
  have hact : ⁅(h : L), x⁆ = χ h • x := by
    simpa [LieSubalgebra.coe_bracket_of_module] using
      IsKilling.lie_eq_smul_of_mem_rootSpace (H := H) hx h
  calc ⁅(h : L), b.chevalleyInvolution x⁆
      = ⁅-(b.chevalleyInvolution (h : L)), b.chevalleyInvolution x⁆ := by
        rw [b.chevalleyInvolution_cartan, neg_neg]
    _ = -b.chevalleyInvolution ⁅(h : L), x⁆ := by rw [neg_lie, LieEquiv.map_lie]
    _ = (-χ) h • b.chevalleyInvolution x := by rw [hact, map_smul, Pi.neg_apply, neg_smul]

/-! ### 2. The Shapovalov anti-involution on `U(L)` -/

/-- **The Shapovalov anti-automorphism** `τ : U(L) ≃ₐ[K] U(L)ᵐᵒᵖ`, obtained by composing the
enveloping lift of `b.chevalleyInvolution` with `UniversalEnvelopingAlgebra.antipodeEquiv`.
It sends `ι x ↦ op (-ι (ω x))`, hence swaps `ι (b.e i)` with `ι (b.f i)` and fixes `ι (b.h i)`. -/
noncomputable def shapovalovAntiAut (b : LieAlgebra.Basis ι H) : U K L ≃ₐ[K] (U K L)ᵐᵒᵖ :=
  (TauCeti.UniversalEnvelopingAlgebra.mapEquiv K b.chevalleyInvolution).trans
    (_root_.UniversalEnvelopingAlgebra.antipodeEquiv K)

/-- The Shapovalov anti-automorphism evaluated on `ι x`. -/
theorem shapovalovAntiAut_ι (b : LieAlgebra.Basis ι H) (x : L) :
    b.shapovalovAntiAut (_root_.UniversalEnvelopingAlgebra.ι K x) =
      MulOpposite.op (-_root_.UniversalEnvelopingAlgebra.ι K (b.chevalleyInvolution x)) := by
  simp [shapovalovAntiAut]

/-- `simp`-normal form of `shapovalovAntiAut_ι`. -/
@[simp]
theorem shapovalovAntiAut_ι' (b : LieAlgebra.Basis ι H) (x : L) :
    b.shapovalovAntiAut (_root_.UniversalEnvelopingAlgebra.mkAlgHom K L (TensorAlgebra.ι K x)) =
      MulOpposite.op (-_root_.UniversalEnvelopingAlgebra.mkAlgHom K L
        (TensorAlgebra.ι K (b.chevalleyInvolution x))) :=
  b.shapovalovAntiAut_ι x

/-- **The Shapovalov linear anti-involution** `τ : U(L) →ₗ[K] U(L)` underlying
`b.shapovalovAntiAut`. -/
noncomputable def shapovalovRev (b : LieAlgebra.Basis ι H) : U K L →ₗ[K] U K L :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ b.shapovalovAntiAut.toLinearMap

theorem shapovalovRev_apply (b : LieAlgebra.Basis ι H) (u : U K L) :
    b.shapovalovRev u = (b.shapovalovAntiAut u).unop := by
  simp [shapovalovRev]

/-- `shapovalovRev` fixes `1`. -/
@[simp]
theorem shapovalovRev_one (b : LieAlgebra.Basis ι H) : b.shapovalovRev 1 = 1 := by
  simp [shapovalovRev_apply]

/-- `shapovalovRev` fixes scalars. -/
@[simp]
theorem shapovalovRev_algebraMap (b : LieAlgebra.Basis ι H) (r : K) :
    b.shapovalovRev (algebraMap K (U K L) r) = algebraMap K (U K L) r := by
  simp [shapovalovRev_apply]

/-- `shapovalovRev` reverses multiplication. -/
@[simp]
theorem shapovalovRev_mul (b : LieAlgebra.Basis ι H) (u v : U K L) :
    b.shapovalovRev (u * v) = b.shapovalovRev v * b.shapovalovRev u := by
  simp [shapovalovRev_apply]

/-- `shapovalovRev` sends `ι x` to `-ι (ω x)`. -/
theorem shapovalovRev_ι (b : LieAlgebra.Basis ι H) (x : L) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.ι K x) =
      -_root_.UniversalEnvelopingAlgebra.ι K (b.chevalleyInvolution x) := by
  simp [shapovalovRev_apply]

/-- `simp`-normal form of `shapovalovRev_ι`. -/
@[simp]
theorem shapovalovRev_ι' (b : LieAlgebra.Basis ι H) (x : L) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.mkAlgHom K L (TensorAlgebra.ι K x)) =
      -_root_.UniversalEnvelopingAlgebra.mkAlgHom K L
        (TensorAlgebra.ι K (b.chevalleyInvolution x)) :=
  b.shapovalovRev_ι x

/-- `shapovalovRev` fixes `ι (b.h i)`. -/
theorem shapovalovRev_ι_h (b : LieAlgebra.Basis ι H) (i : ι) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.ι K (b.h i)) =
      _root_.UniversalEnvelopingAlgebra.ι K (b.h i) := by
  rw [b.shapovalovRev_ι, b.chevalleyInvolution_h, map_neg, neg_neg]

/-- `shapovalovRev` sends `ι (b.e i)` to `ι (b.f i)`. -/
theorem shapovalovRev_ι_e (b : LieAlgebra.Basis ι H) (i : ι) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.ι K (b.e i)) =
      _root_.UniversalEnvelopingAlgebra.ι K (b.f i) := by
  rw [b.shapovalovRev_ι, b.chevalleyInvolution_e, map_neg, neg_neg]

/-- `shapovalovRev` sends `ι (b.f i)` to `ι (b.e i)`. -/
theorem shapovalovRev_ι_f (b : LieAlgebra.Basis ι H) (i : ι) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.ι K (b.f i)) =
      _root_.UniversalEnvelopingAlgebra.ι K (b.e i) := by
  rw [b.shapovalovRev_ι, b.chevalleyInvolution_f, map_neg, neg_neg]

/-- `shapovalovRev` fixes `ι (h : L)` for every Cartan element `h : H`. -/
theorem shapovalovRev_ι_cartan (b : LieAlgebra.Basis ι H) (h : H) :
    b.shapovalovRev (_root_.UniversalEnvelopingAlgebra.ι K (h : L)) =
      _root_.UniversalEnvelopingAlgebra.ι K (h : L) := by
  rw [b.shapovalovRev_ι, b.chevalleyInvolution_cartan, map_neg, neg_neg]

/-- `shapovalovRev` is an involution on `U(L)`. -/
@[simp]
theorem shapovalovRev_shapovalovRev (b : LieAlgebra.Basis ι H) (u : U K L) :
    b.shapovalovRev (b.shapovalovRev u) = u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [b.shapovalovRev_ι, map_neg, b.shapovalovRev_ι,
      b.chevalleyInvolution_chevalleyInvolution, neg_neg]
  | algebraMap r => simp
  | add u v hu hv => simp [hu, hv]
  | mul u v hu hv => simp [hu, hv]

/-- `shapovalovRev` fixes every element of the Cartan enveloping subalgebra `U(H)`. -/
theorem shapovalovRev_map_cartan (b : LieAlgebra.Basis ι H) (h : U K H) :
    b.shapovalovRev (TauCeti.UniversalEnvelopingAlgebra.map K H.incl h) =
      TauCeti.UniversalEnvelopingAlgebra.map K H.incl h := by
  have hAb : IsLieAbelian H := b.isLieAbelian_cartan
  have hcomm : ∀ x y : U K H, x * y = y * x :=
    (TauCeti.UniversalEnvelopingAlgebra.instCommRing K H).mul_comm
  induction h using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      b.shapovalovRev_ι_cartan]
  | algebraMap r => rw [AlgHom.commutes, b.shapovalovRev_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, b.shapovalovRev_mul, hx, hy, ← map_mul, hcomm y x, map_mul]

end ChevalleyInvolution

/-! ### 3. Nilradical exchange and the Shapovalov functional -/

section ShapovalovForm

variable {ι : Type w} [Fintype ι]
  {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The Chevalley involution maps the positive nilradical into the negative nilradical. -/
theorem chevalleyInvolution_mem_negativeNilradical (b : LieAlgebra.Basis ι H) {x : L}
    (hx : x ∈ positiveNilradical H b.base) :
    b.chevalleyInvolution x ∈ negativeNilradical H b.base := by
  rw [mem_positiveNilradical, rootSpaceSpan_eq_iSup] at hx
  refine LieSubmodule.iSup_induction
      (motive := fun y : L ↦ b.chevalleyInvolution y ∈ negativeNilradical H b.base) _ hx
    (fun α y hy ↦ ?_) (by simp) (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
  have hneg : -α.val ∈ negRoots (IsKilling.rootSystem H) b.base :=
    neg_mem_negRoots_of_mem_posRoots b.base α.property
  have hy' : b.chevalleyInvolution y ∈ rootSpace H ((-α.val : H.root) : H → K) := by
    have hcoe : (((-α.val : H.root) : H → K)) = -(α.val : H → K) := by
      ext h; simp [IsKilling.val_neg_root]
    rw [hcoe]
    exact b.chevalleyInvolution_mem_rootSpace hy
  exact mem_negativeNilradical_of_mem_rootSpace H b.base hneg hy'

/-- The Chevalley involution maps the negative nilradical into the positive nilradical. -/
theorem chevalleyInvolution_mem_positiveNilradical (b : LieAlgebra.Basis ι H) {x : L}
    (hx : x ∈ negativeNilradical H b.base) :
    b.chevalleyInvolution x ∈ positiveNilradical H b.base := by
  rw [mem_negativeNilradical, rootSpaceSpan_eq_iSup] at hx
  refine LieSubmodule.iSup_induction
      (motive := fun y : L ↦ b.chevalleyInvolution y ∈ positiveNilradical H b.base) _ hx
    (fun α y hy ↦ ?_) (by simp) (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
  have hpos : -α.val ∈ posRoots (IsKilling.rootSystem H) b.base :=
    neg_mem_posRoots_of_mem_negRoots b.base α.property
  have hy' : b.chevalleyInvolution y ∈ rootSpace H ((-α.val : H.root) : H → K) := by
    have hcoe : (((-α.val : H.root) : H → K)) = -(α.val : H → K) := by
      ext h; simp [IsKilling.val_neg_root]
    rw [hcoe]
    exact b.chevalleyInvolution_mem_rootSpace hy
  exact mem_positiveNilradical_of_mem_rootSpace H b.base hpos hy'

/-- The Chevalley involution exchanges the positive and negative nilradicals. -/
theorem chevalleyInvolution_mem_negativeNilradical_iff (b : LieAlgebra.Basis ι H) {x : L} :
    b.chevalleyInvolution x ∈ negativeNilradical H b.base ↔ x ∈ positiveNilradical H b.base :=
  ⟨fun h ↦ by simpa using b.chevalleyInvolution_mem_positiveNilradical h,
    b.chevalleyInvolution_mem_negativeNilradical⟩

/-- The Chevalley involution exchanges the negative and positive nilradicals. -/
theorem chevalleyInvolution_mem_positiveNilradical_iff (b : LieAlgebra.Basis ι H) {x : L} :
    b.chevalleyInvolution x ∈ positiveNilradical H b.base ↔ x ∈ negativeNilradical H b.base :=
  ⟨fun h ↦ by simpa using b.chevalleyInvolution_mem_negativeNilradical h,
    b.chevalleyInvolution_mem_positiveNilradical⟩

private noncomputable def chevalleyNegToPos (b : LieAlgebra.Basis ι H) :
    negativeNilradical H b.base →ₗ⁅K⁆ positiveNilradical H b.base where
  toFun x := ⟨b.chevalleyInvolution x.val, b.chevalleyInvolution_mem_positiveNilradical x.property⟩
  map_add' x y := Subtype.ext (map_add b.chevalleyInvolution x.val y.val)
  map_smul' c x := Subtype.ext (map_smul b.chevalleyInvolution c x.val)
  map_lie' {x y} := Subtype.ext (LieEquiv.map_lie b.chevalleyInvolution x.val y.val)

private noncomputable def chevalleyPosToNeg (b : LieAlgebra.Basis ι H) :
    positiveNilradical H b.base →ₗ⁅K⁆ negativeNilradical H b.base where
  toFun x := ⟨b.chevalleyInvolution x.val, b.chevalleyInvolution_mem_negativeNilradical x.property⟩
  map_add' x y := Subtype.ext (map_add b.chevalleyInvolution x.val y.val)
  map_smul' c x := Subtype.ext (map_smul b.chevalleyInvolution c x.val)
  map_lie' {x y} := Subtype.ext (LieEquiv.map_lie b.chevalleyInvolution x.val y.val)

private lemma shapovalovRev_map_negativeNilradical (b : LieAlgebra.Basis ι H)
    (f : U K (negativeNilradical H b.base)) :
    b.shapovalovRev (TauCeti.UniversalEnvelopingAlgebra.map K
      (negativeNilradical H b.base).incl f) =
      TauCeti.UniversalEnvelopingAlgebra.map K (positiveNilradical H b.base).incl
        (_root_.UniversalEnvelopingAlgebra.antipode K
          (TauCeti.UniversalEnvelopingAlgebra.map K (chevalleyNegToPos b) f)) := by
  induction f using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      _root_.UniversalEnvelopingAlgebra.antipode_ι, map_neg,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, b.shapovalovRev_ι]
    rfl
  | algebraMap r =>
    simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul, shapovalovRev_mul,
      _root_.UniversalEnvelopingAlgebra.antipode_mul_antidistrib, hx, hy]

private lemma shapovalovRev_map_positiveNilradical (b : LieAlgebra.Basis ι H)
    (e : U K (positiveNilradical H b.base)) :
    b.shapovalovRev (TauCeti.UniversalEnvelopingAlgebra.map K
      (positiveNilradical H b.base).incl e) =
      TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b.base).incl
        (_root_.UniversalEnvelopingAlgebra.antipode K
          (TauCeti.UniversalEnvelopingAlgebra.map K (chevalleyPosToNeg b) e)) := by
  induction e using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      _root_.UniversalEnvelopingAlgebra.antipode_ι, map_neg,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, b.shapovalovRev_ι]
    rfl
  | algebraMap r =>
    simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul, shapovalovRev_mul,
      _root_.UniversalEnvelopingAlgebra.antipode_mul_antidistrib, hx, hy]

omit [CharZero K] in
private lemma counit_antipode_map {A B : Type*} [LieRing A] [LieAlgebra K A]
    [LieRing B] [LieAlgebra K B] (φ : A →ₗ⁅K⁆ B) (u : U K A) :
    Coalgebra.counit (R := K)
      (_root_.UniversalEnvelopingAlgebra.antipode K
        (TauCeti.UniversalEnvelopingAlgebra.map K φ u)) =
      Coalgebra.counit (R := K) u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      _root_.UniversalEnvelopingAlgebra.antipode_ι, map_neg,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, neg_zero]
  | algebraMap r =>
    rw [AlgHom.commutes, _root_.UniversalEnvelopingAlgebra.antipode_algebraMap,
      ← Bialgebra.counitAlgHom_apply (R := K), ← Bialgebra.counitAlgHom_apply (R := K),
      AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, _root_.UniversalEnvelopingAlgebra.antipode_mul_antidistrib,
      ← Bialgebra.counitAlgHom_apply (R := K), ← Bialgebra.counitAlgHom_apply (R := K),
      map_mul, map_mul,
      Bialgebra.counitAlgHom_apply (R := K), Bialgebra.counitAlgHom_apply (R := K),
      Bialgebra.counitAlgHom_apply (R := K), Bialgebra.counitAlgHom_apply (R := K),
      hx, hy, mul_comm]

/-- **The Shapovalov functional** `φ_lam : U(L) →ₗ[K] K` of weight `lam : Module.Dual K H`,
defined by applying the Harish-Chandra Cartan projection `U(L) → U(H) ≃ S(H)` and evaluating at
`lam`. -/
noncomputable def shapovalovFunctional (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    U K L →ₗ[K] K :=
  (SymmetricAlgebra.lift lam).toLinearMap ∘ₗ
    (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H).symm.toLinearMap ∘ₗ
    cartanProjection b.base

theorem shapovalovFunctional_def (b : LieAlgebra.Basis ι H) (lam : Dual K H) (u : U K L) :
    b.shapovalovFunctional lam u =
      SymmetricAlgebra.lift lam
        ((TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv K H).symm
          (cartanProjection b.base u)) := by
  simp [shapovalovFunctional]

/-- `shapovalovFunctional` sends `1` to `1`. -/
@[simp]
theorem shapovalovFunctional_one (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    b.shapovalovFunctional lam 1 = 1 := by
  simp [shapovalovFunctional_def]

/-- `shapovalovFunctional` sends scalars to themselves. -/
@[simp]
theorem shapovalovFunctional_algebraMap (b : LieAlgebra.Basis ι H) (lam : Dual K H) (r : K) :
    b.shapovalovFunctional lam (algebraMap K (U K L) r) = r := by
  simp [shapovalovFunctional_def]

/-- `shapovalovFunctional` vanishes on `ι x * u` for `x ∈ n⁻`. -/
theorem shapovalovFunctional_ι_mul_of_mem_negativeNilradical (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {x : L} (hx : x ∈ negativeNilradical H b.base) (u : U K L) :
    b.shapovalovFunctional lam (_root_.UniversalEnvelopingAlgebra.ι K x * u) = 0 := by
  rw [shapovalovFunctional_def, cartanProjection_ι_mul_of_mem_negativeNilradical b.base hx u,
    map_zero, map_zero]

/-- `shapovalovFunctional` vanishes on `u * ι x` for `x ∈ n⁺`. -/
theorem shapovalovFunctional_mul_ι_of_mem_positiveNilradical (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {x : L} (hx : x ∈ positiveNilradical H b.base) (u : U K L) :
    b.shapovalovFunctional lam (u * _root_.UniversalEnvelopingAlgebra.ι K x) = 0 := by
  rw [shapovalovFunctional_def, cartanProjection_mul_ι_of_mem_positiveNilradical b.base hx u,
    map_zero, map_zero]

/-- Left multiplication by a Cartan element `h : H` scales `shapovalovFunctional` by `lam h`. -/
theorem shapovalovFunctional_ι_cartan_mul (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (h : H) (u : U K L) :
    b.shapovalovFunctional lam (_root_.UniversalEnvelopingAlgebra.ι K (h : L) * u) =
      lam h * b.shapovalovFunctional lam u := by
  rw [shapovalovFunctional_def, cartanProjection_ι_coe_mul, map_mul, map_mul,
    TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι, SymmetricAlgebra.lift_ι_apply,
    shapovalovFunctional_def]

/-- **Symmetry of the Shapovalov functional**: `φ_lam (τ u) = φ_lam u` for all `u : U(L)`. -/
@[simp]
theorem shapovalovFunctional_shapovalovRev (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u : U K L) :
    b.shapovalovFunctional lam (b.shapovalovRev u) = b.shapovalovFunctional lam u := by
  have heq : b.shapovalovFunctional lam ∘ₗ b.shapovalovRev = b.shapovalovFunctional lam := by
    refine TauCeti.UniversalEnvelopingAlgebra.linearMap_ext_triangular b.base fun f h e ↦ ?_
    simp only [LinearMap.comp_apply, shapovalovRev_mul, mul_assoc]
    rw [b.shapovalovRev_map_positiveNilradical, b.shapovalovRev_map_cartan,
      b.shapovalovRev_map_negativeNilradical, ← mul_assoc, ← mul_assoc]
    simp only [shapovalovFunctional_def, cartanProjection_mul_mul, map_smul, smul_eq_mul,
      counit_antipode_map, mul_comm (Coalgebra.counit (R := K) e)]
  exact LinearMap.congr_fun heq u

/-- Right multiplication by a Cartan element `h : H` scales `shapovalovFunctional` by `lam h`. -/
theorem shapovalovFunctional_mul_ι_cartan (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u : U K L) (h : H) :
    b.shapovalovFunctional lam (u * _root_.UniversalEnvelopingAlgebra.ι K (h : L)) =
      lam h * b.shapovalovFunctional lam u := by
  calc b.shapovalovFunctional lam (u * _root_.UniversalEnvelopingAlgebra.ι K (h : L))
      = b.shapovalovFunctional lam
          (b.shapovalovRev (u * _root_.UniversalEnvelopingAlgebra.ι K (h : L))) :=
        (b.shapovalovFunctional_shapovalovRev lam _).symm
    _ = b.shapovalovFunctional lam
          (_root_.UniversalEnvelopingAlgebra.ι K (h : L) * b.shapovalovRev u) := by
        rw [b.shapovalovRev_mul, b.shapovalovRev_ι_cartan]
    _ = lam h * b.shapovalovFunctional lam u := by
        rw [b.shapovalovFunctional_ι_cartan_mul, b.shapovalovFunctional_shapovalovRev]

/-- The Shapovalov functional vanishes on `u * w` whenever `w ∈ vermaIdeal b.base lam`. -/
theorem shapovalovFunctional_mul_eq_zero_of_mem_vermaIdeal (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {u w : U K L} (hw : w ∈ vermaIdeal b.base lam) :
    b.shapovalovFunctional lam (u * w) = 0 := by
  rw [vermaIdeal_eq_span_range_ι_sub_algebraMap] at hw
  have hforall : ∀ u' : U K L, b.shapovalovFunctional lam (u' * w) = 0 := by
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ u' : U K L, b.shapovalovFunctional lam (u' * w) = 0) ?_ ?_ ?_ ?_ hw
    · rintro y ⟨⟨x, hx⟩, rfl⟩ u'
      dsimp only
      have hx' := hx
      rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hx'
      obtain ⟨h, hh, n, hn, rfl⟩ := hx'
      have hsplit : (⟨h + n, hx⟩ : borelSubalgebra H b.base) =
          ⟨h, le_borelSubalgebra H b.base hh⟩ +
            ⟨n, positiveNilradical_le_borelSubalgebra H b.base hn⟩ :=
        Subtype.ext rfl
      have hχ : borelCharacter H b.base lam ⟨h + n, hx⟩ = lam ⟨h, hh⟩ := by
        rw [hsplit, map_add, borelCharacter_apply_of_mem_cartan H b.base lam hh,
          borelCharacter_apply_of_mem_positiveNilradical H b.base lam hn, add_zero]
      rw [hχ, map_add, mul_sub, mul_add, map_sub, map_add,
        b.shapovalovFunctional_mul_ι_cartan lam u' ⟨h, hh⟩,
        b.shapovalovFunctional_mul_ι_of_mem_positiveNilradical lam hn u',
        add_zero, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_self]
    · intro u'; simp
    · intro y z _ _ hy hz u'
      rw [mul_add, map_add, hy u', hz u', add_zero]
    · intro c y _ hy u'
      change b.shapovalovFunctional lam (u' * (c * y)) = 0
      rw [← mul_assoc]
      exact hy (u' * c)
  exact hforall u

/-! ### 4. The Shapovalov bilinear form on `VermaModule b.base lam` -/

/-- The unquotiented Shapovalov pairing `U(L) × U(L) → K`, `(u, v) ↦ φ_lam (τ u * v)`. -/
noncomputable def shapovalovPairing (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LinearMap.BilinForm K (U K L) :=
  LinearMap.mk₂ K (fun u v ↦ b.shapovalovFunctional lam (b.shapovalovRev u * v))
    (fun u₁ u₂ v ↦ by rw [map_add, add_mul, map_add])
    (fun c u v ↦ by rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [mul_add, map_add])
    (fun c u v ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

theorem shapovalovPairing_apply (b : LieAlgebra.Basis ι H) (lam : Dual K H) (u v : U K L) :
    b.shapovalovPairing lam u v = b.shapovalovFunctional lam (b.shapovalovRev u * v) := by
  simp [shapovalovPairing]

theorem shapovalovPairing_symm (b : LieAlgebra.Basis ι H) (lam : Dual K H) (u v : U K L) :
    b.shapovalovPairing lam u v = b.shapovalovPairing lam v u := by
  calc b.shapovalovPairing lam u v
      = b.shapovalovFunctional lam (b.shapovalovRev (b.shapovalovRev u * v)) :=
        (b.shapovalovFunctional_shapovalovRev lam _).symm
    _ = b.shapovalovPairing lam v u := by
        rw [b.shapovalovRev_mul, b.shapovalovRev_shapovalovRev]; rfl

theorem shapovalovPairing_eq_zero_right_of_mem_vermaIdeal (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {u v : U K L} (hv : v ∈ vermaIdeal b.base lam) :
    b.shapovalovPairing lam u v = 0 :=
  b.shapovalovFunctional_mul_eq_zero_of_mem_vermaIdeal lam hv

theorem shapovalovPairing_eq_zero_left_of_mem_vermaIdeal (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {u v : U K L} (hu : u ∈ vermaIdeal b.base lam) :
    b.shapovalovPairing lam u v = 0 := by
  rw [b.shapovalovPairing_symm]
  exact b.shapovalovPairing_eq_zero_right_of_mem_vermaIdeal lam hu

private noncomputable def vermaMkK (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    U K L →ₗ[K] VermaModule b.base lam :=
  (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam)).restrictScalars K

private lemma vermaMkK_surjective (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    Function.Surjective (vermaMkK b lam) := by
  have _ : H.IsCartanSubalgebra := inferInstance
  exact UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam)

private lemma ker_vermaMkK (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LinearMap.ker (vermaMkK b lam) = (vermaIdeal b.base lam).restrictScalars K := by
  have _ : H.IsCartanSubalgebra := inferInstance
  ext u
  exact UniversalEnvelopingAlgebra.cyclicMk_eq_zero_iff (vermaIdeal b.base lam)

private lemma ker_vermaMkK_le_ker_shapovalovPairing (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u : U K L) :
    LinearMap.ker (vermaMkK b lam) ≤ LinearMap.ker (b.shapovalovPairing lam u) := fun v hv ↦ by
  rw [ker_vermaMkK] at hv
  exact b.shapovalovPairing_eq_zero_right_of_mem_vermaIdeal lam hv

private noncomputable def vermaShapovalovRight (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u : U K L) : VermaModule b.base lam →ₗ[K] K :=
  (Submodule.liftQ (LinearMap.ker (vermaMkK b lam)) (b.shapovalovPairing lam u)
    (ker_vermaMkK_le_ker_shapovalovPairing b lam u)).comp
    ((LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).symm.toLinearMap)

private lemma vermaShapovalovRight_vermaMk (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u v : U K L) :
    vermaShapovalovRight b lam u (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) v) =
      b.shapovalovPairing lam u v := by
  have hq : (LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).symm
        (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) v) =
      Submodule.Quotient.mk v := by
    apply (LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [vermaShapovalovRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq,
    Submodule.liftQ_apply]

private noncomputable def vermaShapovalovLeftMap (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    U K L →ₗ[K] VermaModule b.base lam →ₗ[K] K where
  toFun := vermaShapovalovRight b lam
  map_add' u₁ u₂ := by
    ext x
    obtain ⟨v, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) x
    simp [vermaShapovalovRight_vermaMk]
  map_smul' c u := by
    ext x
    obtain ⟨v, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) x
    simp [vermaShapovalovRight_vermaMk]

private lemma ker_vermaMkK_le_ker_vermaShapovalovLeftMap (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) :
    LinearMap.ker (vermaMkK b lam) ≤ LinearMap.ker (vermaShapovalovLeftMap b lam) := fun u hu ↦ by
  rw [ker_vermaMkK] at hu
  ext x
  obtain ⟨v, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) x
  simp only [vermaShapovalovLeftMap, LinearMap.coe_mk, AddHom.coe_mk,
    vermaShapovalovRight_vermaMk, LinearMap.zero_apply]
  exact b.shapovalovPairing_eq_zero_left_of_mem_vermaIdeal lam hu

/-- **The Shapovalov contravariant bilinear form on the Verma module `M(lam)`**, descending
`b.shapovalovPairing lam` through `UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam)`. -/
noncomputable def vermaShapovalovForm (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LinearMap.BilinForm K (VermaModule b.base lam) :=
  (Submodule.liftQ (LinearMap.ker (vermaMkK b lam)) (vermaShapovalovLeftMap b lam)
    (ker_vermaMkK_le_ker_vermaShapovalovLeftMap b lam)).comp
    ((LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).symm.toLinearMap)

/-- Evaluating `vermaShapovalovForm` on classes `cyclicMk u`, `cyclicMk v` recovers
`φ_lam (τ u * v)`. -/
@[simp]
theorem vermaShapovalovForm_vermaMk (b : LieAlgebra.Basis ι H) (lam : Dual K H) (u v : U K L) :
    b.vermaShapovalovForm lam (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) u)
        (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) v) =
      b.shapovalovFunctional lam (b.shapovalovRev u * v) := by
  have hq : (LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).symm
        (UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) u) =
      Submodule.Quotient.mk u := by
    apply (LinearMap.quotKerEquivOfSurjective (vermaMkK b lam)
      (vermaMkK_surjective b lam)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [vermaShapovalovForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq,
    Submodule.liftQ_apply]
  exact (vermaShapovalovRight_vermaMk b lam u v).trans (b.shapovalovPairing_apply lam u v)

/-- The Shapovalov form on `M(lam)` is normalized to `1` on the highest-weight generator. -/
@[simp]
theorem vermaShapovalovForm_generator_self (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    b.vermaShapovalovForm lam (vermaGenerator b.base lam) (vermaGenerator b.base lam) = 1 := by
  have hgen : vermaGenerator b.base lam =
      UniversalEnvelopingAlgebra.cyclicMk (vermaIdeal b.base lam) 1 :=
    (UniversalEnvelopingAlgebra.cyclicMk_one (vermaIdeal b.base lam)).symm
  rw [hgen, b.vermaShapovalovForm_vermaMk]
  simp

/-- Symmetry of the Shapovalov form on `M(lam)`. -/
theorem vermaShapovalovForm_comm (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (x y : VermaModule b.base lam) :
    b.vermaShapovalovForm lam x y = b.vermaShapovalovForm lam y x := by
  obtain ⟨u, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) x
  obtain ⟨v, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) y
  simp only [vermaShapovalovForm_vermaMk]
  exact b.shapovalovPairing_symm lam u v

/-- The Shapovalov form on `M(lam)` is symmetric (`LinearMap.BilinForm.IsSymm`). -/
theorem vermaShapovalovForm_isSymm (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    (b.vermaShapovalovForm lam).IsSymm :=
  ⟨b.vermaShapovalovForm_comm lam⟩

/-- Contravariance of `vermaShapovalovForm` under the `U(L)`-action:
`B (u • x) y = B x (τ u • y)`. -/
theorem vermaShapovalovForm_smul_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (u : U K L) (x y : VermaModule b.base lam) :
    b.vermaShapovalovForm lam (u • x) y = b.vermaShapovalovForm lam x (b.shapovalovRev u • y) := by
  obtain ⟨a, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) x
  obtain ⟨c, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) y
  simp only [UniversalEnvelopingAlgebra.smul_cyclicMk, vermaShapovalovForm_vermaMk,
    shapovalovRev_mul, mul_assoc]

/-- Contravariance of `vermaShapovalovForm` under the `L`-action:
`B ⁅x, m⁆ n = B m ⁅-ω x, n⁆`. -/
theorem vermaShapovalovForm_lie_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (x : L) (m n : VermaModule b.base lam) :
    b.vermaShapovalovForm lam ⁅x, m⁆ n =
      b.vermaShapovalovForm lam m ⁅-b.chevalleyInvolution x, n⁆ := by
  rw [← UniversalEnvelopingAlgebra.cyclicModule_ι_smul (vermaIdeal b.base lam) x m,
    b.vermaShapovalovForm_smul_left, b.shapovalovRev_ι, neg_smul,
    UniversalEnvelopingAlgebra.cyclicModule_ι_smul, neg_lie]

/-- Adjointness of `b.e i` and `b.f i` under `vermaShapovalovForm`. -/
@[simp]
theorem vermaShapovalovForm_lie_e_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (m n : VermaModule b.base lam) :
    b.vermaShapovalovForm lam ⁅b.e i, m⁆ n = b.vermaShapovalovForm lam m ⁅b.f i, n⁆ := by
  rw [b.vermaShapovalovForm_lie_left, b.chevalleyInvolution_e, neg_neg]

/-- Adjointness of `b.f i` and `b.e i` under `vermaShapovalovForm`. -/
@[simp]
theorem vermaShapovalovForm_lie_f_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (m n : VermaModule b.base lam) :
    b.vermaShapovalovForm lam ⁅b.f i, m⁆ n = b.vermaShapovalovForm lam m ⁅b.e i, n⁆ := by
  rw [b.vermaShapovalovForm_lie_left, b.chevalleyInvolution_f, neg_neg]

/-- Self-adjointness of Cartan elements `h : H` under `vermaShapovalovForm`. -/
@[simp]
theorem vermaShapovalovForm_lie_cartan_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (h : H) (m n : VermaModule b.base lam) :
    b.vermaShapovalovForm lam ⁅(h : L), m⁆ n = b.vermaShapovalovForm lam m ⁅(h : L), n⁆ := by
  rw [b.vermaShapovalovForm_lie_left, b.chevalleyInvolution_cartan, neg_neg]

omit [CharZero K] in
private lemma bilin_eq_zero_of_pow_sub_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M) (T : Module.End K M)
    (hT : ∀ x y : M, B (T x) y = B x (T y))
    {a c : K} (hac : a ≠ c) :
    ∀ s : ℕ, ∀ k l : ℕ, k + l = s → ∀ m n : M,
      ((T - a • 1) ^ k) m = 0 → ((T - c • 1) ^ l) n = 0 → B m n = 0 := by
  intro s
  induction s with
  | zero =>
    intro k l hkl m n hm _
    have hk : k = 0 := by omega
    subst hk
    simp only [pow_zero, one_apply_eq_self] at hm
    rw [hm, map_zero, LinearMap.zero_apply]
  | succ s ih =>
    intro k l hkl m n hm hn
    cases k with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hm
      rw [hm, map_zero, LinearMap.zero_apply]
    | succ k' =>
      cases l with
      | zero =>
        simp only [pow_zero, one_apply_eq_self] at hn
        rw [hn, map_zero]
      | succ l' =>
        have hm' : B ((T - a • 1) m) n = 0 :=
          ih k' (l' + 1) (by omega) ((T - a • 1) m) n
            (by rw [← mul_apply_eq_comp, ← pow_succ, hm]) hn
        have hn' : B m ((T - c • 1) n) = 0 :=
          ih (k' + 1) l' (by omega) m ((T - c • 1) n) hm
            (by rw [← mul_apply_eq_comp, ← pow_succ, hn])
        have hdiff : (c - a) * B m n = 0 := by
          have h1 : B ((T - a • 1) m) n - B m ((T - c • 1) n) = (c - a) * B m n := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              map_sub, map_smul, smul_eq_mul, hT m n]
            ring
          rw [← h1, hm', hn', sub_zero]
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hac.symm)

/-- Distinct generalized weight spaces of `M(lam)` are orthogonal under `vermaShapovalovForm`. -/
theorem vermaShapovalovForm_eq_zero_of_genWeightSpace_ne (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {χ₁ χ₂ : H → K} (hne : χ₁ ≠ χ₂) {m n : VermaModule b.base lam}
    (hm : m ∈ genWeightSpace (VermaModule b.base lam) χ₁)
    (hn : n ∈ genWeightSpace (VermaModule b.base lam) χ₂) :
    b.vermaShapovalovForm lam m n = 0 := by
  have hne' : ∃ h : H, χ₁ h ≠ χ₂ h := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨h, hh⟩ := hne'
  obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).mp hm h
  obtain ⟨l, hl⟩ := (mem_genWeightSpace _ _ _).mp hn h
  exact bilin_eq_zero_of_pow_sub_eq_zero (b.vermaShapovalovForm lam)
    (toEnd K H (VermaModule b.base lam) h)
    (fun x y ↦ b.vermaShapovalovForm_lie_cartan_left lam h x y)
    hh (k + l) k l rfl m n hk hl

/-- **The radical of `vermaShapovalovForm` coincides with the unique maximal proper submodule
`maximalSubmodule H (VermaModule b.base lam) lam`.** -/
theorem vermaShapovalovForm_eq_zero_iff_mem_maximalSubmodule (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {m : VermaModule b.base lam} :
    (∀ n : VermaModule b.base lam, b.vermaShapovalovForm lam m n = 0) ↔
      m ∈ maximalSubmodule H (VermaModule b.base lam) lam := by
  constructor
  · intro hm
    let rad : LieSubmodule K L (VermaModule b.base lam) :=
      { carrier := {x | ∀ y, b.vermaShapovalovForm lam x y = 0}
        add_mem' := fun {x y} hx hy z ↦ by
          simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hx hy ⊢
          rw [hx z, hy z, add_zero]
        zero_mem' := fun z ↦ by simp
        smul_mem' := fun c {x} hx z ↦ by
          simp only [Set.mem_ofPred_eq, map_smul, LinearMap.smul_apply] at hx ⊢
          rw [hx z, smul_zero]
        lie_mem := fun {x y} hy z ↦ by
          rw [b.vermaShapovalovForm_lie_left]
          exact hy _ }
    have hvnot : vermaGenerator b.base lam ∉ rad := fun hv ↦ by
      have h1 := hv (vermaGenerator b.base lam)
      rw [b.vermaShapovalovForm_generator_self] at h1
      exact one_ne_zero h1
    have hle : rad ≤ maximalSubmodule H (VermaModule b.base lam) lam :=
      (le_maximalSubmodule_iff_notMem_of_isHighestWeightVector_of_lieSpan_eq_top
        (isHighestWeightVector_vermaGenerator b.base lam)
        (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top
          (vermaIdeal b.base lam))).mpr hvnot
    exact hle hm
  · intro hm n
    obtain ⟨u, rfl⟩ := UniversalEnvelopingAlgebra.cyclicMk_surjective (vermaIdeal b.base lam) n
    rw [← UniversalEnvelopingAlgebra.smul_cyclicGenerator (vermaIdeal b.base lam) u,
      b.vermaShapovalovForm_comm, b.vermaShapovalovForm_smul_left, b.vermaShapovalovForm_comm]
    have hmem : b.shapovalovRev u • m ∈ maximalSubmodule H (VermaModule b.base lam) lam :=
      TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem
        (P := (maximalSubmodule H (VermaModule b.base lam) lam).toSubmodule)
        (fun x y hy ↦ by
          rw [UniversalEnvelopingAlgebra.cyclicModule_ι_smul]
          exact (maximalSubmodule H (VermaModule b.base lam) lam).lie_mem hy)
        (b.shapovalovRev u) m hm
    have hspan : b.shapovalovRev u • m ∈
        (genWeightSpaceSpan H (VermaModule b.base lam)
          {χ | χ ≠ ((lam : Dual K H) : H → K)} : Submodule K (VermaModule b.base lam)) :=
      le_genWeightSpaceSpan_ne_of_notMem_of_isHighestWeightVector_of_lieSpan_eq_top
        (isHighestWeightVector_vermaGenerator b.base lam)
        (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top (vermaIdeal b.base lam))
        (notMem_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top
          (isHighestWeightVector_vermaGenerator b.base lam)
          (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top (vermaIdeal b.base lam)))
        hmem
    have hvmem : vermaGenerator b.base lam ∈
        genWeightSpace (VermaModule b.base lam) ((lam : Dual K H) : H → K) :=
      (isHighestWeightVector_vermaGenerator b.base lam).mem_genWeightSpace
    rw [genWeightSpaceSpan_eq_iSup] at hspan
    exact LieSubmodule.iSup_induction
      (motive := fun x ↦ b.vermaShapovalovForm lam x (vermaGenerator b.base lam) = 0)
      _ hspan
      (fun χ x hx ↦
        b.vermaShapovalovForm_eq_zero_of_genWeightSpace_ne lam χ.property hx hvmem)
      (by simp)
      (fun x y hx hy ↦ by simp [hx, hy])

/-- A vector in `maximalSubmodule` pairs to zero on the left with every vector in `M(lam)`. -/
theorem vermaShapovalovForm_eq_zero_left_of_mem_maximalSubmodule (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {m : VermaModule b.base lam}
    (hm : m ∈ maximalSubmodule H (VermaModule b.base lam) lam) (n : VermaModule b.base lam) :
    b.vermaShapovalovForm lam m n = 0 :=
  (b.vermaShapovalovForm_eq_zero_iff_mem_maximalSubmodule lam).mpr hm n

/-- A vector in `maximalSubmodule` pairs to zero on the right with every vector in `M(lam)`. -/
theorem vermaShapovalovForm_eq_zero_right_of_mem_maximalSubmodule (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) (m : VermaModule b.base lam) {n : VermaModule b.base lam}
    (hn : n ∈ maximalSubmodule H (VermaModule b.base lam) lam) :
    b.vermaShapovalovForm lam m n = 0 := by
  rw [b.vermaShapovalovForm_comm]
  exact b.vermaShapovalovForm_eq_zero_left_of_mem_maximalSubmodule lam hn m

/-! ### 5. The nondegenerate Shapovalov form on `irreducibleQuotient b.base lam` -/

private noncomputable def irrMkLinear (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    VermaModule b.base lam →ₗ[K] irreducibleQuotient b.base lam :=
  (irreducibleQuotientMk b.base lam).toLinearMap

private lemma irrMkLinear_surjective (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    Function.Surjective (irrMkLinear b lam) := by
  have _ : H.IsCartanSubalgebra := inferInstance
  exact irreducibleQuotientMk_surjective b.base lam

private lemma ker_irrMkLinear (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LinearMap.ker (irrMkLinear b lam) =
      (maximalSubmodule H (VermaModule b.base lam) lam).toSubmodule := by
  have hker := ker_eq_maximalSubmodule_of_surjective_of_isIrreducible
    (isHighestWeightVector_vermaGenerator b.base lam)
    (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top (vermaIdeal b.base lam))
    (irreducibleQuotientMk b.base lam)
    (irreducibleQuotientMk_surjective b.base lam)
  ext x
  change x ∈ (irreducibleQuotientMk b.base lam).ker ↔
    x ∈ maximalSubmodule H (VermaModule b.base lam) lam
  rw [hker]

private lemma ker_irrMkLinear_le_ker_vermaShapovalovForm (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (m : VermaModule b.base lam) :
    LinearMap.ker (irrMkLinear b lam) ≤ LinearMap.ker (b.vermaShapovalovForm lam m) := fun n hn ↦ by
  rw [ker_irrMkLinear] at hn
  exact b.vermaShapovalovForm_eq_zero_right_of_mem_maximalSubmodule lam m hn

private noncomputable def irrShapovalovRight (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (m : VermaModule b.base lam) : irreducibleQuotient b.base lam →ₗ[K] K :=
  (Submodule.liftQ (LinearMap.ker (irrMkLinear b lam)) (b.vermaShapovalovForm lam m)
    (ker_irrMkLinear_le_ker_vermaShapovalovForm b lam m)).comp
    ((LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).symm.toLinearMap)

private lemma irrShapovalovRight_mk (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (m n : VermaModule b.base lam) :
    irrShapovalovRight b lam m (irreducibleQuotientMk b.base lam n) =
      b.vermaShapovalovForm lam m n := by
  have hq : (LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).symm
      (irreducibleQuotientMk b.base lam n) = Submodule.Quotient.mk n := by
    apply (LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [irrShapovalovRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq,
    Submodule.liftQ_apply]

private noncomputable def irrShapovalovLeftMap (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    VermaModule b.base lam →ₗ[K] irreducibleQuotient b.base lam →ₗ[K] K where
  toFun := irrShapovalovRight b lam
  map_add' m₁ m₂ := by
    ext q
    obtain ⟨n, rfl⟩ := irreducibleQuotientMk_surjective b.base lam q
    simp [irrShapovalovRight_mk]
  map_smul' c m := by
    ext q
    obtain ⟨n, rfl⟩ := irreducibleQuotientMk_surjective b.base lam q
    simp [irrShapovalovRight_mk]

private lemma ker_irrMkLinear_le_ker_irrShapovalovLeftMap (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) :
    LinearMap.ker (irrMkLinear b lam) ≤ LinearMap.ker (irrShapovalovLeftMap b lam) := fun m hm ↦ by
  rw [ker_irrMkLinear] at hm
  ext q
  obtain ⟨n, rfl⟩ := irreducibleQuotientMk_surjective b.base lam q
  simp only [irrShapovalovLeftMap, LinearMap.coe_mk, AddHom.coe_mk, irrShapovalovRight_mk,
    LinearMap.zero_apply]
  exact b.vermaShapovalovForm_eq_zero_left_of_mem_maximalSubmodule lam hm n

/-- **The Shapovalov contravariant bilinear form on the irreducible highest-weight module
`L(lam) = irreducibleQuotient b.base lam`**, descending `b.vermaShapovalovForm lam` through
`irreducibleQuotientMk b.base lam`. -/
noncomputable def irreducibleShapovalovForm (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    LinearMap.BilinForm K (irreducibleQuotient b.base lam) :=
  (Submodule.liftQ (LinearMap.ker (irrMkLinear b lam)) (irrShapovalovLeftMap b lam)
    (ker_irrMkLinear_le_ker_irrShapovalovLeftMap b lam)).comp
    ((LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).symm.toLinearMap)

/-- Evaluating `irreducibleShapovalovForm` on projections from `M(lam)` recovers
`vermaShapovalovForm`. -/
@[simp]
theorem irreducibleShapovalovForm_mk (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (m n : VermaModule b.base lam) :
    b.irreducibleShapovalovForm lam (irreducibleQuotientMk b.base lam m)
      (irreducibleQuotientMk b.base lam n) = b.vermaShapovalovForm lam m n := by
  have hq : (LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).symm
      (irreducibleQuotientMk b.base lam m) = Submodule.Quotient.mk m := by
    apply (LinearMap.quotKerEquivOfSurjective (irrMkLinear b lam)
      (irrMkLinear_surjective b lam)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [irreducibleShapovalovForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq,
    Submodule.liftQ_apply]
  exact irrShapovalovRight_mk b lam m n

/-- The Shapovalov form on `L(lam)` is normalized to `1` on `irreducibleQuotientGenerator`. -/
@[simp]
theorem irreducibleShapovalovForm_generator_self (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    b.irreducibleShapovalovForm lam (irreducibleQuotientGenerator b.base lam)
      (irreducibleQuotientGenerator b.base lam) = 1 := by
  rw [← irreducibleQuotientMk_vermaGenerator, b.irreducibleShapovalovForm_mk,
    b.vermaShapovalovForm_generator_self]

/-- Symmetry of the Shapovalov form on `L(lam)`. -/
theorem irreducibleShapovalovForm_comm (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (x y : irreducibleQuotient b.base lam) :
    b.irreducibleShapovalovForm lam x y = b.irreducibleShapovalovForm lam y x := by
  obtain ⟨m, rfl⟩ := irreducibleQuotientMk_surjective b.base lam x
  obtain ⟨n, rfl⟩ := irreducibleQuotientMk_surjective b.base lam y
  simp only [b.irreducibleShapovalovForm_mk]
  exact b.vermaShapovalovForm_comm lam m n

/-- The Shapovalov form on `L(lam)` is symmetric (`LinearMap.BilinForm.IsSymm`). -/
theorem irreducibleShapovalovForm_isSymm (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    (b.irreducibleShapovalovForm lam).IsSymm :=
  ⟨b.irreducibleShapovalovForm_comm lam⟩

/-- Contravariance of `irreducibleShapovalovForm` under `L`:
`B ⁅x, u⁆ v = B u ⁅-ω x, v⁆`. -/
theorem irreducibleShapovalovForm_lie_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (x : L) (u v : irreducibleQuotient b.base lam) :
    b.irreducibleShapovalovForm lam ⁅x, u⁆ v =
      b.irreducibleShapovalovForm lam u ⁅-b.chevalleyInvolution x, v⁆ := by
  obtain ⟨m, rfl⟩ := irreducibleQuotientMk_surjective b.base lam u
  obtain ⟨n, rfl⟩ := irreducibleQuotientMk_surjective b.base lam v
  rw [← (irreducibleQuotientMk b.base lam).map_lie, ← (irreducibleQuotientMk b.base lam).map_lie,
    b.irreducibleShapovalovForm_mk, b.irreducibleShapovalovForm_mk]
  exact b.vermaShapovalovForm_lie_left lam x m n

/-- Adjointness of `b.e i` and `b.f i` under `irreducibleShapovalovForm`. -/
@[simp]
theorem irreducibleShapovalovForm_lie_e_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (u v : irreducibleQuotient b.base lam) :
    b.irreducibleShapovalovForm lam ⁅b.e i, u⁆ v =
      b.irreducibleShapovalovForm lam u ⁅b.f i, v⁆ := by
  rw [b.irreducibleShapovalovForm_lie_left, b.chevalleyInvolution_e, neg_neg]

/-- Adjointness of `b.f i` and `b.e i` under `irreducibleShapovalovForm`. -/
@[simp]
theorem irreducibleShapovalovForm_lie_f_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (i : ι) (u v : irreducibleQuotient b.base lam) :
    b.irreducibleShapovalovForm lam ⁅b.f i, u⁆ v =
      b.irreducibleShapovalovForm lam u ⁅b.e i, v⁆ := by
  rw [b.irreducibleShapovalovForm_lie_left, b.chevalleyInvolution_f, neg_neg]

/-- Self-adjointness of Cartan elements `h : H` under `irreducibleShapovalovForm`. -/
@[simp]
theorem irreducibleShapovalovForm_lie_cartan_left (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (h : H) (u v : irreducibleQuotient b.base lam) :
    b.irreducibleShapovalovForm lam ⁅(h : L), u⁆ v =
      b.irreducibleShapovalovForm lam u ⁅(h : L), v⁆ := by
  rw [b.irreducibleShapovalovForm_lie_left, b.chevalleyInvolution_cartan, neg_neg]

/-- **Nondegeneracy of the Shapovalov form on `L(lam)`**: `B u v = 0` for all `v` implies `u = 0`.
-/
theorem irreducibleShapovalovForm_separatingLeft (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    (b.irreducibleShapovalovForm lam).SeparatingLeft := by
  intro u hu
  obtain ⟨m, rfl⟩ := irreducibleQuotientMk_surjective b.base lam u
  have hm : ∀ n : VermaModule b.base lam, b.vermaShapovalovForm lam m n = 0 := fun n ↦ by
    rw [← b.irreducibleShapovalovForm_mk]
    exact hu (irreducibleQuotientMk b.base lam n)
  have hmem : m ∈ maximalSubmodule H (VermaModule b.base lam) lam :=
    (b.vermaShapovalovForm_eq_zero_iff_mem_maximalSubmodule lam).mp hm
  have hker : m ∈ LinearMap.ker (irrMkLinear b lam) := by
    rw [ker_irrMkLinear]
    exact hmem
  exact hker

/-- **Nondegeneracy of `irreducibleShapovalovForm`**. -/
theorem irreducibleShapovalovForm_nondegenerate (b : LieAlgebra.Basis ι H) (lam : Dual K H) :
    (b.irreducibleShapovalovForm lam).Nondegenerate :=
  ⟨b.irreducibleShapovalovForm_separatingLeft lam, fun v hv ↦
    b.irreducibleShapovalovForm_separatingLeft lam v fun u ↦ by
      rw [b.irreducibleShapovalovForm_comm]; exact hv u⟩

/-- Distinct generalized weight spaces of `L(lam)` are orthogonal under
`irreducibleShapovalovForm`. -/
theorem irreducibleShapovalovForm_eq_zero_of_genWeightSpace_ne (b : LieAlgebra.Basis ι H)
    (lam : Dual K H) {χ₁ χ₂ : H → K} (hne : χ₁ ≠ χ₂) {u v : irreducibleQuotient b.base lam}
    (hu : u ∈ genWeightSpace (irreducibleQuotient b.base lam) χ₁)
    (hv : v ∈ genWeightSpace (irreducibleQuotient b.base lam) χ₂) :
    b.irreducibleShapovalovForm lam u v = 0 := by
  have hne' : ∃ h : H, χ₁ h ≠ χ₂ h := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨h, hh⟩ := hne'
  obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).mp hu h
  obtain ⟨l, hl⟩ := (mem_genWeightSpace _ _ _).mp hv h
  exact bilin_eq_zero_of_pow_sub_eq_zero (b.irreducibleShapovalovForm lam)
    (toEnd K H (irreducibleQuotient b.base lam) h)
    (fun x y ↦ b.irreducibleShapovalovForm_lie_cartan_left lam h x y)
    hh (k + l) k l rfl u v hk hl

/-- **Uniqueness of the normalized contravariant bilinear form on `L(lam)`**: any bilinear form
`B` on `L(lam)` normalized to `1` on the highest-weight generator and satisfying
`B ⁅b.e i, u⁆ v = B u ⁅b.f i, v⁆` and `B ⁅b.f i, u⁆ v = B u ⁅b.e i, v⁆` for all `i` coincides
with `b.irreducibleShapovalovForm lam`. -/
theorem eq_irreducibleShapovalovForm (b : LieAlgebra.Basis ι H) (lam : Dual K H)
    (B : LinearMap.BilinForm K (irreducibleQuotient b.base lam))
    (hgen : B (irreducibleQuotientGenerator b.base lam)
      (irreducibleQuotientGenerator b.base lam) = 1)
    (he : ∀ (i : ι) (u v : irreducibleQuotient b.base lam),
      B ⁅b.e i, u⁆ v = B u ⁅b.f i, v⁆)
    (hf : ∀ (i : ι) (u v : irreducibleQuotient b.base lam),
      B ⁅b.f i, u⁆ v = B u ⁅b.e i, v⁆) :
    B = b.irreducibleShapovalovForm lam := by
  have hlie : ∀ (x : L) (u v : irreducibleQuotient b.base lam),
      B ⁅x, u⁆ v = B u ⁅-b.chevalleyInvolution x, v⁆ := by
    let S : LieSubalgebra K L :=
      { carrier := {x | ∀ u v, B ⁅x, u⁆ v = B u ⁅-b.chevalleyInvolution x, v⁆}
        add_mem' := fun {x y} hx hy u v ↦ by
          change B ⁅x + y, u⁆ v = B u ⁅-b.chevalleyInvolution (x + y), v⁆
          rw [add_lie, map_add, LinearMap.add_apply, map_add, neg_add, add_lie, map_add,
            hx u v, hy u v]
        zero_mem' := fun u v ↦ by simp
        smul_mem' := fun c {x} hx u v ↦ by
          change B ⁅c • x, u⁆ v = B u ⁅-b.chevalleyInvolution (c • x), v⁆
          rw [smul_lie, map_smul, LinearMap.smul_apply, map_smul, ← smul_neg, smul_lie, map_smul,
            hx u v]
        lie_mem' := fun {x y} hx hy u v ↦ by
          rw [lie_lie, map_sub, LinearMap.sub_apply, hx, hy, hy, hx,
            LieEquiv.map_lie, neg_lie, ← lie_skew (b.chevalleyInvolution x), neg_neg,
            lie_lie, map_sub]
          simp only [neg_lie, lie_neg, neg_neg] }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← b.span_ef, LieSubalgebra.lieSpan_le]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) u v
      · rw [b.chevalleyInvolution_e, neg_neg, he]
      · rw [b.chevalleyInvolution_f, neg_neg, hf]
    intro x
    have hx : x ∈ S := htop ▸ trivial
    exact hx
  let D : LinearMap.BilinForm K (irreducibleQuotient b.base lam) :=
    B - b.irreducibleShapovalovForm lam
  have hDlie : ∀ (x : L) (u v : irreducibleQuotient b.base lam),
      D ⁅x, u⁆ v = D u ⁅-b.chevalleyInvolution x, v⁆ := fun x u v ↦ by
    simp only [D, LinearMap.sub_apply, hlie, b.irreducibleShapovalovForm_lie_left]
  have hDgen : D (irreducibleQuotientGenerator b.base lam)
      (irreducibleQuotientGenerator b.base lam) = 0 := by
    simp [D, hgen]
  have hDv : ∀ u : irreducibleQuotient b.base lam,
      D u (irreducibleQuotientGenerator b.base lam) = 0 := by
    have hsup :=
      genWeightSpace_sup_genWeightSpaceSpan_eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
        (isHighestWeightVector_irreducibleQuotientGenerator b.base lam)
        (lieSpan_irreducibleQuotientGenerator_eq_top b.base lam)
    have hmem : ∀ u, u ∈ (genWeightSpace (irreducibleQuotient b.base lam)
        ((lam : Dual K H) : H → K) ⊔
        genWeightSpaceSpan H (irreducibleQuotient b.base lam)
          {χ | χ ≠ ((lam : Dual K H) : H → K)} :
        LieSubmodule K H (irreducibleQuotient b.base lam)) := fun u ↦ hsup ▸ trivial
    intro u
    have hu := hmem u
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    rw [map_add, LinearMap.add_apply]
    have h1 : D u₁ (irreducibleQuotientGenerator b.base lam) = 0 := by
      have hspan :=
        genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
          (isHighestWeightVector_irreducibleQuotientGenerator b.base lam)
          (lieSpan_irreducibleQuotientGenerator_eq_top b.base lam)
      rw [hspan, Submodule.mem_span_singleton] at hu₁
      obtain ⟨c, rfl⟩ := hu₁
      rw [map_smul, LinearMap.smul_apply, hDgen, smul_zero]
    have h2 : D u₂ (irreducibleQuotientGenerator b.base lam) = 0 := by
      have hvmem :=
        (isHighestWeightVector_irreducibleQuotientGenerator b.base lam).mem_genWeightSpace
      rw [LieSubmodule.mem_toSubmodule, genWeightSpaceSpan_eq_iSup] at hu₂
      exact LieSubmodule.iSup_induction
        (motive := fun x ↦ D x (irreducibleQuotientGenerator b.base lam) = 0)
        _ hu₂
        (fun χ x hx ↦ by
          have hne' : ∃ h : H, χ.val h ≠ lam h := by
            by_contra hall
            push Not at hall
            exact χ.property (funext hall)
          obtain ⟨h, hh⟩ := hne'
          obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).mp hx h
          obtain ⟨l, hl⟩ := (mem_genWeightSpace _ _ _).mp hvmem h
          exact bilin_eq_zero_of_pow_sub_eq_zero D
            (toEnd K H (irreducibleQuotient b.base lam) h)
            (fun y z ↦ by
              simpa [LieSubalgebra.coe_bracket_of_module, b.chevalleyInvolution_cartan] using
                hDlie (h : L) y z)
            hh (k + l) k l rfl x (irreducibleQuotientGenerator b.base lam) hk hl)
        (by simp)
        (fun x y hx hy ↦ by simp [hx, hy])
    rw [h1, h2, add_zero]
  have hDzero : ∀ u v : irreducibleQuotient b.base lam, D u v = 0 := by
    let T : LieSubmodule K L (irreducibleQuotient b.base lam) :=
      { carrier := {v | ∀ u, D u v = 0}
        add_mem' := fun {v₁ v₂} h₁ h₂ u ↦ by simp [h₁ u, h₂ u]
        zero_mem' := fun u ↦ by simp
        smul_mem' := fun c {v} hv u ↦ by simp [hv u]
        lie_mem := fun {x v} hv u ↦ by
          have hrev : D ⁅-b.chevalleyInvolution x, u⁆ v = D u ⁅x, v⁆ := by
            rw [hDlie, map_neg, b.chevalleyInvolution_chevalleyInvolution, neg_neg]
          rw [← hrev]
          exact hv _ }
    have hT : T = ⊤ := by
      rw [eq_top_iff, ← lieSpan_irreducibleQuotientGenerator_eq_top b.base lam,
        LieSubmodule.lieSpan_le]
      rintro v rfl
      exact hDv
    intro u v
    exact (hT ▸ trivial : v ∈ T) u
  exact sub_eq_zero.mp (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hDzero u v)

end ShapovalovForm

end LieAlgebra.Basis
