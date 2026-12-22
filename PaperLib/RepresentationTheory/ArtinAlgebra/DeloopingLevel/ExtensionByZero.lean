module

public import PaperLib.RepresentationTheory.ArtinAlgebra.DeloopingLevel.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular

/-!
# Extension by Zero and Loop Commutation for Formal Triangular One-Point Extensions

Given a field `k`, a finite-dimensional `k`-algebra `A`, and a finitely generated right `A`-module
`M` (viewed as a `(k, A)`-bimodule via the central `k`-action), this module develops the `k`-algebra
structure on `FormalTriangular A B M` and the extension-by-zero functor on the one-point extension
$$B = T(k, A, M) = \begin{pmatrix} k & M \\ 0 & A \end{pmatrix}.$$

1. `FormalTriangular A B M` carries canonical `k`-module and `k`-algebra structures with
   `finrank k T(A, B, M) = finrank k A + finrank k M + finrank k B`, making the one-point extension
   `FormalTriangular k A M` finite-dimensional over `k` and hence two-sided Noetherian.
2. Restriction along `sndHom : B →+* A` defines the additive, full, faithful, exact,
   projective-preserving extension-by-zero functor
   `PaperLib.FormalTriangular.extByZero : FGModuleCat Aᵐᵒᵖ ⥤ FGModuleCat Bᵐᵒᵖ` via the Peirce
   decomposition `B_B ≅ RowOneMod k M × ExtByZero k M Aᵐᵒᵖ`.
3. Passing to projective stable module categories yields a **full and faithful** additive functor
   `PaperLib.FormalTriangular.stableExtByZero : stableModuleCategory A ⥤ stableModuleCategory B`
   commuting up to natural isomorphism with `stableModuleLoop` and its iterates.

## Main definitions

- `PaperLib.FormalTriangular.instModule`, `PaperLib.FormalTriangular.instAlgebra`,
  `PaperLib.FormalTriangular.linearEquivProd`: `k`-module and `k`-algebra structures on
  `FormalTriangular A B M` and the `k`-linear isomorphism
  `FormalTriangular A B M ≃ₗ[k] A × M × B`.
- `PaperLib.FormalTriangular.ExtByZero`, `PaperLib.FormalTriangular.inrOpAddHom`,
  `PaperLib.FormalTriangular.extByZero`, `PaperLib.FormalTriangular.RowOneMod`,
  `PaperLib.FormalTriangular.regularDecompLinearEquiv`: extension-by-zero and corner-projective
  carriers, the extension-by-zero functor, and the regular Peirce splitting.
- `PaperLib.FormalTriangular.stableExtByZero`,
  `PaperLib.FormalTriangular.stableExtByZeroLoopIso`,
  `PaperLib.FormalTriangular.iterateStableExtByZeroLoopIso`: stable extension-by-zero functor and
  commutation isomorphisms with `stableModuleLoop` and its iterates.

## Main results

- `PaperLib.FormalTriangular.instModuleFinite`, `PaperLib.FormalTriangular.finrank_eq`,
  `PaperLib.FormalTriangular.finiteDimensional_bimodule`,
  `PaperLib.FormalTriangular.instFiniteDimensionalOnePoint`,
  `PaperLib.FormalTriangular.instIsNoetherianRingOnePoint`,
  `PaperLib.FormalTriangular.instIsNoetherianRingOnePointOp`: finite-dimensionality, rank
  additivity `finrank k T(A, B, M) = finrank k A + finrank k M + finrank k B`, and two-sided
  Noetherianity of the one-point extension `FormalTriangular k A M`.
- `PaperLib.FormalTriangular.moduleFinite_rowOneMod`,
  `PaperLib.FormalTriangular.moduleProjective_rowOneMod`,
  `PaperLib.FormalTriangular.extByZero_projective`,
  `PaperLib.FormalTriangular.extByZero_shortExact`: finiteness and projectivity of the corner
  summand, projective preservation, and exactness of extension by zero.
- `PaperLib.FormalTriangular.instFullStableExtByZero`,
  `PaperLib.FormalTriangular.instFaithfulStableExtByZero`: full faithfulness of stable extension
  by zero.

## References

- I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, Cambridge University Press, 2006,
  ISBN:978-0-521-58423-4.
- M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press, 1995, doi:10.1017/cbo9780511623608.
- D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
- V. Gélinas, *The depth, the delooping level and the finitistic dimension*, Adv. Math. **394**
  (2022), 108052, doi:10.1016/j.aim.2021.108052.
* Luke Kershaw, Jeremy Rickard, *A finite dimensional algebra with infinite delooping level*,
  arXiv:2305.09109 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u u₁ u₂ u₃

namespace PaperLib

namespace FormalTriangular

open _root_.FormalTriangular _root_.CategoryTheory _root_.CategoryTheory.Limits MulOpposite
  TauCeti TauCeti.FGModuleCat

/-! ### 1. Module, algebra, and rank structure of `FormalTriangular A B M` -/

section AlgebraStructure

variable {k : Type w} {A : Type u₁} {B : Type u₂} {M : Type u₃}

/-- Componentwise `k`-module structure on `FormalTriangular A B M`. -/
instance instModule [Semiring k] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] [AddCommMonoid M] [Module k M] :
    Module k (FormalTriangular A B M) where
  smul c x := ⟨c • x.fst, c • x.offDiag, c • x.snd⟩
  one_smul x := by ext <;> exact one_smul k _
  mul_smul c₁ c₂ x := by ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c x y := by ext <;> exact smul_add c _ _
  add_smul c₁ c₂ x := by ext <;> exact add_smul c₁ c₂ _
  zero_smul x := by ext <;> exact zero_smul k _

@[simp, grind =]
theorem smul_fst [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid M] [Module k M] (c : k) (x : FormalTriangular A B M) :
    (c • x).fst = c • x.fst := rfl

@[simp, grind =]
theorem smul_offDiag [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid M] [Module k M] (c : k) (x : FormalTriangular A B M) :
    (c • x).offDiag = c • x.offDiag := rfl

@[simp, grind =]
theorem smul_snd [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid M] [Module k M] (c : k) (x : FormalTriangular A B M) :
    (c • x).snd = c • x.snd := rfl

variable (k A B M) in
/-- Canonical `k`-linear equivalence `FormalTriangular A B M ≃ₗ[k] A × M × B`. -/
@[expose] def linearEquivProd [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] [AddCommMonoid M] [Module k M] : FormalTriangular A B M ≃ₗ[k] A × M × B where
  toFun x := (x.fst, x.offDiag, x.snd)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.FormalTriangular.linearEquivProd`. -/
theorem linearEquivProd_def [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] [AddCommMonoid M] [Module k M] :
    linearEquivProd k A B M =
      { toFun := fun x ↦ (x.fst, x.offDiag, x.snd)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem linearEquivProd_apply [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] [AddCommMonoid M] [Module k M] (x : FormalTriangular A B M) :
    linearEquivProd k A B M x = (x.fst, x.offDiag, x.snd) := rfl

@[simp, grind =]
theorem linearEquivProd_symm_apply [Semiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] [AddCommMonoid M] [Module k M] (p : A × M × B) :
    (linearEquivProd k A B M).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- `FormalTriangular A B M` is finitely generated (hence finite-dimensional over a field) whenever
`A`, `B`, and `M` are finitely generated over `k`. -/
instance instModuleFinite [Semiring k] [AddCommMonoid A] [Module k A] [Module.Finite k A]
    [AddCommMonoid B] [Module k B] [Module.Finite k B] [AddCommMonoid M] [Module k M]
    [Module.Finite k M] : Module.Finite k (FormalTriangular A B M) :=
  Module.Finite.equiv (linearEquivProd k A B M).symm

/-- Additivity of `Module.finrank` on `FormalTriangular A B M`:
`finrank k T(A, B, M) = finrank k A + finrank k M + finrank k B`. -/
theorem finrank_eq (k : Type w) (A : Type u₁) (B : Type u₂) (M : Type u₃)
    [Ring k] [StrongRankCondition k]
    [AddCommGroup A] [Module k A] [Module.Free k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Free k B] [Module.Finite k B]
    [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M] :
    Module.finrank k (FormalTriangular A B M) =
      Module.finrank k A + Module.finrank k M + Module.finrank k B := by
  rw [(linearEquivProd k A B M).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Nat.add_assoc]

/-- `k`-algebra structure on `FormalTriangular A B M` via diagonal embedding
`c ↦ ⟨algebraMap k A c, 0, algebraMap k B c⟩`. -/
instance instAlgebra [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B]
    [Algebra k B] [AddCommMonoid M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] :
    Algebra k (FormalTriangular A B M) where
  algebraMap := (diagInl A B M).comp (RingHom.prod (algebraMap k A) (algebraMap k B))
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.fst
    · simp only [RingHom.comp_apply, RingHom.prod_apply, diagInl_fst, diagInl_offDiag,
        diagInl_snd, mul_offDiag, smul_zero, add_zero, zero_add]
      rw [algebraMap_smul A c x.offDiag]
      exact (algebraMap_smul Bᵐᵒᵖ c x.offDiag).symm
    · exact Algebra.commutes c x.snd
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.fst
    · simp [algebraMap_smul A c x.offDiag]
    · exact Algebra.smul_def c x.snd

@[simp, grind =]
theorem algebraMap_apply [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] (c : k) :
    algebraMap k (FormalTriangular A B M) c = ⟨algebraMap k A c, 0, algebraMap k B c⟩ := rfl

@[simp, grind =]
theorem algebraMap_fst [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] (c : k) :
    (algebraMap k (FormalTriangular A B M) c).fst = algebraMap k A c := rfl

@[simp, grind =]
theorem algebraMap_offDiag [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] (c : k) :
    (algebraMap k (FormalTriangular A B M) c).offDiag = 0 := rfl

@[simp, grind =]
theorem algebraMap_snd [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] (c : k) :
    (algebraMap k (FormalTriangular A B M) c).snd = algebraMap k B c := rfl

end AlgebraStructure

/-! ### 2. One-point extension `FormalTriangular k A M`: finiteness and Noetherianity -/

section OnePointNoetherian

/-- Any finitely generated right `A`-module over a finite-dimensional `k`-algebra `A` is
finite-dimensional over `k`. -/
theorem finiteDimensional_bimodule (k : Type w) [Field k] (A : Type u₁) [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M : Type u₂) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M] : FiniteDimensional k M := by
  have : Module.Finite k Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  exact Module.Finite.trans Aᵐᵒᵖ M

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]
  (M : Type u) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]

/-- The one-point extension `FormalTriangular k A M` is finite-dimensional over `k`. -/
instance instFiniteDimensionalOnePoint : FiniteDimensional k (FormalTriangular k A M) := by
  have : FiniteDimensional k M := finiteDimensional_bimodule k A M
  infer_instance

/-- The one-point extension `FormalTriangular k A M` is left Noetherian. -/
instance instIsNoetherianRingOnePoint : IsNoetherianRing (FormalTriangular k A M) :=
  FiniteDimensional.isNoetherianRing_left k (FormalTriangular k A M)

/-- The one-point extension `FormalTriangular k A M` is right Noetherian. -/
instance instIsNoetherianRingOnePointOp : IsNoetherianRing (FormalTriangular k A M)ᵐᵒᵖ :=
  FiniteDimensional.isNoetherianRing_op k (FormalTriangular k A M)

end OnePointNoetherian

/-! ### 3. Extension-by-zero functor and row-one projective summand -/

section ExtByZeroDefs

/-- Diamond-free wrapper equipping a right `A`-module `N` (`Module Aᵐᵒᵖ N`) with the
extended-by-zero right `FormalTriangular k A M`-module action `op ⟨c, m, a⟩ • ⟨n⟩ = ⟨op a • n⟩`. -/
@[ext]
structure ExtByZero (k M N : Type*) where
  /-- Wrap an element of `N` in `ExtByZero k M N`. -/
  ofExt ::
  /-- Underlying element of `N`. -/
  toExt : N

namespace ExtByZero

variable {k A M N N₁ N₂ : Type*}

@[simp]
theorem toExt_ofExt (n : N) : (ofExt n : ExtByZero k M N).toExt = n := rfl

@[simp]
theorem ofExt_toExt (v : ExtByZero k M N) : ofExt v.toExt = v := rfl

instance instZero [Zero N] : Zero (ExtByZero k M N) := ⟨⟨0⟩⟩

instance instInhabited [Zero N] : Inhabited (ExtByZero k M N) := ⟨0⟩

instance instAdd [Add N] : Add (ExtByZero k M N) := ⟨fun x y ↦ ⟨x.toExt + y.toExt⟩⟩

instance instNeg [Neg N] : Neg (ExtByZero k M N) := ⟨fun x ↦ ⟨-x.toExt⟩⟩

instance instSub [Sub N] : Sub (ExtByZero k M N) := ⟨fun x y ↦ ⟨x.toExt - y.toExt⟩⟩

@[simp, grind =]
theorem zero_toExt [Zero N] : (0 : ExtByZero k M N).toExt = 0 := rfl

@[simp, grind =]
theorem add_toExt [Add N] (x y : ExtByZero k M N) : (x + y).toExt = x.toExt + y.toExt := rfl

@[simp, grind =]
theorem neg_toExt [Neg N] (x : ExtByZero k M N) : (-x).toExt = -x.toExt := rfl

@[simp, grind =]
theorem sub_toExt [Sub N] (x y : ExtByZero k M N) : (x - y).toExt = x.toExt - y.toExt := rfl

instance instAddCommGroup [AddCommGroup N] : AddCommGroup (ExtByZero k M N) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toExt⟩
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ n _ := by ext; exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toExt⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n _ := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Right `FormalTriangular k A M`-module structure on `ExtByZero k M N` via `sndHom`. -/
instance instModule [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    Module (FormalTriangular k A M)ᵐᵒᵖ (ExtByZero k M N) where
  smul b v := ⟨op b.unop.snd • v.toExt⟩
  one_smul v := by ext; exact one_smul Aᵐᵒᵖ v.toExt
  mul_smul b₁ b₂ v := by
    ext
    change op (b₂.unop.snd * b₁.unop.snd) • v.toExt = op b₁.unop.snd • op b₂.unop.snd • v.toExt
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero b := by ext; exact smul_zero (op b.unop.snd)
  smul_add b x y := by ext; exact smul_add (op b.unop.snd) x.toExt y.toExt
  add_smul b₁ b₂ x := by
    ext
    change op (b₁.unop.snd + b₂.unop.snd) • x.toExt =
      op b₁.unop.snd • x.toExt + op b₂.unop.snd • x.toExt
    rw [MulOpposite.op_add, add_smul]
  zero_smul x := by ext; exact zero_smul Aᵐᵒᵖ x.toExt

@[simp, grind =]
theorem smul_toExt [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (b : (FormalTriangular k A M)ᵐᵒᵖ) (v : ExtByZero k M N) :
    (b • v).toExt = op b.unop.snd • v.toExt := rfl

/-- `ExtByZero k M N` is finitely generated over `(FormalTriangular k A M)ᵐᵒᵖ` whenever `N` is
finitely generated over `Aᵐᵒᵖ`. -/
instance instModuleFinite [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite (FormalTriangular k A M)ᵐᵒᵖ (ExtByZero k M N) := by
  obtain ⟨d, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ N
  let q : (Fin d → (FormalTriangular k A M)ᵐᵒᵖ) →ₗ[(FormalTriangular k A M)ᵐᵒᵖ]
      ExtByZero k M N :=
    { toFun := fun w ↦ ⟨p (fun i ↦ op (w i).unop.snd)⟩
      map_add' := fun w₁ w₂ ↦ ExtByZero.ext (by
        have hw : (fun i ↦ op ((w₁ + w₂) i).unop.snd) =
            (fun i ↦ op (w₁ i).unop.snd) + (fun i ↦ op (w₂ i).unop.snd) :=
          funext fun i ↦ MulOpposite.op_add _ _
        exact (congrArg p hw).trans (p.map_add _ _))
      map_smul' := fun b w ↦ ExtByZero.ext (by
        have hw : (fun i ↦ op ((b • w) i).unop.snd) =
            op b.unop.snd • (fun i ↦ op (w i).unop.snd) :=
          funext fun i ↦ MulOpposite.op_mul _ _
        exact (congrArg p hw).trans (p.map_smul _ _)) }
  refine Module.Finite.of_surjective q fun v ↦ ?_
  obtain ⟨u, hu⟩ := hp v.toExt
  exact ⟨fun i ↦ op ⟨0, 0, (u i).unop⟩, ExtByZero.ext hu⟩

/-- Lift an `Aᵐᵒᵖ`-linear map `N₁ →ₗ[Aᵐᵒᵖ] N₂` to a `(FormalTriangular k A M)ᵐᵒᵖ`-linear map on
`ExtByZero`. -/
@[expose] def mapLinear (k A M : Type*) [Ring k] [Ring A] [AddCommGroup M] [Module k M]
    [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup N₁] [Module Aᵐᵒᵖ N₁]
    [AddCommGroup N₂] [Module Aᵐᵒᵖ N₂] (f : N₁ →ₗ[Aᵐᵒᵖ] N₂) :
    ExtByZero k M N₁ →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] ExtByZero k M N₂ where
  toFun v := ⟨f v.toExt⟩
  map_add' _ _ := ExtByZero.ext (f.map_add _ _)
  map_smul' b v := ExtByZero.ext (f.map_smul (op b.unop.snd) v.toExt)

@[simp, grind =]
theorem mapLinear_apply [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] [AddCommGroup N₁] [Module Aᵐᵒᵖ N₁] [AddCommGroup N₂]
    [Module Aᵐᵒᵖ N₂] (f : N₁ →ₗ[Aᵐᵒᵖ] N₂) (v : ExtByZero k M N₁) :
    mapLinear k A M f v = ⟨f v.toExt⟩ := rfl

end ExtByZero

end ExtByZeroDefs

section FunctorExtByZero

variable (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [SMulCommClass k Aᵐᵒᵖ M]

/-- Canonical non-unital additive embedding `Aᵐᵒᵖ →+ (FormalTriangular k A M)ᵐᵒᵖ` sending `op a`
to `op ⟨0, 0, a⟩`. -/
@[expose] def inrOpAddHom : Aᵐᵒᵖ →+ (FormalTriangular k A M)ᵐᵒᵖ where
  toFun a := op ⟨0, 0, a.unop⟩
  map_zero' := rfl
  map_add' _ _ := by
    apply unop_injective
    ext <;> simp

@[simp, grind =]
theorem inrOpAddHom_apply (a : Aᵐᵒᵖ) : inrOpAddHom k A M a = op ⟨0, 0, a.unop⟩ := rfl

/-- The **extension-by-zero** functor `FGModuleCat Aᵐᵒᵖ ⥤ FGModuleCat (FormalTriangular k A M)ᵐᵒᵖ`
restricting a right `A`-module `N` to `(0, N)` along `FormalTriangular.sndHom k A M`. -/
@[expose] def extByZero : FGModuleCat.{u} Aᵐᵒᵖ ⥤ FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ where
  obj N := FGModuleCat.of (FormalTriangular k A M)ᵐᵒᵖ (ExtByZero k M N)
  map f := FGModuleCat.ofHom (ExtByZero.mapLinear k A M f.hom.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `extByZero k A M` is an additive functor. -/
instance instAdditiveExtByZero : (extByZero k A M).Additive where
  map_add := by intros; ext; rfl

/-- `extByZero k A M` is faithful. -/
instance instFaithfulExtByZero : (extByZero k A M).Faithful where
  map_injective {N₁ N₂} {f₁ f₂} h := by
    ext x
    exact congrArg ExtByZero.toExt
      (congrArg (fun φ : (extByZero k A M).obj N₁ ⟶ (extByZero k A M).obj N₂ ↦ φ.hom.hom ⟨x⟩) h)

/-- `extByZero k A M` is full because `FormalTriangular.sndHom k A M` is surjective. -/
instance instFullExtByZero : (extByZero k A M).Full where
  map_surjective {N₁ N₂} g := by
    let gLin : ExtByZero k M N₁ →ₗ[(FormalTriangular k A M)ᵐᵒᵖ] ExtByZero k M N₂ := g.hom.hom
    let fLin : N₁ →ₗ[Aᵐᵒᵖ] N₂ :=
      { toFun := fun x ↦ (gLin ⟨x⟩).toExt
        map_add' := fun x y ↦ congrArg ExtByZero.toExt (gLin.map_add ⟨x⟩ ⟨y⟩)
        map_smul' := fun a x ↦
          congrArg ExtByZero.toExt
            (gLin.map_smul (op (⟨0, 0, a.unop⟩ : FormalTriangular k A M)) ⟨x⟩) }
    refine ⟨FGModuleCat.ofHom fLin, ?_⟩
    ext v
    exact ExtByZero.ext rfl

end FunctorExtByZero

/-! ### 4. Corner projective decomposition, projective preservation, and stable descent -/

section RowOneProjective

/-- Carrier for the first-row corner projective right `B`-module `e₁ B ≅ k × M`. -/
@[ext]
structure RowOneMod (k M : Type*) where
  /-- Top-left scalar component in `k`. -/
  fst : k
  /-- Top-right off-diagonal component in `M`. -/
  offDiag : M

namespace RowOneMod

variable {k A M : Type*}

instance instZero [Zero k] [Zero M] : Zero (RowOneMod k M) := ⟨⟨0, 0⟩⟩

instance instInhabited [Zero k] [Zero M] : Inhabited (RowOneMod k M) := ⟨0⟩

instance instAdd [Add k] [Add M] : Add (RowOneMod k M) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.offDiag + y.offDiag⟩⟩

instance instNeg [Neg k] [Neg M] : Neg (RowOneMod k M) := ⟨fun x ↦ ⟨-x.fst, -x.offDiag⟩⟩

instance instSub [Sub k] [Sub M] : Sub (RowOneMod k M) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.offDiag - y.offDiag⟩⟩

@[simp] theorem zero_fst [Zero k] [Zero M] : (0 : RowOneMod k M).fst = 0 := rfl

@[simp] theorem zero_offDiag [Zero k] [Zero M] : (0 : RowOneMod k M).offDiag = 0 := rfl

@[simp] theorem add_fst [Add k] [Add M] (x y : RowOneMod k M) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_offDiag [Add k] [Add M] (x y : RowOneMod k M) :
    (x + y).offDiag = x.offDiag + y.offDiag := rfl

instance instAddCommGroup [AddCommGroup k] [AddCommGroup M] :
    AddCommGroup (RowOneMod k M) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := ⟨n • x.fst, n • x.offDiag⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.fst, n • x.offDiag⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Right `FormalTriangular k A M`-module structure on `RowOneMod k M` (`e₁ B`). -/
instance instModule [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] :
    Module (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) where
  smul b v :=
    ⟨v.fst * b.unop.fst, v.fst • b.unop.offDiag + op b.unop.snd • v.offDiag⟩
  one_smul v := by
    ext
    · exact mul_one v.fst
    · change v.fst • (0 : M) + op (1 : A) • v.offDiag = v.offDiag
      rw [smul_zero, zero_add, MulOpposite.op_one, one_smul]
  mul_smul b₁ b₂ v := by
    ext
    · exact (mul_assoc v.fst b₂.unop.fst b₁.unop.fst).symm
    · change v.fst • (b₂.unop.fst • b₁.unop.offDiag + op b₁.unop.snd • b₂.unop.offDiag) +
          op (b₂.unop.snd * b₁.unop.snd) • v.offDiag =
        (v.fst * b₂.unop.fst) • b₁.unop.offDiag +
          op b₁.unop.snd • (v.fst • b₂.unop.offDiag + op b₂.unop.snd • v.offDiag)
      rw [smul_add, mul_smul, smul_comm v.fst (op b₁.unop.snd) b₂.unop.offDiag,
        MulOpposite.op_mul, mul_smul, smul_add, add_assoc]
  smul_zero b := by
    ext
    · exact zero_mul b.unop.fst
    · change (0 : k) • b.unop.offDiag + op b.unop.snd • (0 : M) = 0
      rw [zero_smul, smul_zero, add_zero]
  smul_add b v₁ v₂ := by
    ext
    · exact add_mul v₁.fst v₂.fst b.unop.fst
    · change (v₁.fst + v₂.fst) • b.unop.offDiag + op b.unop.snd • (v₁.offDiag + v₂.offDiag) =
        (v₁.fst • b.unop.offDiag + op b.unop.snd • v₁.offDiag) +
          (v₂.fst • b.unop.offDiag + op b.unop.snd • v₂.offDiag)
      rw [add_smul, smul_add]
      abel
  add_smul b₁ b₂ v := by
    ext
    · exact mul_add v.fst b₁.unop.fst b₂.unop.fst
    · change v.fst • (b₁.unop.offDiag + b₂.unop.offDiag) +
          op (b₁.unop.snd + b₂.unop.snd) • v.offDiag =
        (v.fst • b₁.unop.offDiag + op b₁.unop.snd • v.offDiag) +
          (v.fst • b₂.unop.offDiag + op b₂.unop.snd • v.offDiag)
      rw [smul_add, MulOpposite.op_add, add_smul]
      abel
  zero_smul v := by
    ext
    · exact mul_zero v.fst
    · change v.fst • (0 : M) + op (0 : A) • v.offDiag = 0
      rw [smul_zero, MulOpposite.op_zero, zero_smul, add_zero]

@[simp]
theorem smul_fst [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] (b : (FormalTriangular k A M)ᵐᵒᵖ) (v : RowOneMod k M) :
    (b • v).fst = v.fst * b.unop.fst := rfl

@[simp]
theorem smul_offDiag [Ring k] [Ring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [SMulCommClass k Aᵐᵒᵖ M] (b : (FormalTriangular k A M)ᵐᵒᵖ) (v : RowOneMod k M) :
    (b • v).offDiag = v.fst • b.unop.offDiag + op b.unop.snd • v.offDiag := rfl

end RowOneMod

/-- Canonical Peirce splitting of the right regular `(FormalTriangular k A M)`-module into
`RowOneMod k M × ExtByZero k M Aᵐᵒᵖ`. -/
@[expose] def regularDecompLinearEquiv (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M]
    [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] :
    (FormalTriangular k A M)ᵐᵒᵖ ≃ₗ[(FormalTriangular k A M)ᵐᵒᵖ]
      RowOneMod k M × ExtByZero k M Aᵐᵒᵖ where
  toFun z := (⟨z.unop.fst, z.unop.offDiag⟩, ⟨op z.unop.snd⟩)
  invFun p := op ⟨p.1.fst, p.1.offDiag, p.2.toExt.unop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext (RowOneMod.ext rfl rfl) (ExtByZero.ext rfl)

@[simp, grind =]
theorem regularDecompLinearEquiv_symm_apply (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M]
    [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
    (p : RowOneMod k M × ExtByZero k M Aᵐᵒᵖ) :
    (regularDecompLinearEquiv k A M).symm p = op ⟨p.1.fst, p.1.offDiag, p.2.toExt.unop⟩ := rfl

/-- `RowOneMod k M` is finitely generated as a right `(FormalTriangular k A M)`-module. -/
theorem moduleFinite_rowOneMod (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M]
    [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] :
    Module.Finite (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) := by
  let B := FormalTriangular k A M
  have : Module.Finite Bᵐᵒᵖ Bᵐᵒᵖ := Module.Finite.self Bᵐᵒᵖ
  let p := (LinearMap.fst Bᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ)) ∘ₗ
    (regularDecompLinearEquiv k A M).toLinearMap
  exact Module.Finite.of_surjective p fun v ↦
    ⟨(regularDecompLinearEquiv k A M).symm (v, 0),
      congrArg Prod.fst ((regularDecompLinearEquiv k A M).apply_symm_apply (v, 0))⟩

/-- `RowOneMod k M` is projective as a right `(FormalTriangular k A M)`-module. -/
theorem moduleProjective_rowOneMod (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M]
    [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] :
    Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) := by
  let e := regularDecompLinearEquiv k A M
  let i := e.symm.toLinearMap ∘ₗ
    LinearMap.inl (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ)
  let s := LinearMap.fst (FormalTriangular k A M)ᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ) ∘ₗ
    e.toLinearMap
  refine Module.Projective.of_split i s ?_
  apply LinearMap.ext
  intro v
  exact congrArg Prod.fst (e.apply_symm_apply (v, 0))

/-- Finite products `Fin r → RowOneMod k M` are projective right `FormalTriangular k A M`-modules.
-/
theorem moduleProjective_pi_rowOneMod (k A M : Type u) [Ring k] [Ring A] [AddCommGroup M]
    [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (r : ℕ) :
    Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (Fin r → RowOneMod k M) := by
  let B := FormalTriangular k A M
  let e := regularDecompLinearEquiv k A M
  let i : (Fin r → RowOneMod k M) →ₗ[Bᵐᵒᵖ] (Fin r → Bᵐᵒᵖ) :=
    LinearMap.pi fun j ↦ e.symm.toLinearMap ∘ₗ
      LinearMap.inl Bᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ) ∘ₗ LinearMap.proj j
  let s : (Fin r → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin r → RowOneMod k M) :=
    LinearMap.pi fun j ↦ LinearMap.fst Bᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ) ∘ₗ
      e.toLinearMap ∘ₗ LinearMap.proj j
  refine Module.Projective.of_split i s ?_
  ext u j <;> rfl

/-- Finite products `Fin d → ExtByZero k M Aᵐᵒᵖ` are projective right
`FormalTriangular k A M`-modules. -/
theorem moduleProjective_pi_extByZero_self (k A M : Type u) [Ring k] [Ring A]
    [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (d : ℕ) :
    Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (Fin d → ExtByZero k M Aᵐᵒᵖ) := by
  let B := FormalTriangular k A M
  let e := regularDecompLinearEquiv k A M
  let i : (Fin d → ExtByZero k M Aᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin d → Bᵐᵒᵖ) :=
    LinearMap.pi fun j ↦ e.symm.toLinearMap ∘ₗ
      LinearMap.inr Bᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ) ∘ₗ LinearMap.proj j
  let s : (Fin d → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] (Fin d → ExtByZero k M Aᵐᵒᵖ) :=
    LinearMap.pi fun j ↦ LinearMap.snd Bᵐᵒᵖ (RowOneMod k M) (ExtByZero k M Aᵐᵒᵖ) ∘ₗ
      e.toLinearMap ∘ₗ LinearMap.proj j
  refine Module.Projective.of_split i s ?_
  ext u j
  rfl

/-- `extByZero k A M` sends every projective object of `FGModuleCat Aᵐᵒᵖ` to a projective object of
`FGModuleCat (FormalTriangular k A M)ᵐᵒᵖ`. -/
theorem extByZero_projective {k A M : Type u} [Ring k] [Ring A] [AddCommGroup M] [Module k M]
    [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (P : FGModuleCat.{u} Aᵐᵒᵖ) [Projective P] :
    Projective ((extByZero k A M).obj P) := by
  obtain ⟨d, pLin, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ P
  let F : FGModuleCat.{u} Aᵐᵒᵖ := FGModuleCat.of Aᵐᵒᵖ (Fin d → Aᵐᵒᵖ)
  let p : F ⟶ P := FGModuleCat.ofHom pLin
  have : Epi p := ConcreteCategory.epi_of_surjective p hp
  let sec : P ⟶ F := Projective.factorThru (𝟙 P) p
  let ret : Retract P F := ⟨sec, p, Projective.factorThru_comp (𝟙 P) p⟩
  let ePi : ExtByZero k M (Fin d → Aᵐᵒᵖ) ≃ₗ[(FormalTriangular k A M)ᵐᵒᵖ]
      (Fin d → ExtByZero k M Aᵐᵒᵖ) :=
    { toFun := fun v j ↦ ⟨v.toExt j⟩
      invFun := fun w ↦ ⟨fun j ↦ (w j).toExt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ ExtByZero.ext rfl }
  have : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ (Fin d → ExtByZero k M Aᵐᵒᵖ) :=
    moduleProjective_pi_extByZero_self k A M d
  have hProjCarrier : Module.Projective (FormalTriangular k A M)ᵐᵒᵖ
      ((extByZero k A M).obj F) := Module.Projective.of_equiv' ePi.symm
  have : Projective ((extByZero k A M).obj F) :=
    FGModuleCat.projective_of_moduleProjective (FormalTriangular k A M)ᵐᵒᵖ ((extByZero k A M).obj F)
  exact Retract.projective (ret.map (extByZero k A M))

end RowOneProjective

section StableExtByZeroBasic

variable (k A M : Type u) [Ring k] [Ring A] [IsNoetherianRing Aᵐᵒᵖ]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsNoetherianRing (FormalTriangular k A M)ᵐᵒᵖ]

/-- `(extByZero k A M) ⋙ stableModuleFunctor B` annihilates the projective stable ideal of `A`. -/
theorem extByZero_kills_projectiveStableIdeal :
    (ExactStructure.abelian (FGModuleCat.{u} Aᵐᵒᵖ)).projectiveStableIdeal ≤
      (extByZero k A M ⋙ stableModuleFunctor (FormalTriangular k A M)).kerIdeal := by
  intro N₁ N₂ f hf
  rw [Functor.mem_kerIdeal_hom, Functor.comp_map]
  obtain ⟨P, hP, i, p, rfl⟩ :=
    (stableModuleFunctor_map_eq_zero_iff f).mp
      ((MorphismIdeal.quotientFunctor_map_eq_zero_iff _).mpr hf)
  have : Projective ((extByZero k A M).obj P) := extByZero_projective P
  exact (stableModuleFunctor_map_eq_zero_iff _).mpr
    ⟨(extByZero k A M).obj P, inferInstance, (extByZero k A M).map i, (extByZero k A M).map p,
      (extByZero k A M).map_comp i p⟩

/-- Stable extension-by-zero functor
`stableModuleCategory A ⥤ stableModuleCategory (FormalTriangular k A M)`. -/
@[expose] noncomputable def stableExtByZero :
    stableModuleCategory A ⥤ stableModuleCategory (FormalTriangular k A M) :=
  (ExactStructure.abelian (FGModuleCat.{u} Aᵐᵒᵖ)).projectiveStableIdeal.lift
    (extByZero k A M ⋙ stableModuleFunctor (FormalTriangular k A M))
    (extByZero_kills_projectiveStableIdeal k A M)

/-- `stableExtByZero k A M` is an additive functor. -/
noncomputable instance instAdditiveStableExtByZero : (stableExtByZero k A M).Additive := by
  rw [stableExtByZero]
  infer_instance

@[simp]
theorem stableExtByZero_obj (N : FGModuleCat.{u} Aᵐᵒᵖ) :
    (stableExtByZero k A M).obj ((stableModuleFunctor A).obj N) =
      (stableModuleFunctor (FormalTriangular k A M)).obj ((extByZero k A M).obj N) := rfl

@[simp]
theorem stableExtByZero_map {N₁ N₂ : FGModuleCat.{u} Aᵐᵒᵖ} (f : N₁ ⟶ N₂) :
    (stableExtByZero k A M).map ((stableModuleFunctor A).map f) =
      (stableModuleFunctor (FormalTriangular k A M)).map ((extByZero k A M).map f) := rfl

/-- `stableExtByZero k A M` is full. -/
instance instFullStableExtByZero : (stableExtByZero k A M).Full where
  map_surjective {Z₁ Z₂} gBar := by
    obtain ⟨g, rfl⟩ := (stableModuleFunctor (FormalTriangular k A M)).map_surjective gBar
    obtain ⟨f, rfl⟩ := (extByZero k A M).map_surjective g
    exact ⟨(stableModuleFunctor A).map f, rfl⟩

/-- `stableExtByZero k A M` is faithful: `Hom_B(e₁ B, (0, N₂)) = 0`, so any morphism `(0, N₁) ⟶ (0,
N₂)` factoring through a projective `B`-module factors through `(e₂ B)^m ≅ extByZero (A^m)`. -/
instance instFaithfulStableExtByZero : (stableExtByZero k A M).Faithful where
  map_injective {Z₁ Z₂} {fBar₁ fBar₂} h := by
    obtain ⟨f₁, rfl⟩ := (stableModuleFunctor A).map_surjective fBar₁
    obtain ⟨f₂, rfl⟩ := (stableModuleFunctor A).map_surjective fBar₂
    rw [← sub_eq_zero, ← (stableModuleFunctor A).map_sub]
    have hzero : (stableModuleFunctor (FormalTriangular k A M)).map
        ((extByZero k A M).map (f₁ - f₂)) = 0 := by
      rw [Functor.map_sub, Functor.map_sub, sub_eq_zero]
      exact h
    let f := f₁ - f₂
    obtain ⟨Q, hQ, α₀, β₀, hfac⟩ := (stableModuleFunctor_map_eq_zero_iff _).mp hzero
    obtain ⟨m, qLin, hq⟩ := Module.Finite.exists_fin' (FormalTriangular k A M)ᵐᵒᵖ Q
    let B := FormalTriangular k A M
    let FB : FGModuleCat.{u} Bᵐᵒᵖ := FGModuleCat.of Bᵐᵒᵖ (Fin m → Bᵐᵒᵖ)
    let q : FB ⟶ Q := FGModuleCat.ofHom qLin
    have : Epi q := ConcreteCategory.epi_of_surjective q hq
    let sec : Q ⟶ FB := Projective.factorThru (𝟙 Q) q
    have hsec : sec ≫ q = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) q
    let α : (extByZero k A M).obj Z₁.as ⟶ FB := α₀ ≫ sec
    let β : FB ⟶ (extByZero k A M).obj Z₂.as := q ≫ β₀
    let αLin : ExtByZero k M Z₁.as →ₗ[Bᵐᵒᵖ] (Fin m → Bᵐᵒᵖ) := α.hom.hom
    let βLin : (Fin m → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] ExtByZero k M Z₂.as := β.hom.hom
    have hαβ : (extByZero k A M).map f = α ≫ β := by
      simp only [α, β, Category.assoc]
      rw [← Category.assoc sec q, hsec, Category.id_comp, hfac]
    have hKill : ∀ w : Fin m → Bᵐᵒᵖ,
        βLin w = βLin (fun i ↦ op (⟨0, 0, (w i).unop.snd⟩ : B)) := by
      intro w
      have hw : w - (fun i ↦ op (⟨0, 0, (w i).unop.snd⟩ : B)) =
          fun i ↦ op (⟨(w i).unop.fst, (w i).unop.offDiag, 0⟩ : B) := by
        funext i
        apply unop_injective
        change (w i).unop - (⟨0, 0, (w i).unop.snd⟩ : FormalTriangular k A M) =
          (⟨(w i).unop.fst, (w i).unop.offDiag, 0⟩ : FormalTriangular k A M)
        ext
        · exact sub_zero _
        · exact sub_zero _
        · exact sub_self _
      rw [← sub_eq_zero, ← βLin.map_sub, hw]
      have hsum : (fun i : Fin m ↦ op (⟨(w i).unop.fst, (w i).unop.offDiag, 0⟩ : B)) =
          ∑ i : Fin m, (op (⟨(w i).unop.fst, (w i).unop.offDiag, 0⟩ : B) : Bᵐᵒᵖ) •
            Pi.single i (op (idemLeft k A M)) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same]
          apply unop_injective
          change (⟨(w j).unop.fst, (w j).unop.offDiag, 0⟩ : FormalTriangular k A M) =
            idemLeft k A M * ⟨(w j).unop.fst, (w j).unop.offDiag, 0⟩
          ext <;> simp
        · intro i _ hij
          rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [βLin.map_smul]
      have he₁ : βLin (Pi.single i (op (idemLeft k A M))) = 0 := by
        have hidem : Pi.single i (op (idemLeft k A M)) =
            (op (idemLeft k A M) : Bᵐᵒᵖ) • Pi.single i (1 : Bᵐᵒᵖ) := by
          funext j
          by_cases hij : j = i
          · subst hij
            simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
          · simp [Pi.single_eq_of_ne hij]
        rw [hidem, βLin.map_smul]
        apply ExtByZero.ext
        change op (idemLeft k A M).snd • (βLin (Pi.single i 1)).toExt = 0
        rw [idemLeft_snd, MulOpposite.op_zero, zero_smul]
      rw [he₁, smul_zero]
    let FA : FGModuleCat.{u} Aᵐᵒᵖ := FGModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ)
    have : Projective FA := FGModuleCat.projective_of_free Aᵐᵒᵖ FA
    let αA : Z₁.as ⟶ FA := FGModuleCat.ofHom
      { toFun := fun x i ↦ op ((αLin ⟨x⟩ i).unop.snd)
        map_add' := fun x y ↦ by
          funext i
          have hadd := congrFun (αLin.map_add ⟨x⟩ ⟨y⟩) i
          change op ((αLin (⟨x⟩ + ⟨y⟩) i).unop.snd) =
            op ((αLin ⟨x⟩ i).unop.snd) + op ((αLin ⟨y⟩ i).unop.snd)
          rw [hadd]
          exact MulOpposite.op_add _ _
        map_smul' := fun a x ↦ by
          funext i
          have hsmul := congrFun (αLin.map_smul (op (⟨0, 0, a.unop⟩ : B)) ⟨x⟩) i
          change op ((αLin (op (⟨0, 0, a.unop⟩ : B) • ⟨x⟩) i).unop.snd) =
            a * op ((αLin ⟨x⟩ i).unop.snd)
          rw [hsmul]
          exact MulOpposite.op_mul _ _ }
    let βA : FA ⟶ Z₂.as := FGModuleCat.ofHom
      { toFun := fun u ↦ (βLin (fun i ↦ inrOpAddHom k A M (u i))).toExt
        map_add' := fun u₁ u₂ ↦ by
          have hadd : (fun i : Fin m ↦ inrOpAddHom k A M ((u₁ + u₂) i)) =
              (fun i ↦ inrOpAddHom k A M (u₁ i)) + (fun i ↦ inrOpAddHom k A M (u₂ i)) := by
            funext i
            exact (inrOpAddHom k A M).map_add (u₁ i) (u₂ i)
          exact congrArg ExtByZero.toExt ((congrArg βLin hadd).trans (βLin.map_add _ _))
        map_smul' := fun a u ↦ by
          have hsmul : (fun i : Fin m ↦ inrOpAddHom k A M ((a • u) i)) =
              (op (⟨0, 0, a.unop⟩ : B) : Bᵐᵒᵖ) • (fun i ↦ inrOpAddHom k A M (u i)) := by
            funext i
            apply unop_injective
            change (⟨0, 0, (a * u i).unop⟩ : FormalTriangular k A M) =
              (⟨0, 0, (u i).unop⟩ : FormalTriangular k A M) * ⟨0, 0, a.unop⟩
            ext <;> simp
          exact congrArg ExtByZero.toExt ((congrArg βLin hsmul).trans (βLin.map_smul _ _)) }
    have hf : f = αA ≫ βA := by
      ext x
      change f.hom.hom x = (βLin (fun i ↦ op (⟨0, 0, (αLin ⟨x⟩ i).unop.snd⟩ : B))).toExt
      rw [← hKill (αLin ⟨x⟩)]
      exact congrArg ExtByZero.toExt
        (congrArg (fun φ : (extByZero k A M).obj Z₁.as ⟶ (extByZero k A M).obj Z₂.as ↦
          φ.hom.hom ⟨x⟩) hαβ)
    exact (stableModuleFunctor_map_eq_zero_iff f).mpr ⟨FA, inferInstance, αA, βA, hf⟩

/-- `extByZero k A M` preserves short exact sequences of finitely generated modules. -/
theorem extByZero_shortExact {S : ShortComplex (FGModuleCat.{u} Aᵐᵒᵖ)} (hS : S.ShortExact) :
    (S.map (extByZero k A M)).ShortExact := by
  have hmono : Mono S.f := hS.mono_f
  have hepi : Epi S.g := hS.epi_g
  have hinj : Function.Injective S.f.hom.hom := by
    have : Mono ((forget₂ (FGModuleCat.{u} Aᵐᵒᵖ) (ModuleCat.{u} Aᵐᵒᵖ)).map S.f) :=
      Functor.map_mono _ S.f
    exact (ModuleCat.mono_iff_injective S.f.hom).mp this
  have hsurj : Function.Surjective S.g.hom.hom := by
    have : Epi ((forget₂ (FGModuleCat.{u} Aᵐᵒᵖ) (ModuleCat.{u} Aᵐᵒᵖ)).map S.g) :=
      Functor.map_epi _ S.g
    exact (ModuleCat.epi_iff_surjective S.g.hom).mp this
  have hex : Function.Exact S.f.hom.hom S.g.hom.hom := by
    have hex' := (ShortComplex.exact_map_iff_of_faithful S
      (forget₂ (FGModuleCat.{u} Aᵐᵒᵖ) (ModuleCat.{u} Aᵐᵒᵖ))).mpr hS.exact
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex'
    exact hex'
  refine ShortComplex.ShortExact.mk' ?_
    (ConcreteCategory.mono_of_injective _ fun x y h ↦
      ExtByZero.ext (hinj (congrArg ExtByZero.toExt h)))
    (ConcreteCategory.epi_of_surjective _ fun y ↦
      let ⟨x, hx⟩ := hsurj y.toExt
      ⟨⟨x⟩, ExtByZero.ext hx⟩)
  rw [← ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)
        (ModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hex y.toExt).mp (congrArg ExtByZero.toExt hy)
    exact ⟨⟨x⟩, ExtByZero.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact ExtByZero.ext ((hex (S.f.hom.hom x.toExt)).mpr ⟨x.toExt, rfl⟩)

private noncomputable def mapProjectivePresentation {N : FGModuleCat.{u} Aᵐᵒᵖ}
    (P : (ExactStructure.abelian (FGModuleCat.{u} Aᵐᵒᵖ)).ProjectivePresentation N) :
    (ExactStructure.abelian (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).ProjectivePresentation
      ((extByZero k A M).obj N) where
  K := (extByZero k A M).obj P.K
  P := (extByZero k A M).obj P.P
  i := (extByZero k A M).map P.i
  p := (extByZero k A M).map P.p
  zero := by rw [← Functor.map_comp, P.zero, Functor.map_zero]
  conflation := by
    have hS : (ShortComplex.mk P.i P.p P.zero).ShortExact :=
      (ExactStructure.abelian_conflation _).mp P.conflation
    exact (ExactStructure.abelian_conflation _).mpr (extByZero_shortExact k A M hS)
  isProjective := by
    have : Projective P.P := (ExactStructure.abelian_isProjective_iff P.P).mp P.isProjective
    exact (ExactStructure.abelian_isProjective_iff _).mpr (extByZero_projective P.P)

private lemma comp_eqToHom_eq_eqToHom_comp_of_rfl {C : Type*} [Category C]
    {X X' Y Y' Y'' : C} (hX : X = X') (hY : Y = Y'') (hY' : Y' = Y'') (f : X ⟶ Y) (f' : X' ⟶ Y')
    (hXX : X = X' := by rfl) (hYY : Y = Y' := by rfl) (hff : HEq f f' := by rfl) :
    f ≫ eqToHom hY = eqToHom hX ≫ f' ≫ eqToHom hY' := by
  subst hXX hYY
  rw [eq_of_heq hff]
  simp

/-- `stableExtByZero k A M` commutes up to canonical natural isomorphism with `stableModuleLoop`. -/
noncomputable def stableExtByZeroLoopIso :
    stableExtByZero k A M ⋙ stableModuleLoop (FormalTriangular k A M) ≅
      stableModuleLoop A ⋙ stableExtByZero k A M := by
  let hEA := ExactStructure.abelian_enoughProjectives (A := FGModuleCat.{u} Aᵐᵒᵖ)
  let hEB := ExactStructure.abelian_enoughProjectives
    (A := FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)
  refine NatIso.ofComponents
    (fun Z ↦
      eqToIso (congrArg (stableModuleLoop (FormalTriangular k A M)).obj
        (stableExtByZero_obj k A M Z.as)) ≪≫
      hEB.stableLoopObjIso (mapProjectivePresentation k A M (hEA.projectivePresentation Z.as)) ≪≫
      eqToIso (stableExtByZero_obj k A M (hEA.loopObj Z.as)).symm ≪≫
      eqToIso (congrArg (stableExtByZero k A M).obj
        (hEA.stableLoop_obj_projectiveStableFunctor_obj Z.as).symm)) ?_
  intro Z₁ Z₂ fBar
  obtain ⟨f, rfl⟩ := (stableModuleFunctor A).map_surjective fBar
  let P₁ := hEA.projectivePresentation Z₁.as
  let P₂ := hEA.projectivePresentation Z₂.as
  let Q₁ := mapProjectivePresentation k A M P₁
  let Q₂ := mapProjectivePresentation k A M P₂
  have hnat := hEB.stableLoop_map_comp_stableLoopObjIso_hom Q₁ Q₂ ((extByZero k A M).map f)
  have hker : (stableModuleFunctor (FormalTriangular k A M)).map
      (Q₁.kernelMap Q₂ ((extByZero k A M).map f)) =
      (stableModuleFunctor (FormalTriangular k A M)).map
        ((extByZero k A M).map (hEA.loopMap f)) :=
    ExactStructure.projectiveStableFunctor_map_kernelMap_eq Q₁ Q₂ ((extByZero k A M).map f)
      ((extByZero k A M).map (hEA.loopMiddleMap f))
      ((extByZero k A M).map (hEA.loopMap f))
      (by
        change (extByZero k A M).map (hEA.loopMiddleMap f) ≫ (extByZero k A M).map P₂.p =
          (extByZero k A M).map P₁.p ≫ (extByZero k A M).map f
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (extByZero k A M).map (hEA.loopMiddleMap_comp_loopDeflation f))
      (by
        change (extByZero k A M).map (hEA.loopMap f) ≫ (extByZero k A M).map P₂.i =
          (extByZero k A M).map P₁.i ≫ (extByZero k A M).map (hEA.loopMiddleMap f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (extByZero k A M).map (hEA.loopMap_comp_loopInflation f))
  have hmapA :=
    congrArg (stableExtByZero k A M).map (hEA.stableLoop_map_projectiveStableFunctor_map f)
  have hcomm : (stableModuleLoop (FormalTriangular k A M)).map
      ((stableExtByZero k A M).map ((stableModuleFunctor A).map f)) ≫
      eqToHom (congrArg (stableModuleLoop (FormalTriangular k A M)).obj
        (stableExtByZero_obj k A M Z₂.as)) =
      eqToHom (congrArg (stableModuleLoop (FormalTriangular k A M)).obj
        (stableExtByZero_obj k A M Z₁.as)) ≫
      hEB.stableLoop.map ((ExactStructure.abelian
        (FGModuleCat.{u} (FormalTriangular k A M)ᵐᵒᵖ)).projectiveStableFunctor.map
          ((extByZero k A M).map f)) := rfl
  dsimp only [Functor.comp_obj, Functor.comp_map, mapProjectivePresentation, Iso.trans_hom,
    eqToIso.hom]
  dsimp only [Q₁, Q₂, mapProjectivePresentation] at hnat hker
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hcomm]
  rw [Category.assoc, Category.assoc, Category.assoc]
  rw [← Category.assoc _ (hEB.stableLoopObjIso _).hom, hnat, hker]
  rw [hmapA, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc]
  rw [eqToHom_trans, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans]
  rw [← Category.assoc (eqToHom _) (eqToHom _) _, eqToHom_trans]
  congr 2
  exact comp_eqToHom_eq_eqToHom_comp_of_rfl
    (C := stableModuleCategory (FormalTriangular k A M)) _ _ _ _ _

/-- Objectwise commutation of `stableExtByZero k A M` with iterated loops `(stableModuleLoop _)^n`.
-/
noncomputable def iterateStableExtByZeroLoopIso (n : ℕ) (Z : stableModuleCategory A) :
    ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop (FormalTriangular k A M)) n).obj
        ((stableExtByZero k A M).obj Z)) ≅
      (stableExtByZero k A M).obj
        ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) n).obj Z) := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    exact (stableModuleLoop (FormalTriangular k A M)).mapIso ih ≪≫
      (stableExtByZeroLoopIso k A M).app
        ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) n).obj Z)

end StableExtByZeroBasic

end FormalTriangular

end PaperLib
