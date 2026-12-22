module

public import PaperLib.LinearAlgebra.Alternating.Basis
public import PaperLib.LinearAlgebra.SymmetricPower.Basic

import Mathlib.Data.Sym.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# Double Forms and Symmetric Double Two-Forms

Algebraic foundations for $(p, q)$-double forms `DoubleForm R M p q` (alternating $p$-forms valued
in alternating $q$-forms), pullbacks along linear maps, the submodule `SymDoubleTwoForm R M` of
symmetric double $2$-forms ($\omega(u, v) = \omega(v, u)$), its equivalent 4-tensor symmetry
characterization `SymDoubleTwoForm.fourLinearSymmSubmodule`, the symmetric tensor product
$\alpha \odot \beta = \alpha \otimes \beta + \beta \otimes \alpha$, and the canonical linear
isomorphism with `Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)` when $2$ is invertible on finite free modules.

## Main definitions

* `PaperLib.DoubleForm`: alternating $p$-forms on $M$ valued in alternating $q$-forms on $M$.
* `PaperLib.DoubleForm.pullback`: functorial pullback of $(p, q)$-double forms along linear maps.
* `PaperLib.SymDoubleTwoForm`: submodule of symmetric double $2$-forms
  $\Lambda^{2,2}_{\mathrm{sym}}(M)$.
* `PaperLib.SymDoubleTwoForm.eval4`, `PaperLib.SymDoubleTwoForm.fourLinearSymmSubmodule`,
  `PaperLib.SymDoubleTwoForm.equivFourLinearSymm`: four-vector evaluation and 4-tensor isomorphism.
* `PaperLib.SymDoubleTwoForm.symProd`, `PaperLib.SymDoubleTwoForm.symProdBilin`: symmetric product
  $\alpha \odot \beta = \alpha \otimes \beta + \beta \otimes \alpha$ on $\Lambda^2(M)$.
* `PaperLib.SymDoubleTwoForm.ofSymPower`, `PaperLib.SymDoubleTwoForm.symPowerEquiv`: universal lift
  from `Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)` and linear equivalence when `2` is invertible on finite free
  modules.

## Main results

* `PaperLib.SymDoubleTwoForm.equivFourLinearSymm`: canonical linear equivalence with symmetric
  alternating 4-multilinear forms.
* `PaperLib.SymDoubleTwoForm.symPowerEquiv`: isomorphism with `Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)` when
  `2` is invertible on finite free modules.
* `PaperLib.SymDoubleTwoForm.exists_symProd_ne_zero`,
  `PaperLib.SymDoubleTwoForm.exists_notMem_symDoubleTwoForm`,
  `PaperLib.SymDoubleTwoForm.exists_symDoubleTwoForm_zmod_two_not_in_range_ofSymPower`:
  non-vacuity, asymmetry separation, and characteristic-$2$ sharpness results.

## References

* A. L. Besse, *Einstein Manifolds*, Springer, 1987, DOI: `10.1007/978-3-540-74311-8`.
* R. S. Kulkarni, *On the Bianchi identities*, Math. Ann. 199 (1972), 175–204,
  DOI: `10.1007/bf01429873`.
* A. Gray, *Some relations between curvature and characteristic classes*, Math. Ann. 184 (1970),
  257–267, DOI: `10.1007/bf01350854`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, 1998, ISBN: `3-540-64243-9`.
* Yakov Berchenko-Kogan, Lily DiPaulo, *Finite Element Spaces of Double Two-Forms With
  Polynomial Coefficients*, arXiv:2511.19297 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Double $(p, q)$-Forms and Functorial Pullback -/

section DoubleFormSection

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The space of `(p, q)`-double forms on an `R`-module `M`, represented as alternating `p`-forms
valued in scalar alternating `q`-forms `M [⋀^Fin q]→ₗ[R] R`. -/
abbrev DoubleForm (p q : ℕ) : Type _ :=
  M [⋀^Fin p]→ₗ[R] (M [⋀^Fin q]→ₗ[R] R)

variable {R M}

namespace DoubleForm

/-- Pullback of a `(p, q)`-double form along an `R`-linear map `f : M' →ₗ[R] M`. -/
def pullback {M' : Type*} [AddCommGroup M'] [Module R M'] {p q : ℕ}
    (f : M' →ₗ[R] M) : DoubleForm R M p q →ₗ[R] DoubleForm R M' p q where
  toFun ω :=
    let compRight : (M [⋀^Fin q]→ₗ[R] R) →ₗ[R] (M' [⋀^Fin q]→ₗ[R] R) :=
      { toFun := fun α ↦ α.compLinearMap f
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    compRight.compAlternatingMap (ω.compLinearMap f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `DoubleForm.pullback`. -/
theorem pullback_def {M' : Type*} [AddCommGroup M'] [Module R M'] {p q : ℕ}
    (f : M' →ₗ[R] M) (ω : DoubleForm R M p q) (u : Fin p → M') :
    pullback f ω u = (ω (f ∘ u)).compLinearMap f := by rfl

/-- Pointwise evaluation of `DoubleForm.pullback f ω` on `u` and `v`. -/
@[simp, grind =]
theorem pullback_apply {M' : Type*} [AddCommGroup M'] [Module R M'] {p q : ℕ}
    (f : M' →ₗ[R] M) (ω : DoubleForm R M p q) (u : Fin p → M') (v : Fin q → M') :
    pullback f ω u v = ω (f ∘ u) (f ∘ v) := by rfl

/-- Pulling back along the identity linear map is the identity on `(p, q)`-double forms. -/
@[simp]
theorem pullback_id {p q : ℕ} (ω : DoubleForm R M p q) :
    pullback (LinearMap.id (R := R) (M := M)) ω = ω := by rfl

/-- Contravariant functoriality of `DoubleForm.pullback` under linear composition. -/
theorem pullback_comp {M' M'' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup M''] [Module R M''] {p q : ℕ}
    (g : M' →ₗ[R] M) (f : M'' →ₗ[R] M') (ω : DoubleForm R M p q) :
    pullback (g.comp f) ω = pullback f (pullback g ω) := by rfl

end DoubleForm

end DoubleFormSection

/-! ### 2. Symmetric Double Two-Forms and Four-Tensor Symmetry Equivalence -/

section SymDoubleTwoFormSection

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The `R`-submodule of symmetric double `2`-forms on `M`: alternating `(2, 2)`-forms
`ω : DoubleForm R M 2 2` invariant under swapping the two pair-arguments `ω u v = ω v u`. -/
def SymDoubleTwoForm : Submodule R (DoubleForm R M 2 2) where
  carrier := {ω | ∀ u v : Fin 2 → M, ω u v = ω v u}
  zero_mem' _ _ := rfl
  add_mem' ha hb u v := by simp [ha u v, hb u v]
  smul_mem' c _ ha u v := by simp [ha u v]

/-- Definitional carrier characterization of `SymDoubleTwoForm`. -/
theorem symDoubleTwoForm_def :
    (SymDoubleTwoForm R M : Set (DoubleForm R M 2 2)) =
      {ω | ∀ u v : Fin 2 → M, ω u v = ω v u} := by rfl

/-- Membership characterization of `SymDoubleTwoForm`: `ω u v = ω v u` for all pairs. -/
@[grind =]
theorem mem_symDoubleTwoForm_iff {ω : DoubleForm R M 2 2} :
    ω ∈ SymDoubleTwoForm R M ↔ ∀ u v : Fin 2 → M, ω u v = ω v u := by rfl

private lemma fin_two_eq_cons {α : Type*} (u : Fin 2 → α) : u = ![u 0, u 1] := by
  ext i
  fin_cases i <;> rfl

private lemma perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-- Four-vector membership characterization of `SymDoubleTwoForm`. -/
theorem mem_symDoubleTwoForm_iff_four {ω : DoubleForm R M 2 2} :
    ω ∈ SymDoubleTwoForm R M ↔ ∀ x y z w : M, ω ![x, y] ![z, w] = ω ![z, w] ![x, y] := by
  refine ⟨fun h x y z w ↦ h ![x, y] ![z, w], fun h u v ↦ ?_⟩
  rw [fin_two_eq_cons u, fin_two_eq_cons v]
  exact h (u 0) (u 1) (v 0) (v 1)

namespace SymDoubleTwoForm

/-- Direct `AddCommGroup` instance on `SymDoubleTwoForm R M` avoiding nested alternating-map
backtracking. -/
instance instAddCommGroup : AddCommGroup (SymDoubleTwoForm R M) :=
  @Submodule.addCommGroup R (DoubleForm R M 2 2) _
    AlternatingMap.instAddCommGroup AlternatingMap.instModuleAddCommGroup (SymDoubleTwoForm R M)

/-- Direct `Module R` instance on `SymDoubleTwoForm R M` avoiding nested alternating-map
backtracking. -/
instance instModule : Module R (SymDoubleTwoForm R M) :=
  @Submodule.module R (DoubleForm R M 2 2) _
    AlternatingMap.instAddCommGroup.toAddCommMonoid AlternatingMap.instModuleAddCommGroup
    (SymDoubleTwoForm R M)

variable {R M}

/-- Extensionality for symmetric double `2`-forms on arbitrary `Fin 2 → M` inputs. -/
@[ext]
theorem ext {ω₁ ω₂ : SymDoubleTwoForm R M} (h : ∀ u v : Fin 2 → M, ω₁.val u v = ω₂.val u v) :
    ω₁ = ω₂ :=
  Subtype.ext (AlternatingMap.ext fun u ↦ AlternatingMap.ext fun v ↦ h u v)

/-- Four-argument extensionality for symmetric double `2`-forms. -/
theorem ext_four {ω₁ ω₂ : SymDoubleTwoForm R M}
    (h : ∀ x y z w : M, ω₁.val ![x, y] ![z, w] = ω₂.val ![x, y] ![z, w]) : ω₁ = ω₂ :=
  ext fun u v ↦ by rw [fin_two_eq_cons u, fin_two_eq_cons v]; exact h (u 0) (u 1) (v 0) (v 1)

/-- Evaluate a symmetric double `2`-form on four vectors `(x, y; z, w)`. -/
def eval4 (ω : SymDoubleTwoForm R M) (x y z w : M) : R :=
  ω.val ![x, y] ![z, w]

/-- Definitional formula for `SymDoubleTwoForm.eval4`. -/
theorem eval4_def (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 ω x y z w = ω.val ![x, y] ![z, w] := by rfl

/-- Evaluation of `0` on four vectors vanishes. -/
@[simp]
theorem eval4_zero (x y z w : M) : eval4 (0 : SymDoubleTwoForm R M) x y z w = 0 := by rfl

/-- Additivity of `SymDoubleTwoForm.eval4`. -/
@[simp]
theorem eval4_add (ω₁ ω₂ : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 (ω₁ + ω₂) x y z w = eval4 ω₁ x y z w + eval4 ω₂ x y z w := by rfl

/-- Negation compatibility of `SymDoubleTwoForm.eval4`. -/
@[simp]
theorem eval4_neg (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 (-ω) x y z w = -eval4 ω x y z w := by rfl

/-- Subtraction compatibility of `SymDoubleTwoForm.eval4`. -/
@[simp]
theorem eval4_sub (ω₁ ω₂ : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 (ω₁ - ω₂) x y z w = eval4 ω₁ x y z w - eval4 ω₂ x y z w := by rfl

/-- Scalar linearity of `SymDoubleTwoForm.eval4`. -/
@[simp]
theorem eval4_smul (c : R) (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 (c • ω) x y z w = c * eval4 ω x y z w := by rfl

/-- Antisymmetry in the first pair of arguments of `SymDoubleTwoForm.eval4`. -/
theorem eval4_swap_fst (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 ω y x z w = -eval4 ω x y z w := by
  have h := AlternatingMap.map_swap (ω.val) ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
  have h01 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [h01] at h
  exact congrArg (fun f : M [⋀^Fin 2]→ₗ[R] R ↦ f ![z, w]) h

/-- Antisymmetry in the second pair of arguments of `SymDoubleTwoForm.eval4`. -/
theorem eval4_swap_snd (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 ω x y w z = -eval4 ω x y z w := by
  have h := AlternatingMap.map_swap (ω.val ![x, y]) ![z, w] (show (0 : Fin 2) ≠ 1 by decide)
  have h01 : ![z, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, z] := by
    ext i; fin_cases i <;> rfl
  rw [h01] at h
  exact h

/-- Symmetry under swapping the first and second pairs of arguments of `SymDoubleTwoForm.eval4`. -/
theorem eval4_swap_pairs (ω : SymDoubleTwoForm R M) (x y z w : M) :
    eval4 ω z w x y = eval4 ω x y z w :=
  ω.property ![z, w] ![x, y]

variable (R M) in
/-- The `R`-submodule of 4-multilinear forms `T : M^4 → R` that alternate on the first two slots,
alternate on the last two slots, and are invariant under swapping `(x, y)` with `(z, w)`. -/
def fourLinearSymmSubmodule :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ M) R) where
  carrier :=
    {T | (∀ x y z w : M, T ![x, y, z, w] = T ![z, w, x, y]) ∧
      (∀ x z w : M, T ![x, x, z, w] = 0) ∧
      (∀ x y z : M, T ![x, y, z, z] = 0)}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' ha hb :=
    ⟨fun x y z w ↦ by simp [ha.1 x y z w, hb.1 x y z w],
     fun x z w ↦ by simp [ha.2.1 x z w, hb.2.1 x z w],
     fun x y z ↦ by simp [ha.2.2 x y z, hb.2.2 x y z]⟩
  smul_mem' c _ ha :=
    ⟨fun x y z w ↦ by simp [ha.1 x y z w],
     fun x z w ↦ by simp [ha.2.1 x z w],
     fun x y z ↦ by simp [ha.2.2 x y z]⟩

/-- Membership characterization of `SymDoubleTwoForm.fourLinearSymmSubmodule`. -/
@[grind =]
theorem mem_fourLinearSymmSubmodule_iff {T : MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ M) R} :
    T ∈ fourLinearSymmSubmodule R M ↔
      (∀ x y z w : M, T ![x, y, z, w] = T ![z, w, x, y]) ∧
        (∀ x z w : M, T ![x, x, z, w] = 0) ∧
        (∀ x y z : M, T ![x, y, z, z] = 0) := by rfl

private lemma castAdd_update_eq {M : Type*} {m : Fin 4 → M} {a : Fin 2} {z : M} :
    (fun j : Fin 2 ↦ Function.update m (Fin.castAdd 2 a) z (Fin.castAdd 2 j)) =
      Function.update (fun j : Fin 2 ↦ m (Fin.castAdd 2 j)) a z := by
  ext j; simp [Function.update_apply, Fin.ext_iff]

private lemma natAdd_update_castAdd {M : Type*} {m : Fin 4 → M} {a : Fin 2} {z : M} :
    (fun j : Fin 2 ↦ Function.update m (Fin.castAdd 2 a) z (Fin.natAdd 2 j)) =
      (fun j : Fin 2 ↦ m (Fin.natAdd 2 j)) := by
  ext j; refine Function.update_of_ne ?_ _ _; simp [Fin.ext_iff]; omega

private lemma castAdd_update_natAdd {M : Type*} {m : Fin 4 → M} {b : Fin 2} {z : M} :
    (fun j : Fin 2 ↦ Function.update m (Fin.natAdd 2 b) z (Fin.castAdd 2 j)) =
      (fun j : Fin 2 ↦ m (Fin.castAdd 2 j)) := by
  ext j; refine Function.update_of_ne ?_ _ _; simp [Fin.ext_iff]; omega

private lemma natAdd_update_eq {M : Type*} {m : Fin 4 → M} {b : Fin 2} {z : M} :
    (fun j : Fin 2 ↦ Function.update m (Fin.natAdd 2 b) z (Fin.natAdd 2 j)) =
      Function.update (fun j : Fin 2 ↦ m (Fin.natAdd 2 j)) b z := by
  ext j; simp [Function.update_apply, Fin.ext_iff]

private lemma append_update_left {M : Type*} {u v : Fin 2 → M} {i : Fin 2} {z : M} :
    ![Function.update u i z 0, Function.update u i z 1, v 0, v 1] =
      Function.update ![u 0, u 1, v 0, v 1] (Fin.castAdd 2 i) z := by
  ext k
  fin_cases k <;> fin_cases i <;> simp [Fin.ext_iff]

private lemma append_update_right {M : Type*} {u v : Fin 2 → M} {j : Fin 2} {z : M} :
    ![u 0, u 1, Function.update v j z 0, Function.update v j z 1] =
      Function.update ![u 0, u 1, v 0, v 1] (Fin.natAdd 2 j) z := by
  ext k
  fin_cases k <;> fin_cases j <;> simp [Fin.ext_iff]

/-- Canonical `R`-linear equivalence identifying symmetric double `2`-forms `SymDoubleTwoForm R M`
with 4-multilinear maps alternating in the first two and last two slots and invariant under
swapping `(x, y)` with `(z, w)`. -/
def equivFourLinearSymm : SymDoubleTwoForm R M ≃ₗ[R] fourLinearSymmSubmodule R M where
  toFun ω :=
    ⟨{ toFun := fun x ↦ ω.val (fun j ↦ x (Fin.castAdd 2 j)) (fun j ↦ x (Fin.natAdd 2 j))
       map_update_add' := by
         intro dec m i x y
         cases Subsingleton.elim dec (instDecidableEqFin 4)
         refine Fin.addCases (m := 2) (n := 2) (fun a ↦ ?_) (fun b ↦ ?_) i
         · simp only [castAdd_update_eq, natAdd_update_castAdd, ω.val.map_update_add, add_apply]
         · simp only [castAdd_update_natAdd, natAdd_update_eq,
             (ω.val (fun j ↦ m (Fin.castAdd 2 j))).map_update_add]
       map_update_smul' := by
         intro dec m i c x
         cases Subsingleton.elim dec (instDecidableEqFin 4)
         refine Fin.addCases (m := 2) (n := 2) (fun a ↦ ?_) (fun b ↦ ?_) i
         · simp only [castAdd_update_eq, natAdd_update_castAdd, ω.val.map_update_smul, smul_apply,
             RingHom.id_apply]
         · simp only [castAdd_update_natAdd, natAdd_update_eq,
             (ω.val (fun j ↦ m (Fin.castAdd 2 j))).map_update_smul, RingHom.id_apply] },
     ⟨fun x y z w ↦ by
        have hx : (fun j : Fin 2 ↦ ![x, y, z, w] (Fin.castAdd 2 j)) = ![x, y] := by
          ext k; fin_cases k <;> rfl
        have hy : (fun j : Fin 2 ↦ ![x, y, z, w] (Fin.natAdd 2 j)) = ![z, w] := by
          ext k; fin_cases k <;> rfl
        have hx' : (fun j : Fin 2 ↦ ![z, w, x, y] (Fin.castAdd 2 j)) = ![z, w] := by
          ext k; fin_cases k <;> rfl
        have hy' : (fun j : Fin 2 ↦ ![z, w, x, y] (Fin.natAdd 2 j)) = ![x, y] := by
          ext k; fin_cases k <;> rfl
        change ω.val (fun j ↦ ![x, y, z, w] (Fin.castAdd 2 j))
            (fun j ↦ ![x, y, z, w] (Fin.natAdd 2 j)) =
          ω.val (fun j ↦ ![z, w, x, y] (Fin.castAdd 2 j))
            (fun j ↦ ![z, w, x, y] (Fin.natAdd 2 j))
        rw [hx, hy, hx', hy', ω.property ![x, y] ![z, w]],
      fun x z w ↦ by
        have hx : (fun j : Fin 2 ↦ ![x, x, z, w] (Fin.castAdd 2 j)) = ![x, x] := by
          ext k; fin_cases k <;> rfl
        change ω.val (fun j ↦ ![x, x, z, w] (Fin.castAdd 2 j))
            (fun j ↦ ![x, x, z, w] (Fin.natAdd 2 j)) = 0
        rw [hx, ω.val.map_eq_zero_of_eq (v := ![x, x]) (i := 0) (j := 1) rfl (by decide),
          zero_apply],
      fun x y z ↦ by
        have hy : (fun j : Fin 2 ↦ ![x, y, z, z] (Fin.natAdd 2 j)) = ![z, z] := by
          ext k; fin_cases k <;> rfl
        change ω.val (fun j ↦ ![x, y, z, z] (Fin.castAdd 2 j))
            (fun j ↦ ![x, y, z, z] (Fin.natAdd 2 j)) = 0
        rw [hy]
        exact (ω.val _).map_eq_zero_of_eq (v := ![z, z]) (i := 0) (j := 1) rfl (by decide)⟩⟩
  invFun T :=
    ⟨{ toFun := fun u ↦
        { toFun := fun v ↦ T.val ![u 0, u 1, v 0, v 1]
          map_update_add' := by
            intro dec v j x y
            cases Subsingleton.elim dec (instDecidableEqFin 2)
            simp only [append_update_right, T.val.map_update_add]
          map_update_smul' := by
            intro dec v j c x
            cases Subsingleton.elim dec (instDecidableEqFin 2)
            simp only [append_update_right, T.val.map_update_smul]
          map_eq_zero_of_eq' := fun v i j hv hij ↦ by
            have h01 : v 0 = v 1 := by
              fin_cases i <;> fin_cases j <;> simp_all
            rw [h01]; exact T.property.2.2 (u 0) (u 1) (v 1) }
       map_update_add' := by
         intro dec u i x y
         cases Subsingleton.elim dec (instDecidableEqFin 2)
         ext v
         dsimp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk]
         simp only [append_update_left, T.val.map_update_add]
         rfl
       map_update_smul' := by
         intro dec u i c x
         cases Subsingleton.elim dec (instDecidableEqFin 2)
         ext v
         dsimp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk]
         simp only [append_update_left, T.val.map_update_smul]
         rfl
       map_eq_zero_of_eq' := fun u i j hu hij ↦ by
         ext v
         have h01 : u 0 = u 1 := by
           fin_cases i <;> fin_cases j <;> simp_all
         change T.val ![u 0, u 1, v 0, v 1] = 0
         rw [h01]; exact T.property.2.1 (u 1) (v 0) (v 1) },
     fun u v ↦ T.property.1 (u 0) (u 1) (v 0) (v 1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := by
    ext u v
    have h1 : (fun j : Fin 2 ↦ ![u 0, u 1, v 0, v 1] (Fin.castAdd 2 j)) = u := by
      ext k; fin_cases k <;> rfl
    have h2 : (fun j : Fin 2 ↦ ![u 0, u 1, v 0, v 1] (Fin.natAdd 2 j)) = v := by
      ext k; fin_cases k <;> rfl
    change ω.val (fun j ↦ ![u 0, u 1, v 0, v 1] (Fin.castAdd 2 j))
        (fun j ↦ ![u 0, u 1, v 0, v 1] (Fin.natAdd 2 j)) = ω.val u v
    rw [h1, h2]
  right_inv T := by
    refine Subtype.ext (MultilinearMap.ext fun x ↦ ?_)
    have h0 : x (Fin.castAdd 2 (0 : Fin 2)) = x 0 := rfl
    have h1 : x (Fin.castAdd 2 (1 : Fin 2)) = x 1 := rfl
    have h2 : x (Fin.natAdd 2 (0 : Fin 2)) = x 2 := rfl
    have h3 : x (Fin.natAdd 2 (1 : Fin 2)) = x 3 := rfl
    have hx : ![x 0, x 1, x 2, x 3] = x := by ext k; fin_cases k <;> rfl
    change T.val ![x (Fin.castAdd 2 (0 : Fin 2)), x (Fin.castAdd 2 (1 : Fin 2)),
        x (Fin.natAdd 2 (0 : Fin 2)), x (Fin.natAdd 2 (1 : Fin 2))] = T.val x
    rw [h0, h1, h2, h3, hx]

/-- Evaluation of `SymDoubleTwoForm.equivFourLinearSymm ω` on `![x, y, z, w]` equals
`eval4 ω x y z w`. -/
@[simp, grind =]
theorem equivFourLinearSymm_apply_four (ω : SymDoubleTwoForm R M) (x y z w : M) :
    (equivFourLinearSymm ω).val ![x, y, z, w] = eval4 ω x y z w := by
  have h1 : (fun j : Fin 2 ↦ ![x, y, z, w] (Fin.castAdd 2 j)) = ![x, y] := by
    ext k; fin_cases k <;> rfl
  have h2 : (fun j : Fin 2 ↦ ![x, y, z, w] (Fin.natAdd 2 j)) = ![z, w] := by
    ext k; fin_cases k <;> rfl
  rw [equivFourLinearSymm]
  change ω.val (fun j ↦ ![x, y, z, w] (Fin.castAdd 2 j))
      (fun j ↦ ![x, y, z, w] (Fin.natAdd 2 j)) = ω.val ![x, y] ![z, w]
  rw [h1, h2]

/-- Pullback of a symmetric double `2`-form along an `R`-linear map `f : M' →ₗ[R] M`. -/
def pullback {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M) :
    SymDoubleTwoForm R M →ₗ[R] SymDoubleTwoForm R M' where
  toFun ω := ⟨DoubleForm.pullback f ω.val, fun u v ↦ ω.property (f ∘ u) (f ∘ v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `SymDoubleTwoForm.pullback`. -/
theorem pullback_def {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M)
    (ω : SymDoubleTwoForm R M) :
    (pullback f ω).val = DoubleForm.pullback f ω.val := by rfl

/-- Pointwise evaluation of `SymDoubleTwoForm.pullback f ω` on `u` and `v`. -/
@[simp, grind =]
theorem pullback_apply {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M)
    (ω : SymDoubleTwoForm R M) (u v : Fin 2 → M') :
    (pullback f ω).val u v = ω.val (f ∘ u) (f ∘ v) := by rfl

/-- Pulling back along the identity linear map is the identity. -/
@[simp]
theorem pullback_id (ω : SymDoubleTwoForm R M) :
    pullback (LinearMap.id (R := R) (M := M)) ω = ω := by rfl

/-- Contravariant functoriality of `SymDoubleTwoForm.pullback`. -/
theorem pullback_comp {M' M'' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup M''] [Module R M''] (g : M' →ₗ[R] M) (f : M'' →ₗ[R] M')
    (ω : SymDoubleTwoForm R M) :
    pullback (g.comp f) ω = pullback f (pullback g ω) := by rfl

/-! ### 3. Symmetric Tensor Product `α ⊙ β` and Lift from `Sym[R]^2(Λ² M)` -/

/-- The symmetric product `α ⊙ β = α ⊗ β + β ⊗ α` of two alternating `2`-forms
`α, β : M [⋀^Fin 2]→ₗ[R] R`, as a symmetric double `2`-form. -/
def symProd (α β : M [⋀^Fin 2]→ₗ[R] R) : SymDoubleTwoForm R M :=
  ⟨α.smulRight β + β.smulRight α, fun u v ↦ by
    simp [mul_comm, add_comm]⟩

/-- Definitional formula for `SymDoubleTwoForm.symProd`. -/
theorem symProd_def (α β : M [⋀^Fin 2]→ₗ[R] R) :
    (symProd α β).val = α.smulRight β + β.smulRight α := by rfl

/-- Pointwise evaluation of `symProd α β` on `u` and `v`:
`(symProd α β).1 u v = α u * β v + β u * α v`. -/
@[simp, grind =]
theorem symProd_apply (α β : M [⋀^Fin 2]→ₗ[R] R) (u v : Fin 2 → M) :
    (symProd α β).val u v = α u * β v + β u * α v := by rfl

/-- Four-vector evaluation of `symProd α β`. -/
theorem eval4_symProd (α β : M [⋀^Fin 2]→ₗ[R] R) (x y z w : M) :
    eval4 (symProd α β) x y z w = α ![x, y] * β ![z, w] + β ![x, y] * α ![z, w] := by rfl

/-- Symmetry `symProd α β = symProd β α`. -/
theorem symProd_comm (α β : M [⋀^Fin 2]→ₗ[R] R) : symProd α β = symProd β α := by
  ext u v; simp [add_comm]

/-- Left additivity of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_add_left (α₁ α₂ β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd (α₁ + α₂) β = symProd α₁ β + symProd α₂ β := by
  ext u v; simp; ring

/-- Right additivity of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_add_right (α β₁ β₂ : M [⋀^Fin 2]→ₗ[R] R) :
    symProd α (β₁ + β₂) = symProd α β₁ + symProd α β₂ := by
  ext u v; simp; ring

/-- Left scalar linearity of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_smul_left (c : R) (α β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd (c • α) β = c • symProd α β := by
  ext u v; simp; ring

/-- Right scalar linearity of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_smul_right (c : R) (α β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd α (c • β) = c • symProd α β := by
  ext u v; simp; ring

/-- Left zero annihilation of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_zero_left (β : M [⋀^Fin 2]→ₗ[R] R) : symProd (0 : M [⋀^Fin 2]→ₗ[R] R) β = 0 := by
  ext u v; simp

/-- Right zero annihilation of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_zero_right (α : M [⋀^Fin 2]→ₗ[R] R) : symProd α (0 : M [⋀^Fin 2]→ₗ[R] R) = 0 := by
  ext u v; simp

/-- Pullback distributes over the symmetric product `symProd`. -/
@[simp]
theorem pullback_symProd {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M)
    (α β : M [⋀^Fin 2]→ₗ[R] R) :
    pullback f (symProd α β) = symProd (α.compLinearMap f) (β.compLinearMap f) := by rfl

/-- Left negation compatibility of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_neg_left (α β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd (-α) β = -symProd α β := by
  ext u v; simp; ring

/-- Right negation compatibility of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_neg_right (α β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd α (-β) = -symProd α β := by
  ext u v; simp; ring

/-- Left subtraction compatibility of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_sub_left (α₁ α₂ β : M [⋀^Fin 2]→ₗ[R] R) :
    symProd (α₁ - α₂) β = symProd α₁ β - symProd α₂ β := by
  ext u v; simp; ring

/-- Right subtraction compatibility of `SymDoubleTwoForm.symProd`. -/
@[simp]
theorem symProd_sub_right (α β₁ β₂ : M [⋀^Fin 2]→ₗ[R] R) :
    symProd α (β₁ - β₂) = symProd α β₁ - symProd α β₂ := by
  ext u v; simp; ring

variable (R M) in
/-- Bilinear map `(α, β) ↦ α ⊙ β` on `M [⋀^Fin 2]→ₗ[R] R` valued in `SymDoubleTwoForm R M`. -/
def symProdBilin :
    (M [⋀^Fin 2]→ₗ[R] R) →ₗ[R] (M [⋀^Fin 2]→ₗ[R] R) →ₗ[R] SymDoubleTwoForm R M :=
  LinearMap.mk₂ R symProd symProd_add_left symProd_smul_left symProd_add_right symProd_smul_right

/-- Evaluation of `SymDoubleTwoForm.symProdBilin` equals `SymDoubleTwoForm.symProd`. -/
@[simp, grind =]
theorem symProdBilin_apply (α β : M [⋀^Fin 2]→ₗ[R] R) :
    symProdBilin R M α β = symProd α β := by rfl

end SymDoubleTwoForm

end SymDoubleTwoFormSection

namespace SymDoubleTwoForm

section SymPowerLift

variable (R : Type) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
/-- The multilinear map `(α₀, α₁) ↦ α₀ ⊙ α₁` before descending to `Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)`.
-/
def symProdMultilinear :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ M [⋀^Fin 2]→ₗ[R] R) (SymDoubleTwoForm R M) where
  toFun f := symProd (f 0) (f 1)
  map_update_add' := by
    intro dec f i x y
    cases Subsingleton.elim dec (instDecidableEqFin 2)
    ext u v
    fin_cases i <;> simp
  map_update_smul' := by
    intro dec f i c x
    cases Subsingleton.elim dec (instDecidableEqFin 2)
    ext u v
    fin_cases i <;> simp

lemma symProdMultilinear_isSymmetric :
    (symProdMultilinear R M).IsSymmetric := by
  intro σ
  ext f u v
  simp only [MultilinearMap.domDomCongr_apply, symProdMultilinear, MultilinearMap.coe_mk,
    symProd_apply]
  rcases perm_fin_two_eq σ with rfl | rfl
  · rfl
  · have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
    have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
    rw [h0, h1]
    ring

variable (M) in
/-- The canonical `R`-linear map `Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R) →ₗ[R] SymDoubleTwoForm R M`
sending the pure symmetric tensor `⨂ₛ[R] ![α, β]` to `α ⊙ β = α ⊗ β + β ⊗ α`. -/
noncomputable def ofSymPower :
    Sym[R]^2 (M [⋀^Fin 2]→ₗ[R] R) →ₗ[R] SymDoubleTwoForm R M :=
  SymmetricPower.lift (symProdMultilinear R M)
    (fun σ ↦ symProdMultilinear_isSymmetric R σ)

/-- Definitional characterization of `SymDoubleTwoForm.ofSymPower` via `SymmetricPower.lift`. -/
theorem ofSymPower_def :
    ofSymPower R M =
      SymmetricPower.lift (symProdMultilinear R M)
        (fun σ ↦ symProdMultilinear_isSymmetric R σ) := by rfl

/-- Evaluating `SymDoubleTwoForm.ofSymPower` on a pure symmetric tensor `⨂ₛ[R] i, f i`. -/
@[simp, grind =]
theorem ofSymPower_tprod (f : Fin 2 → M [⋀^Fin 2]→ₗ[R] R) :
    ofSymPower R M (⨂ₛ[R] i, f i) = symProd (f 0) (f 1) := by
  rw [ofSymPower_def]
  exact SymmetricPower.lift_tprod (symProdMultilinear R M) _ f

/-- Evaluating `SymDoubleTwoForm.ofSymPower` on a pair `⨂ₛ[R] ![α, β]` yields `symProd α β`. -/
theorem ofSymPower_tprod_pair (α β : M [⋀^Fin 2]→ₗ[R] R) :
    ofSymPower R M (⨂ₛ[R] i, ![α, β] i) = symProd α β :=
  ofSymPower_tprod R ![α, β]

end SymPowerLift

section FiniteFreeEquiv

variable (R : Type) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def symRep {κ : Type*} (s : Sym κ 2) : Fin 2 → κ :=
  Function.surjInv Sym.ofFn_surjective s

private lemma ofFn_symRep {κ : Type*} (s : Sym κ 2) : Sym.ofFn (symRep s) = s :=
  Function.surjInv_eq Sym.ofFn_surjective s

private noncomputable def symPairCoeff [Invertible (2 : R)] {κ : Type*} (f : Fin 2 → κ) : R := by
  classical
  exact if f 0 = f 1 then ⅟(2 : R) else 1

private lemma symPairCoeff_of_eq [Invertible (2 : R)] {κ : Type*} {f : Fin 2 → κ}
    (h : f 0 = f 1) : symPairCoeff R f = ⅟(2 : R) := by
  classical
  simp only [symPairCoeff]
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma symPairCoeff_of_ne [Invertible (2 : R)] {κ : Type*} {f : Fin 2 → κ}
    (h : f 0 ≠ f 1) : symPairCoeff R f = 1 := by
  classical
  simp only [symPairCoeff]
  split_ifs with h'
  · exact absurd h' h
  · rfl

private lemma symPair_eval_eq_of_ofFn_eq {I : Type*} [LinearOrder I] [Invertible (2 : R)]
    (b : Module.Basis I R M) {f g : Fin 2 → Set.powersetCard I 2} (hfg : Sym.ofFn f = Sym.ofFn g)
    (ω : SymDoubleTwoForm R M) :
    symPairCoeff R f * ω.val (b.alternatingTuple (f 0)) (b.alternatingTuple (f 1)) =
      symPairCoeff R g * ω.val (b.alternatingTuple (g 0)) (b.alternatingTuple (g 1)) := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hfg
  rcases perm_fin_two_eq σ with rfl | rfl
  · have hfg' : f = g := hσ
    rw [hfg']
  · have h0 : f 1 = g 0 := congrFun hσ 0
    have h1 : f 0 = g 1 := congrFun hσ 1
    have hc : symPairCoeff R f = symPairCoeff R g := by
      by_cases hf : f 0 = f 1
      · have hg : g 0 = g 1 := by rw [← h0, ← h1, hf]
        rw [symPairCoeff_of_eq R hf, symPairCoeff_of_eq R hg]
      · have hg : g 0 ≠ g 1 := by rw [← h0, ← h1]; exact Ne.symm hf
        rw [symPairCoeff_of_ne R hf, symPairCoeff_of_ne R hg]
    rw [hc, ← h0, ← h1, ω.property (b.alternatingTuple (f 1)) (b.alternatingTuple (f 0))]

/-- Coordinate inverse map `SymDoubleTwoForm R M →ₗ[R] Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)` with respect
to a finite linearly ordered basis `b` when `2` is invertible. -/
private noncomputable def toSymPower {I : Type*} [LinearOrder I] [Fintype I]
    [Invertible (2 : R)] (b : Module.Basis I R M) :
    SymDoubleTwoForm R M →ₗ[R] Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R) where
  toFun ω :=
    ∑ s : Sym (Set.powersetCard I 2) 2,
      (symPairCoeff R (symRep s) *
        ω.val (b.alternatingTuple (symRep s 0)) (b.alternatingTuple (symRep s 1))) •
          (b.alternatingMapBasis 2).symmetricPower 2 s
  map_add' ω₁ ω₂ := by
    simp only [Submodule.coe_add, add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r ω := by
    simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
    exact congrArg (· • _) (by ring)

private lemma toSymPower_ofSymPower {I : Type*} [LinearOrder I] [Fintype I]
    [Invertible (2 : R)] (b : Module.Basis I R M) (x : Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)) :
    toSymPower R b (ofSymPower R M x) = x := by
  classical
  let B := b.alternatingMapBasis 2
  let S := B.symmetricPower 2
  suffices hlin : (toSymPower R b).comp (ofSymPower R M) = LinearMap.id from
    LinearMap.congr_fun hlin x
  refine S.ext fun t ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  have hSt : S t = ⨂ₛ[R] i, B (symRep t i) := by
    rw [show S t = SymmetricPower.tprodOfSym R B t from Module.Basis.symmetricPower_apply B t,
      ← ofFn_symRep t, SymmetricPower.tprodOfSym_ofFn, ofFn_symRep]
  conv_lhs => rw [hSt, ofSymPower_tprod]
  dsimp only [toSymPower, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t]
  · have hcoeff : symPairCoeff R (symRep t) *
        (symProd (B (symRep t 0)) (B (symRep t 1))).val
          (b.alternatingTuple (symRep t 0)) (b.alternatingTuple (symRep t 1)) = 1 := by
      simp only [symProd_apply, B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_self]
      by_cases hdiag : symRep t 0 = symRep t 1
      · rw [symPairCoeff_of_eq R hdiag, hdiag, Module.Basis.alternatingElem_self]
        ring_nf
        exact invOf_mul_self 2
      · rw [symPairCoeff_of_ne R hdiag, b.alternatingElem_ne 2 hdiag,
          b.alternatingElem_ne 2 (Ne.symm hdiag)]
        ring
    rw [hcoeff, one_smul]
  · intro s' _ hs't
    have hnot : ¬(symRep t 0 = symRep s' 0 ∧ symRep t 1 = symRep s' 1) ∧
        ¬(symRep t 1 = symRep s' 0 ∧ symRep t 0 = symRep s' 1) := by
      refine ⟨fun ⟨h0, h1⟩ ↦ hs't ?_, fun ⟨h0, h1⟩ ↦ hs't ?_⟩
      · rw [← ofFn_symRep s', ← ofFn_symRep t]
        congr 1; ext i; fin_cases i <;> simp [h0, h1]
      · rw [← ofFn_symRep s', ← ofFn_symRep t]
        exact Sym.ofFn_eq_ofFn_iff.mpr ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [h0, h1]⟩
    have ht1 : B (symRep t 0) (b.alternatingTuple (symRep s' 0)) *
        B (symRep t 1) (b.alternatingTuple (symRep s' 1)) = 0 := by
      simp only [B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_apply_alternatingTuple]
      by_cases h0 : symRep t 0 = symRep s' 0
      · have h1 : symRep t 1 ≠ symRep s' 1 := fun hc ↦ hnot.1 ⟨h0, hc⟩
        simp [h1]
      · simp [h0]
    have ht2 : B (symRep t 1) (b.alternatingTuple (symRep s' 0)) *
        B (symRep t 0) (b.alternatingTuple (symRep s' 1)) = 0 := by
      simp only [B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_apply_alternatingTuple]
      by_cases h0 : symRep t 1 = symRep s' 0
      · have h1 : symRep t 0 ≠ symRep s' 1 := fun hc ↦ hnot.2 ⟨h0, hc⟩
        simp [h1]
      · simp [h0]
    have hzero : (symProd (B (symRep t 0)) (B (symRep t 1))).val
        (b.alternatingTuple (symRep s' 0)) (b.alternatingTuple (symRep s' 1)) = 0 := by
      rw [symProd_apply, ht1, ht2, add_zero]
    rw [hzero, mul_zero, zero_smul]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

private lemma ofSymPower_toSymPower {I : Type*} [LinearOrder I] [Fintype I]
    [Invertible (2 : R)] (b : Module.Basis I R M) (ω : SymDoubleTwoForm R M) :
    ofSymPower R M (toSymPower R b ω) = ω := by
  classical
  ext u v
  have hex : ∀ (f g : AlternatingMap R M (M [⋀^Fin 2]→ₗ[R] R) (Fin 2)),
      (∀ a c : Set.powersetCard I 2, f (b.alternatingTuple a) (b.alternatingTuple c) =
        g (b.alternatingTuple a) (b.alternatingTuple c)) → f = g := by
    intro f g hfg
    refine b.ext_alternatingTuple_of_eq fun a ↦ ?_
    exact b.ext_alternatingTuple_of_eq fun c ↦ hfg a c
  suffices h : (ofSymPower R M (toSymPower R b ω)).val = ω.val by
    exact congrArg (fun f : DoubleForm R M 2 2 ↦ f u v) h
  refine hex _ _ fun a c ↦ ?_
  let ev : SymDoubleTwoForm R M →ₗ[R] R :=
    { toFun := fun η ↦ η.val (b.alternatingTuple a) (b.alternatingTuple c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlhs : (ofSymPower R M (toSymPower R b ω)).val (b.alternatingTuple a)
      (b.alternatingTuple c) = ev (ofSymPower R M (toSymPower R b ω)) := rfl
  have hrhs : ω.val (b.alternatingTuple a) (b.alternatingTuple c) = ev ω := rfl
  rw [hlhs, hrhs]
  let s₀ : Sym (Set.powersetCard I 2) 2 := Sym.ofFn ![a, c]
  let B := b.alternatingMapBasis 2
  have hto : toSymPower R b ω = ∑ s : Sym (Set.powersetCard I 2) 2,
      (symPairCoeff R (symRep s) *
        ω.val (b.alternatingTuple (symRep s 0)) (b.alternatingTuple (symRep s 1))) •
          B.symmetricPower 2 s := rfl
  rw [hto, map_sum, map_sum]
  rw [Finset.sum_eq_single s₀]
  · have hevS : ∀ s : Sym (Set.powersetCard I 2) 2,
        ev (ofSymPower R M (B.symmetricPower 2 s)) =
          B (symRep s 0) (b.alternatingTuple a) * B (symRep s 1) (b.alternatingTuple c) +
            B (symRep s 1) (b.alternatingTuple a) * B (symRep s 0) (b.alternatingTuple c) := by
      intro s
      rw [Module.Basis.symmetricPower_apply, ← ofFn_symRep s, SymmetricPower.tprodOfSym_ofFn,
        ofFn_symRep, ofSymPower_tprod]
      rfl
    rw [map_smul, map_smul, smul_eq_mul, hevS s₀]
    have heq := symPair_eval_eq_of_ofFn_eq R b (ofFn_symRep s₀) ω
    rw [heq]
    have hprod :
        B (symRep s₀ 0) (b.alternatingTuple a) * B (symRep s₀ 1) (b.alternatingTuple c) +
          B (symRep s₀ 1) (b.alternatingTuple a) * B (symRep s₀ 0) (b.alternatingTuple c) =
        (if a = c then (2 : R) else 1) := by
      simp only [B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_apply_alternatingTuple]
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (ofFn_symRep s₀)
      rcases perm_fin_two_eq σ with rfl | rfl
      · have h0 : symRep s₀ 0 = a := congrFun hσ 0
        have h1 : symRep s₀ 1 = c := congrFun hσ 1
        rw [h0, h1]
        by_cases hac : a = c
        · simp [hac]; norm_num
        · simp [hac, Ne.symm hac]
      · have h0 : symRep s₀ 1 = a := congrFun hσ 0
        have h1 : symRep s₀ 0 = c := congrFun hσ 1
        rw [h0, h1]
        by_cases hac : a = c
        · simp [hac]; norm_num
        · simp [hac, Ne.symm hac]
    rw [hprod]
    by_cases hac : a = c
    · have h01 : (![a, c] : Fin 2 → Set.powersetCard I 2) 0 = ![a, c] 1 := by simp [hac]
      rw [symPairCoeff_of_eq R h01]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hac, ↓reduceIte]
      rw [mul_assoc, mul_comm _ (2 : R), ← mul_assoc, invOf_mul_self, one_mul]
      subst hac
      rfl
    · have h01 : (![a, c] : Fin 2 → Set.powersetCard I 2) 0 ≠ ![a, c] 1 := by simp [hac]
      rw [symPairCoeff_of_ne R h01]
      simp [hac, ev]
  · intro s _ hss₀
    rw [map_smul, map_smul, smul_eq_mul, Module.Basis.symmetricPower_apply, ← ofFn_symRep s,
      SymmetricPower.tprodOfSym_ofFn, ofFn_symRep, ofSymPower_tprod]
    change _ * (B (symRep s 0) (b.alternatingTuple a) * B (symRep s 1) (b.alternatingTuple c) +
        B (symRep s 1) (b.alternatingTuple a) * B (symRep s 0) (b.alternatingTuple c)) = 0
    have hnot : ¬(symRep s 0 = a ∧ symRep s 1 = c) ∧
        ¬(symRep s 1 = a ∧ symRep s 0 = c) := by
      refine ⟨fun ⟨h0, h1⟩ ↦ hss₀ ?_, fun ⟨h0, h1⟩ ↦ hss₀ ?_⟩
      · rw [← ofFn_symRep s]; simp only [s₀]; congr 1; ext i; fin_cases i <;> simp [h0, h1]
      · rw [← ofFn_symRep s]; simp only [s₀]
        exact Sym.ofFn_eq_ofFn_iff.mpr ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [h0, h1]⟩
    have ht1 : B (symRep s 0) (b.alternatingTuple a) *
        B (symRep s 1) (b.alternatingTuple c) = 0 := by
      simp only [B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_apply_alternatingTuple]
      by_cases h0 : symRep s 0 = a
      · have h1 : symRep s 1 ≠ c := fun hc ↦ hnot.1 ⟨h0, hc⟩
        simp [h1]
      · simp [h0]
    have ht2 : B (symRep s 1) (b.alternatingTuple a) *
        B (symRep s 0) (b.alternatingTuple c) = 0 := by
      simp only [B, Module.Basis.alternatingMapBasis_apply,
        Module.Basis.alternatingElem_apply_alternatingTuple]
      by_cases h0 : symRep s 1 = a
      · have h1 : symRep s 0 ≠ c := fun hc ↦ hnot.2 ⟨h0, hc⟩
        simp [h1]
      · simp [h0]
    rw [ht1, ht2, add_zero, mul_zero]
  · intro hs₀
    exact absurd (Finset.mem_univ s₀) hs₀

variable (M) in
/-- When `2` is invertible in `R` and `M` is a finite free `R`-module,
`SymDoubleTwoForm.ofSymPower` is an `R`-linear isomorphism
`Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R) ≃ₗ[R] SymDoubleTwoForm R M`. -/
noncomputable def symPowerEquiv [Invertible (2 : R)] [Module.Free R M] [Module.Finite R M] :
    Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R) ≃ₗ[R] SymDoubleTwoForm R M := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R M
  exact LinearEquiv.ofLinearMap (ofSymPower R M) (toSymPower R b)
    (LinearMap.ext fun ω ↦ ofSymPower_toSymPower R b ω)
    (LinearMap.ext fun x ↦ toSymPower_ofSymPower R b x)

/-- Applying `SymDoubleTwoForm.symPowerEquiv` recovers `SymDoubleTwoForm.ofSymPower`. -/
@[simp, grind =]
theorem symPowerEquiv_apply [Invertible (2 : R)] [Module.Free R M] [Module.Finite R M]
    (x : Sym[R]^2(M [⋀^Fin 2]→ₗ[R] R)) :
    symPowerEquiv R M x = ofSymPower R M x := by
  rw [symPowerEquiv]
  rfl

/-- Over a commutative ring with `2` invertible and a finite free module `M`, `SymDoubleTwoForm R M`
is a free `R`-module. -/
instance instModuleFree [Invertible (2 : R)] [Module.Free R M] [Module.Finite R M] :
    Module.Free R (SymDoubleTwoForm R M) :=
  Module.Free.of_equiv (symPowerEquiv R M)

/-- Over a commutative ring with `2` invertible and a finite free module `M`, `SymDoubleTwoForm R M`
is a finite `R`-module. -/
instance instModuleFinite [Invertible (2 : R)] [Module.Free R M] [Module.Finite R M] :
    Module.Finite R (SymDoubleTwoForm R M) :=
  Module.Finite.equiv (symPowerEquiv R M)

end FiniteFreeEquiv

/-! ### 5. Non-Vacuity, Asymmetry Separation, and Characteristic-2 Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `Fin 2 → ℤ`, the symmetric square `det ⊙ det` is a nonzero element of
`SymDoubleTwoForm ℤ (Fin 2 → ℤ)` evaluating to `2` on the standard basis pair. -/
theorem exists_symProd_ne_zero :
    ∃ ω : SymDoubleTwoForm ℤ (Fin 2 → ℤ),
      ω ≠ 0 ∧ eval4 ω ![(1 : ℤ), 0] ![0, 1] ![1, 0] ![0, 1] = 2 := by
  let α : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ := (Pi.basisFun ℤ (Fin 2)).det
  let u₀ : Fin 2 → ℤ := ![(1 : ℤ), 0]
  let u₁ : Fin 2 → ℤ := ![(0 : ℤ), 1]
  have hdet : α ![u₀, u₁] = 1 := by
    rw [show α = (Pi.basisFun ℤ (Fin 2)).det from rfl, Module.Basis.det_apply,
      Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, u₀, u₁]
  have hval : eval4 (symProd α α) u₀ u₁ u₀ u₁ = 2 := by
    rw [eval4_symProd, hdet]; norm_num
  refine ⟨symProd α α, fun h ↦ ?_, hval⟩
  have he := congrArg (fun ω : SymDoubleTwoForm ℤ (Fin 2 → ℤ) ↦ eval4 ω u₀ u₁ u₀ u₁) h
  rw [hval] at he
  change (2 : ℤ) = 0 at he
  omega

/-- Separation witness: on `Fin 3 → ℤ`, the asymmetric product `dx₀₁ ⊗ dx₁₂` belongs to
`DoubleForm ℤ (Fin 3 → ℤ) 2 2` but not to `SymDoubleTwoForm ℤ (Fin 3 → ℤ)`. -/
theorem exists_notMem_symDoubleTwoForm :
    ∃ ω : DoubleForm ℤ (Fin 3 → ℤ) 2 2, ω ∉ SymDoubleTwoForm ℤ (Fin 3 → ℤ) := by
  let b := Pi.basisFun ℤ (Fin 3)
  let s₁ : Set.powersetCard (Fin 3) 2 :=
    Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![0, 1] (by decide))
  let s₂ : Set.powersetCard (Fin 3) 2 :=
    Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![1, 2] (by decide))
  let α := b.alternatingElem 2 s₁
  let β := b.alternatingElem 2 s₂
  refine ⟨α.smulRight β, fun h ↦ ?_⟩
  have hmem := h (b.alternatingTuple s₁) (b.alternatingTuple s₂)
  have hsne : s₁ ≠ s₂ := by
    intro h'
    have hinj := Set.powersetCard.ofFinEmbEquiv.injective h'
    have h0 := congrArg (fun f : Fin 2 ↪o Fin 3 ↦ f 0) hinj
    simp at h0
  simp only [AlternatingMap.smulRight_apply, α, β] at hmem
  rw [b.alternatingElem_self 2 s₁, b.alternatingElem_ne 2 hsne] at hmem
  simp at hmem

/-- Sharpness witness for characteristic `2`: over `ZMod 2`, `symProd α α = 0` for every `2`-form
`α`, so the diagonal symmetric double `2`-form `(u, v) ↦ α u * α v` on `Fin 2 → ZMod 2` lies in
`SymDoubleTwoForm (ZMod 2) (Fin 2 → ZMod 2)` outside the range of `ofSymPower`. -/
theorem exists_symDoubleTwoForm_zmod_two_not_in_range_ofSymPower :
    ∃ ω : SymDoubleTwoForm (ZMod 2) (Fin 2 → ZMod 2),
      ω ∉ LinearMap.range (ofSymPower (ZMod 2) (Fin 2 → ZMod 2)) := by
  let α : (Fin 2 → ZMod 2) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2 := (Pi.basisFun (ZMod 2) (Fin 2)).det
  let u₀ : Fin 2 → ZMod 2 := ![(1 : ZMod 2), 0]
  let u₁ : Fin 2 → ZMod 2 := ![(0 : ZMod 2), 1]
  let ω : SymDoubleTwoForm (ZMod 2) (Fin 2 → ZMod 2) :=
    ⟨α.smulRight α, fun u v ↦ by simp [mul_comm]⟩
  refine ⟨ω, ?_⟩
  rintro ⟨x, hx⟩
  let ev : SymDoubleTwoForm (ZMod 2) (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun η ↦ eval4 η u₀ u₁ u₀ u₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : (ev.comp (ofSymPower (ZMod 2) (Fin 2 → ZMod 2))) x = 0 := by
    rw [← Submodule.mem_bot (R := ZMod 2)]
    refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
      (ev.comp (ofSymPower (ZMod 2) (Fin 2 → ZMod 2))) ⊥ (fun f ↦ ?_) x
    simp only [LinearMap.comp_apply, ofSymPower_tprod, Submodule.mem_bot]
    change (symProd (f 0) (f 1)).val ![u₀, u₁] ![u₀, u₁] = 0
    rw [symProd_apply]
    have h2 : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact h2 _ _
  have h0 : eval4 ω u₀ u₁ u₀ u₁ = 0 := by
    have h := hker
    simp only [LinearMap.comp_apply, hx] at h
    exact h
  have hdet : α ![u₀, u₁] = 1 := by
    rw [show α = (Pi.basisFun (ZMod 2) (Fin 2)).det from rfl, Module.Basis.det_apply,
      Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, u₀, u₁]
  have h1 : eval4 ω u₀ u₁ u₀ u₁ = 1 := by
    simp [ω, eval4, hdet]
  rw [h1] at h0
  exact one_ne_zero h0

end Witnesses

end SymDoubleTwoForm

end PaperLib

end
