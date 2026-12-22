module

public import PaperLib.GroupTheory.Semigroup.GeneralizedGroup.Defs
public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Products, Rees Matrix Generalized Groups, and Examples

This module develops standard constructions and concrete models of generalized groups:
Cartesian products, isomorphism transfer along `MulEquiv`, the generalized group structure on the
canonical Rees matrix semigroup without zero `Semigroup.ReesMatrix H I Λ p` over a group $H$
(which realizes all completely simple semigroups up to isomorphism), the explicit isomorphism
$G_{(i, g, \lambda)} \simeq^* H$ on every local-identity fiber, the sandwich-matrix factorization
criterion for normality of `Semigroup.ReesMatrix H I Λ p`, and concrete examples distinguishing
ordinary groups, normal generalized groups, and non-normal generalized groups.

## Main declarations

- `PaperLib.Prod.instIsGeneralizedGroup`, `PaperLib.GeneralizedGroup.prod_localId`,
  `PaperLib.GeneralizedGroup.prod_inv`, `PaperLib.GeneralizedGroup.isNormal_prod_iff`: Cartesian
  products of generalized groups and componentwise normality.
- `PaperLib.MulEquiv.isGeneralizedGroup`, `PaperLib.MulEquiv.isGeneralizedGroup_iff`,
  `PaperLib.MulEquiv.isNormal_iff`: invariance of generalized group structure and normality under
  multiplicative equivalences.
- `PaperLib.Semigroup.ReesMatrix.instNontrivialOfRow`,
  `PaperLib.Semigroup.ReesMatrix.instNontrivialOfCol`,
  `PaperLib.Semigroup.ReesMatrix.instIsGeneralizedGroup`,
  `PaperLib.Semigroup.ReesMatrix.localId_mk`, `PaperLib.Semigroup.ReesMatrix.inv_mk`,
  `PaperLib.Semigroup.ReesMatrix.fiberMulEquiv`,
  `PaperLib.Semigroup.ReesMatrix.fiberMulEquiv_apply`,
  `PaperLib.Semigroup.ReesMatrix.coe_fiberMulEquiv_symm_apply`: nontriviality instances,
  generalized group structure, local identities and inverses over a group $H$, and fiber group
  isomorphism with $H$ for `Semigroup.ReesMatrix`.
- `PaperLib.GeneralizedGroup.isNormal_reesMatrix_iff`,
  `PaperLib.GeneralizedGroup.isNormal_reesMatrixGroup_iff`: normality characterization
  $p_{\mu i} = p_{\mu j} p_{\lambda j}^{-1} p_{\lambda i}$ of `Semigroup.ReesMatrix H I Λ p`
  (with legacy `PaperLib.ReesMatrixGroup.*` compatibility aliases).
- `PaperLib.GeneralizedGroup.RectBandBool`, `PaperLib.GeneralizedGroup.isNormal_rectBandBool`,
  `PaperLib.GeneralizedGroup.exists_localId_ne_rectBandBool`,
  `PaperLib.GeneralizedGroup.not_comm_rectBandBool`, `PaperLib.GeneralizedGroup.TwistedIntRees`,
  `PaperLib.GeneralizedGroup.not_isNormal_twistedIntRees`: concrete examples separating ordinary
  groups, normal generalized groups, and non-normal generalized groups.

## References

- D. Rees, *On semi-groups*, Math. Proc. Cambridge Philos. Soc. **36** (1940), 387–400,
  `doi:10.1017/s0305004100017436`.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Vol. I*, Math. Surveys
  **7**, Amer. Math. Soc. (1961), `doi:10.1090/surv/007.1`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford Univ. Press (1995),
  `doi:10.1093/oso/9780198511946.001.0001`.
- M. R. Molaei, *Generalized groups*, Buletinul Institutului Politehnic din Iaşi, Secția I (1999).
* Gheorghe Ivan, *On three generalizations of the group concept: groupoid, generalized group and
  almost groupoid*, arXiv:2510.27652 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib


/-- The Cartesian product of two generalized groups is a generalized group under componentwise
multiplication. -/
instance Prod.instIsGeneralizedGroup {G H : Type*} [Semigroup G] [IsGeneralizedGroup G]
    [Semigroup H] [IsGeneralizedGroup H] : IsGeneralizedGroup (G × H) where
  nonempty' :=
    let ⟨g⟩ := GeneralizedGroup.nonempty G
    let ⟨h⟩ := GeneralizedGroup.nonempty H
    ⟨(g, h)⟩
  existsUnique_id x :=
    ⟨(GeneralizedGroup.localId x.1, GeneralizedGroup.localId x.2),
      ⟨_root_.Prod.ext (GeneralizedGroup.mul_localId x.1)
          (GeneralizedGroup.mul_localId x.2),
        _root_.Prod.ext (GeneralizedGroup.localId_mul x.1)
          (GeneralizedGroup.localId_mul x.2)⟩,
      fun _ ⟨hxe, hex⟩ ↦
        _root_.Prod.ext
          (GeneralizedGroup.localId_unique
            (congrArg _root_.Prod.fst hxe) (congrArg _root_.Prod.fst hex))
          (GeneralizedGroup.localId_unique
            (congrArg _root_.Prod.snd hxe) (congrArg _root_.Prod.snd hex))⟩
  exists_inv x :=
    ⟨(GeneralizedGroup.inv x.1, GeneralizedGroup.inv x.2),
      (GeneralizedGroup.localId x.1, GeneralizedGroup.localId x.2),
      ⟨_root_.Prod.ext (GeneralizedGroup.mul_localId x.1)
          (GeneralizedGroup.mul_localId x.2),
        _root_.Prod.ext (GeneralizedGroup.localId_mul x.1)
          (GeneralizedGroup.localId_mul x.2)⟩,
      _root_.Prod.ext (GeneralizedGroup.mul_inv x.1) (GeneralizedGroup.mul_inv x.2),
      _root_.Prod.ext (GeneralizedGroup.inv_mul x.1) (GeneralizedGroup.inv_mul x.2)⟩

namespace GeneralizedGroup


variable {G H : Type*} [Semigroup G] [IsGeneralizedGroup G] [Semigroup H] [IsGeneralizedGroup H]

/-- The local identity in a product of generalized groups is computed componentwise. -/
@[simp, grind =]
theorem prod_localId (x : G × H) : localId x = (localId x.1, localId x.2) := by
  refine (localId_unique ?_ ?_).symm
  · exact _root_.Prod.ext (mul_localId x.1) (mul_localId x.2)
  · exact _root_.Prod.ext (localId_mul x.1) (localId_mul x.2)

/-- The local inverse in a product of generalized groups is computed componentwise. -/
@[simp, grind =]
theorem prod_inv (x : G × H) : inv x = (inv x.1, inv x.2) := by
  refine (inv_unique ?_ ?_).symm
  · rw [prod_localId]
    exact _root_.Prod.ext (mul_inv x.1) (mul_inv x.2)
  · rw [prod_localId]
    exact _root_.Prod.ext (inv_mul x.1) (inv_mul x.2)

/-- A Cartesian product of generalized groups is normal if and only if each factor is normal. -/
theorem isNormal_prod_iff : IsNormal (G × H) ↔ IsNormal G ∧ IsNormal H := by
  rw [isNormal_iff, isNormal_iff, isNormal_iff]
  refine ⟨fun h ↦ ⟨fun g₁ g₂ ↦ ?_, fun h₁ h₂ ↦ ?_⟩, fun ⟨hG, hH⟩ x y ↦ ?_⟩
  · rcases nonempty H with ⟨h₀⟩
    have hprod := congrArg _root_.Prod.fst (h (g₁, h₀) (g₂, h₀))
    simpa only [_root_.Prod.fst_mul, prod_localId] using hprod
  · rcases nonempty G with ⟨g₀⟩
    have hprod := congrArg _root_.Prod.snd (h (g₀, h₁) (g₀, h₂))
    simpa only [_root_.Prod.snd_mul, prod_localId] using hprod
  · exact _root_.Prod.ext (by simp [hG x.1 y.1]) (by simp [hH x.2 y.2])


end GeneralizedGroup

/-- Transfer an `IsGeneralizedGroup` instance backward along a multiplicative equivalence
`e : G ≃* H`. -/
theorem MulEquiv.isGeneralizedGroup {G H : Type*} [Semigroup G] [Semigroup H]
    [IsGeneralizedGroup H] (e : G ≃* H) : IsGeneralizedGroup G where
  nonempty' :=
    let ⟨h⟩ := GeneralizedGroup.nonempty H
    ⟨e.symm h⟩
  existsUnique_id a := by
    refine ⟨e.symm (GeneralizedGroup.localId (e a)), ⟨?_, ?_⟩, ?_⟩
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, GeneralizedGroup.mul_localId]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, GeneralizedGroup.localId_mul]
    · rintro u ⟨hau, hua⟩
      apply e.injective
      rw [e.apply_symm_apply]
      refine GeneralizedGroup.localId_unique ?_ ?_
      · rw [← map_mul, hau]
      · rw [← map_mul, hua]
  exists_inv a := by
    refine ⟨e.symm (GeneralizedGroup.inv (e a)), e.symm (GeneralizedGroup.localId (e a)),
      ⟨?_, ?_⟩, ?_, ?_⟩
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, GeneralizedGroup.mul_localId]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, GeneralizedGroup.localId_mul]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, GeneralizedGroup.mul_inv]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, GeneralizedGroup.inv_mul]

/-- Multiplicative equivalences preserve the `IsGeneralizedGroup` property. -/
theorem MulEquiv.isGeneralizedGroup_iff {G H : Type*} [Semigroup G] [Semigroup H]
    (e : G ≃* H) : IsGeneralizedGroup G ↔ IsGeneralizedGroup H :=
  ⟨fun _ ↦ MulEquiv.isGeneralizedGroup e.symm, fun _ ↦ MulEquiv.isGeneralizedGroup e⟩

/-- Multiplicative equivalences between generalized groups preserve normality. -/
theorem MulEquiv.isNormal_iff {G H : Type*} [Semigroup G] [IsGeneralizedGroup G]
    [Semigroup H] [IsGeneralizedGroup H] (e : G ≃* H) :
    GeneralizedGroup.IsNormal G ↔ GeneralizedGroup.IsNormal H := by
  rw [GeneralizedGroup.isNormal_iff, GeneralizedGroup.isNormal_iff]
  refine ⟨fun hG x y ↦ ?_, fun hH a b ↦ ?_⟩
  · have hxy := congrArg e (hG (e.symm x) (e.symm y))
    simpa only [map_mul, GeneralizedGroup.map_localId, e.apply_symm_apply] using hxy
  · apply e.injective
    simpa only [map_mul, GeneralizedGroup.map_localId] using hH (e a) (e b)


namespace Semigroup.ReesMatrix

section Nontrivial

variable {H I Λ : Type*} {p : Λ → I → H}

/-- `Semigroup.ReesMatrix H I Λ p` is nontrivial when `I` is nontrivial and `H`, `Λ` are
nonempty. -/
instance instNontrivialOfRow [Nontrivial I] [Nonempty H] [Nonempty Λ] :
    Nontrivial (_root_.Semigroup.ReesMatrix H I Λ p) :=
  let ⟨i, j, hij⟩ := ‹Nontrivial I›.exists_pair_ne
  let ⟨g⟩ := ‹Nonempty H›
  let ⟨l⟩ := ‹Nonempty Λ›
  ⟨⟨i, g, l⟩, ⟨j, g, l⟩, fun h ↦ hij (congrArg _root_.Semigroup.ReesMatrix.row h)⟩

/-- `Semigroup.ReesMatrix H I Λ p` is nontrivial when `Λ` is nontrivial and `H`, `I` are
nonempty. -/
instance instNontrivialOfCol [Nontrivial Λ] [Nonempty H] [Nonempty I] :
    Nontrivial (_root_.Semigroup.ReesMatrix H I Λ p) :=
  let ⟨l, m, hlm⟩ := ‹Nontrivial Λ›.exists_pair_ne
  let ⟨g⟩ := ‹Nonempty H›
  let ⟨i⟩ := ‹Nonempty I›
  ⟨⟨i, g, l⟩, ⟨i, g, m⟩, fun h ↦ hlm (congrArg _root_.Semigroup.ReesMatrix.col h)⟩

end Nontrivial

section

variable {H I Λ : Type*} {p : Λ → I → H} [Group H] [Nonempty I] [Nonempty Λ]

/-- Every Rees matrix semigroup without zero over a group $H$ and nonempty index types
$I, \Lambda$ is a generalized group, with local identity $(i, p_{\lambda i}^{-1}, \lambda)$
and local inverse $(i, p_{\lambda i}^{-1} g^{-1} p_{\lambda i}^{-1}, \lambda)$ for
$(i, g, \lambda)$. -/
instance instIsGeneralizedGroup :
    IsGeneralizedGroup (_root_.Semigroup.ReesMatrix H I Λ p) where
  nonempty' :=
    let ⟨i⟩ := ‹Nonempty I›
    let ⟨l⟩ := ‹Nonempty Λ›
    ⟨⟨i, 1, l⟩⟩
  existsUnique_id x := by
    refine ⟨⟨x.row, (p x.col x.row)⁻¹, x.col⟩, ⟨?_, ?_⟩, ?_⟩
    · ext <;> simp
    · ext <;> simp
    · rintro ⟨j, h, m⟩ ⟨hxe, hex⟩
      have hm : m = x.col := congrArg _root_.Semigroup.ReesMatrix.col hxe
      have hj : j = x.row := congrArg _root_.Semigroup.ReesMatrix.row hex
      subst hm hj
      have hval : x.val * p x.col x.row * h = x.val :=
        congrArg _root_.Semigroup.ReesMatrix.val hxe
      have hph : p x.col x.row * h = 1 :=
        mul_left_cancel (a := x.val) (by simpa only [mul_assoc, mul_one] using hval)
      have hh : h = (p x.col x.row)⁻¹ := eq_inv_of_mul_eq_one_right hph
      ext <;> simp [hh]
  exists_inv x := by
    refine ⟨⟨x.row, (p x.col x.row)⁻¹ * x.val⁻¹ * (p x.col x.row)⁻¹, x.col⟩,
      ⟨x.row, (p x.col x.row)⁻¹, x.col⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp [mul_assoc]
    · ext <;> simp [mul_assoc]

/-- Local identity formula in `Semigroup.ReesMatrix H I Λ p`:
$e(i, g, \lambda) = (i, p_{\lambda i}^{-1}, \lambda)$. -/
@[simp, grind =]
theorem localId_mk (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.localId (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) =
      ⟨i, (p l i)⁻¹, l⟩ := by
  refine (GeneralizedGroup.localId_unique ?_ ?_).symm
  · ext <;> simp
  · ext <;> simp

/-- Local inverse formula in `Semigroup.ReesMatrix H I Λ p`:
$(i, g, \lambda)^{-1} = (i, p_{\lambda i}^{-1} g^{-1} p_{\lambda i}^{-1}, \lambda)$. -/
@[simp, grind =]
theorem inv_mk (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.inv (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) =
      ⟨i, (p l i)⁻¹ * g⁻¹ * (p l i)⁻¹, l⟩ := by
  refine (GeneralizedGroup.inv_unique ?_ ?_).symm
  · ext <;> simp [mul_assoc]
  · ext <;> simp [mul_assoc]

/-- Every local-identity fiber $G_{(i, g, \lambda)}$ of `Semigroup.ReesMatrix H I Λ p` is
multiplicatively isomorphic to the structure group $H$ via $(i, u, \lambda) \mapsto u \cdot p_{l i}$
and $h \mapsto (i, h \cdot p_{l i}^{-1}, \lambda)$. -/
@[expose] noncomputable def fiberMulEquiv (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.Fiber (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) ≃* H where
  toFun x := (x : _root_.Semigroup.ReesMatrix H I Λ p).val * p l i
  invFun h :=
    GeneralizedGroup.Fiber.mk ⟨i, h * (p l i)⁻¹, l⟩ (by simp)
  left_inv x := by
    have hloc : GeneralizedGroup.localId (x : _root_.Semigroup.ReesMatrix H I Λ p) =
        GeneralizedGroup.localId (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) :=
      GeneralizedGroup.Fiber.localId_coe x
    have hx_eq : (x : _root_.Semigroup.ReesMatrix H I Λ p) =
        ⟨(x : _root_.Semigroup.ReesMatrix H I Λ p).row,
          (x : _root_.Semigroup.ReesMatrix H I Λ p).val,
          (x : _root_.Semigroup.ReesMatrix H I Λ p).col⟩ := rfl
    rw [hx_eq, localId_mk, localId_mk] at hloc
    have hrow : (x : _root_.Semigroup.ReesMatrix H I Λ p).row = i :=
      congrArg _root_.Semigroup.ReesMatrix.row hloc
    have hcol : (x : _root_.Semigroup.ReesMatrix H I Λ p).col = l :=
      congrArg _root_.Semigroup.ReesMatrix.col hloc
    apply GeneralizedGroup.Fiber.ext
    ext
    · exact hrow.symm
    · simp
    · exact hcol.symm
  right_inv h := by simp
  map_mul' x y := by
    have hloc : GeneralizedGroup.localId (x : _root_.Semigroup.ReesMatrix H I Λ p) =
        GeneralizedGroup.localId (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) :=
      GeneralizedGroup.Fiber.localId_coe x
    have hx_eq : (x : _root_.Semigroup.ReesMatrix H I Λ p) =
        ⟨(x : _root_.Semigroup.ReesMatrix H I Λ p).row,
          (x : _root_.Semigroup.ReesMatrix H I Λ p).val,
          (x : _root_.Semigroup.ReesMatrix H I Λ p).col⟩ := rfl
    rw [hx_eq, localId_mk, localId_mk] at hloc
    have hxcol : (x : _root_.Semigroup.ReesMatrix H I Λ p).col = l :=
      congrArg _root_.Semigroup.ReesMatrix.col hloc
    have hy_loc : GeneralizedGroup.localId (y : _root_.Semigroup.ReesMatrix H I Λ p) =
        GeneralizedGroup.localId (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) :=
      GeneralizedGroup.Fiber.localId_coe y
    have hy_eq : (y : _root_.Semigroup.ReesMatrix H I Λ p) =
        ⟨(y : _root_.Semigroup.ReesMatrix H I Λ p).row,
          (y : _root_.Semigroup.ReesMatrix H I Λ p).val,
          (y : _root_.Semigroup.ReesMatrix H I Λ p).col⟩ := rfl
    rw [hy_eq, localId_mk, localId_mk] at hy_loc
    have hyrow : (y : _root_.Semigroup.ReesMatrix H I Λ p).row = i :=
      congrArg _root_.Semigroup.ReesMatrix.row hy_loc
    simp [GeneralizedGroup.Fiber.coe_mul, hxcol, hyrow, mul_assoc]

@[simp, grind =]
theorem fiberMulEquiv_apply (i : I) (g : H) (l : Λ)
    (x : GeneralizedGroup.Fiber (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p)) :
    fiberMulEquiv i g l x = (x : _root_.Semigroup.ReesMatrix H I Λ p).val * p l i :=
  rfl

@[simp, grind =]
theorem coe_fiberMulEquiv_symm_apply (i : I) (g : H) (l : Λ) (h : H) :
    (((fiberMulEquiv i g l).symm h :
      GeneralizedGroup.Fiber (⟨i, g, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p)) :
      _root_.Semigroup.ReesMatrix H I Λ p) = ⟨i, h * (p l i)⁻¹, l⟩ :=
  rfl

end

end Semigroup.ReesMatrix

/-- Legacy alias for `Semigroup.ReesMatrix`. -/
abbrev ReesMatrixGroup (H I Λ : Type*) (p : Λ → I → H) : Type _ :=
  _root_.Semigroup.ReesMatrix H I Λ p

namespace ReesMatrixGroup

/-- Constructor alias for `Semigroup.ReesMatrix.mk`. -/
abbrev mk {H I Λ : Type*} {p : Λ → I → H} (row : I) (val : H) (col : Λ) :
    ReesMatrixGroup H I Λ p :=
  _root_.Semigroup.ReesMatrix.mk row val col

/-- The row index in $I$. -/
abbrev row {H I Λ : Type*} {p : Λ → I → H} : ReesMatrixGroup H I Λ p → I :=
  _root_.Semigroup.ReesMatrix.row

/-- The central entry in $H$. -/
abbrev val {H I Λ : Type*} {p : Λ → I → H} : ReesMatrixGroup H I Λ p → H :=
  _root_.Semigroup.ReesMatrix.val

/-- The column index in $\Lambda$. -/
abbrev col {H I Λ : Type*} {p : Λ → I → H} : ReesMatrixGroup H I Λ p → Λ :=
  _root_.Semigroup.ReesMatrix.col

/-- Extensionality for `ReesMatrixGroup H I Λ p`. -/
theorem ext {H I Λ : Type*} {p : Λ → I → H} {x y : ReesMatrixGroup H I Λ p} :
    row x = row y → val x = val y → col x = col y → x = y :=
  _root_.Semigroup.ReesMatrix.ext

/-- Extensionality characterization for `ReesMatrixGroup H I Λ p`. -/
theorem ext_iff {H I Λ : Type*} {p : Λ → I → H} {x y : ReesMatrixGroup H I Λ p} :
    x = y ↔ row x = row y ∧ val x = val y ∧ col x = col y :=
  _root_.Semigroup.ReesMatrix.ext_iff

/-- `ReesMatrixGroup H I Λ p` is nontrivial when `I` is nontrivial and `H`, `Λ` are nonempty. -/
theorem instNontrivialOfRow {H I Λ : Type*} {p : Λ → I → H}
    [Nontrivial I] [Nonempty H] [Nonempty Λ] : Nontrivial (ReesMatrixGroup H I Λ p) :=
  PaperLib.Semigroup.ReesMatrix.instNontrivialOfRow

/-- `ReesMatrixGroup H I Λ p` is nontrivial when `H` is nontrivial and `I`, `Λ` are nonempty. -/
theorem instNontrivialOfVal {H I Λ : Type*} {p : Λ → I → H}
    [Nontrivial H] [Nonempty I] [Nonempty Λ] : Nontrivial (ReesMatrixGroup H I Λ p) :=
  _root_.Semigroup.ReesMatrix.instNontrivialVal

/-- `ReesMatrixGroup H I Λ p` is nontrivial when `Λ` is nontrivial and `H`, `I` are nonempty. -/
theorem instNontrivialOfCol {H I Λ : Type*} {p : Λ → I → H}
    [Nontrivial Λ] [Nonempty H] [Nonempty I] : Nontrivial (ReesMatrixGroup H I Λ p) :=
  PaperLib.Semigroup.ReesMatrix.instNontrivialOfCol

/-- Semigroup structure on `ReesMatrixGroup H I Λ p` given by sandwich multiplication
$(i, g, \lambda) \cdot (j, h, \mu) = (i, g \cdot p_{\lambda j} \cdot h, \mu)$. -/
abbrev instSemigroup {H I Λ : Type*} {p : Λ → I → H} [Semigroup H] :
    Semigroup (ReesMatrixGroup H I Λ p) :=
  _root_.Semigroup.ReesMatrix.instSemigroup

/-- Definitional multiplication formula for `ReesMatrixGroup H I Λ p`. -/
theorem mul_def {H I Λ : Type*} {p : Λ → I → H} [Semigroup H]
    (x y : ReesMatrixGroup H I Λ p) :
    x * y = mk (row x) (val x * p (col x) (row y) * val y) (col y) :=
  rfl

/-- Row projection of a product in `ReesMatrixGroup H I Λ p`. -/
theorem mul_row {H I Λ : Type*} {p : Λ → I → H} [Semigroup H]
    (x y : ReesMatrixGroup H I Λ p) : row (x * y) = row x :=
  rfl

/-- Central entry of a product in `ReesMatrixGroup H I Λ p`. -/
theorem mul_val {H I Λ : Type*} {p : Λ → I → H} [Semigroup H]
    (x y : ReesMatrixGroup H I Λ p) :
    val (x * y) = val x * p (col x) (row y) * val y :=
  rfl

/-- Column projection of a product in `ReesMatrixGroup H I Λ p`. -/
theorem mul_col {H I Λ : Type*} {p : Λ → I → H} [Semigroup H]
    (x y : ReesMatrixGroup H I Λ p) : col (x * y) = col y :=
  rfl

/-- Multiplication of explicit triples in `ReesMatrixGroup H I Λ p`. -/
theorem mk_mul_mk {H I Λ : Type*} {p : Λ → I → H} [Semigroup H]
    (i j : I) (g h : H) (l m : Λ) :
    (mk i g l : ReesMatrixGroup H I Λ p) * mk j h m = mk i (g * p l j * h) m :=
  rfl

section

variable {H I Λ : Type*} {p : Λ → I → H} [Group H] [Nonempty I] [Nonempty Λ]

/-- Every Rees matrix semigroup without zero over a group $H$ and nonempty index types
$I, \Lambda$ is a generalized group. -/
theorem instIsGeneralizedGroup : IsGeneralizedGroup (ReesMatrixGroup H I Λ p) :=
  PaperLib.Semigroup.ReesMatrix.instIsGeneralizedGroup

/-- Local identity formula in `ReesMatrixGroup H I Λ p`:
$e(i, g, \lambda) = (i, p_{\lambda i}^{-1}, \lambda)$. -/
theorem localId_mk (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.localId (mk i g l : ReesMatrixGroup H I Λ p) = mk i (p l i)⁻¹ l :=
  PaperLib.Semigroup.ReesMatrix.localId_mk i g l

/-- Local inverse formula in `ReesMatrixGroup H I Λ p`:
$(i, g, \lambda)^{-1} = (i, p_{\lambda i}^{-1} g^{-1} p_{\lambda i}^{-1}, \lambda)$. -/
theorem inv_mk (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.inv (mk i g l : ReesMatrixGroup H I Λ p) =
      mk i ((p l i)⁻¹ * g⁻¹ * (p l i)⁻¹) l :=
  PaperLib.Semigroup.ReesMatrix.inv_mk i g l

/-- Every local-identity fiber $G_{(i, g, \lambda)}$ of `ReesMatrixGroup H I Λ p` is
multiplicatively isomorphic to the structure group $H$ via $(i, u, \lambda) \mapsto u \cdot p_{l i}$
and $h \mapsto (i, h \cdot p_{l i}^{-1}, \lambda)$. -/
noncomputable abbrev fiberMulEquiv (i : I) (g : H) (l : Λ) :
    GeneralizedGroup.Fiber (mk i g l : ReesMatrixGroup H I Λ p) ≃* H :=
  PaperLib.Semigroup.ReesMatrix.fiberMulEquiv i g l

/-- Forward evaluation of `ReesMatrixGroup.fiberMulEquiv`. -/
theorem fiberMulEquiv_apply (i : I) (g : H) (l : Λ)
    (x : GeneralizedGroup.Fiber (mk i g l : ReesMatrixGroup H I Λ p)) :
    fiberMulEquiv i g l x = val (x : ReesMatrixGroup H I Λ p) * p l i :=
  rfl

/-- Inverse evaluation of `ReesMatrixGroup.fiberMulEquiv`. -/
theorem coe_fiberMulEquiv_symm_apply (i : I) (g : H) (l : Λ) (h : H) :
    (((fiberMulEquiv i g l).symm h :
      GeneralizedGroup.Fiber (mk i g l : ReesMatrixGroup H I Λ p)) :
      ReesMatrixGroup H I Λ p) = mk i (h * (p l i)⁻¹) l :=
  rfl

end

end ReesMatrixGroup

namespace GeneralizedGroup

/-- Sandwich-matrix criterion for normality of a Rees matrix generalized group:
`Semigroup.ReesMatrix H I Λ p` is normal if and only if
$p_{\mu i} = p_{\mu j} \cdot p_{\lambda j}^{-1} \cdot p_{\lambda i}$ for all
$i, j \in I$ and $\lambda, \mu \in \Lambda$ (i.e. $e(x)$ forms a rectangular band of
idempotents). -/
theorem isNormal_reesMatrix_iff {H I Λ : Type*} {p : Λ → I → H} [Group H]
    [Nonempty I] [Nonempty Λ] :
    IsNormal (_root_.Semigroup.ReesMatrix H I Λ p) ↔
      ∀ i j l m, p m i = p m j * (p l j)⁻¹ * p l i := by
  rw [isNormal_iff]
  refine ⟨fun hN i j l m ↦ ?_, fun hp a b ↦ ?_⟩
  · have h := congrArg _root_.Semigroup.ReesMatrix.val
      (hN (⟨i, 1, l⟩ : _root_.Semigroup.ReesMatrix H I Λ p) ⟨j, 1, m⟩)
    simp only [_root_.Semigroup.ReesMatrix.mk_mul_mk,
      PaperLib.Semigroup.ReesMatrix.localId_mk] at h
    have hinv := congrArg Inv.inv h
    simpa only [mul_inv_rev, _root_.inv_inv, ← mul_assoc] using hinv
  · rcases a with ⟨i, g, l⟩
    rcases b with ⟨j, h, m⟩
    ext
    · simp
    · simp only [_root_.Semigroup.ReesMatrix.mk_mul_mk,
        PaperLib.Semigroup.ReesMatrix.localId_mk, hp i j l m,
        mul_inv_rev, _root_.inv_inv, mul_assoc]
    · simp

/-- Sandwich-matrix criterion for normality of `ReesMatrixGroup H I Λ p`. -/
theorem isNormal_reesMatrixGroup_iff {H I Λ : Type*} {p : Λ → I → H} [Group H]
    [Nonempty I] [Nonempty Λ] :
    IsNormal (ReesMatrixGroup H I Λ p) ↔ ∀ i j l m, p m i = p m j * (p l j)⁻¹ * p l i :=
  isNormal_reesMatrix_iff

/-- The $2 \times 2$ rectangular band `Semigroup.ReesMatrix Unit Bool Bool (fun _ _ ↦ ())`,
providing a canonical nontrivial normal generalized group that is neither commutative nor an
ordinary group. -/
abbrev RectBandBool : Type :=
  _root_.Semigroup.ReesMatrix Unit Bool Bool (fun _ _ ↦ ())

/-- `RectBandBool` is a normal generalized group. -/
theorem isNormal_rectBandBool : IsNormal RectBandBool :=
  isNormal_reesMatrix_iff.mpr fun _ _ _ _ ↦ rfl

/-- `RectBandBool` has distinct local identities, hence does not arise from an ordinary group. -/
theorem exists_localId_ne_rectBandBool : ∃ a b : RectBandBool, localId a ≠ localId b := by
  refine ⟨⟨false, (), false⟩, ⟨true, (), false⟩, ?_⟩
  rw [PaperLib.Semigroup.ReesMatrix.localId_mk, PaperLib.Semigroup.ReesMatrix.localId_mk]
  intro h
  exact Bool.false_ne_true (congrArg _root_.Semigroup.ReesMatrix.row h)

/-- `RectBandBool` is noncommutative. -/
theorem not_comm_rectBandBool : ¬ ∀ a b : RectBandBool, a * b = b * a := by
  intro hcomm
  have h := congrArg _root_.Semigroup.ReesMatrix.row
    (hcomm ⟨false, (), false⟩ ⟨true, (), false⟩)
  exact Bool.false_ne_true h

/-- Sandwich matrix $p : \mathrm{Bool} \to \mathrm{Bool} \to \mathrm{Multiplicative}\,\mathbb{Z}$
sending $(\mathrm{true}, \mathrm{true})$ to $\mathrm{ofAdd}(1)$ and all other pairs to $1$. -/
@[expose] def twistedIntSandwich (l i : Bool) : Multiplicative ℤ :=
  if l && i then Multiplicative.ofAdd 1 else 1

/-- The Rees matrix generalized group over `Multiplicative ℤ` with sandwich matrix
`twistedIntSandwich`, providing a canonical nontrivial generalized group that is not normal. -/
abbrev TwistedIntRees : Type :=
  _root_.Semigroup.ReesMatrix (Multiplicative ℤ) Bool Bool twistedIntSandwich

/-- `TwistedIntRees` is not a normal generalized group. -/
theorem not_isNormal_twistedIntRees : ¬ IsNormal TwistedIntRees := by
  rw [isNormal_reesMatrix_iff]
  intro hp
  have h := hp false true true false
  have hadd := congrArg Multiplicative.toAdd h
  change (0 : ℤ) = 0 + -1 + 0 at hadd
  omega

end GeneralizedGroup


end PaperLib
