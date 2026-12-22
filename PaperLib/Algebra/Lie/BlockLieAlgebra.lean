module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.Basic
public import PaperLib.Algebra.Lie.QuasiDerivation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Block Lie Algebras, Lie Criterion, and Center/Derived Structure

This module develops the general theory of Block Lie algebras $L(A, g, f)$ over a commutative
ring $F$ associated to an abelian group $(A, +)$, an additive map $g : A \to F$, and a biadditive
map $f : A \times A \to F$, with bracket

$$[u_a, u_b] = (f(a, b) + g(a - b)) u_{a + b},$$

proved under standard Lean axioms:

1. **Non-degeneracy, Block bracket, and Lie criterion**: `LieAlgebra.BlockLie.IsNondegenerate`,
   torsion-freeness and infinitude of $A$ in characteristic zero
   (`LieAlgebra.BlockLie.IsNondegenerate.isAddTorsionFree`,
   `LieAlgebra.BlockLie.IsNondegenerate.infinite`), the bilinear bracket
   `LieAlgebra.BlockLie.blockBracket`, and Block's Lie bracket criterion
   (`LieAlgebra.BlockLie.isLieBracket_blockBracket_iff`,
   `LieAlgebra.BlockLie.isLieBracket_blockBracket_iff_of_skew`).
2. **Canonical Lie algebra carrier**: `LieAlgebra.BlockLie`, its `LieAlgebra F` instance,
   canonical basis `{u a | a : A}` (`LieAlgebra.BlockLie.basis`, `LieAlgebra.BlockLie.u`),
   defining bracket `LieAlgebra.BlockLie.lie_u_u`, and non-abelianity
   (`LieAlgebra.BlockLie.not_isLieAbelian`).
3. **Concrete Block algebras $\mathcal{B}(q)$**: `LieAlgebra.BlockLie.blockG`,
   `LieAlgebra.BlockLie.blockF`, `LieAlgebra.BlockLie.blockH`, the commutative-ring Jacobi identity
   `LieAlgebra.BlockLie.blockBracket_jacobi_blockG_blockF`, and `LieAlgebra.BlockLie.BAlg` on
   $\mathbb{Z} \times \mathbb{Z}$.
4. **Center, $\mathrm{Ann}^Q$, and derived ideal**: coordinate span membership
   (`LieAlgebra.BlockLie.mem_span_u_iff`), characterization of the center $Z(L)$
   (`LieAlgebra.BlockLie.center_toSubmodule_eq_of_g_eq_zero`,
   `LieAlgebra.BlockLie.center_toSubmodule_eq_of_g_ne_zero`), characterization of the derived
   ideal $[L, L]$ (`LieAlgebra.BlockLie.derivedSeries_one_toSubmodule_eq_of_g_eq_zero`,
   `LieAlgebra.BlockLie.derivedSeries_one_toSubmodule_eq_of_g_ne_zero`), and the characteristic-zero
   specializations on $\mathcal{B}(q)$ (`LieAlgebra.BlockLie.BAlg.coord_eq_zero_of_mem_center`,
   `LieAlgebra.BlockLie.BAlg.center_eq_span_of_int`,
   `LieAlgebra.BlockLie.BAlg.center_eq_bot_of_not_int`,
   `LieAlgebra.BlockLie.BAlg.annQ_eq_bot_of_not_int`,
   `LieAlgebra.BlockLie.BAlg.exists_lie_eq_u_of_ne`).

## References

* Ivan Kaygorodov, Mykola Khrypchenko, *Transposed Poisson structures on generalized Witt
  algebras and Block Lie algebras*, arXiv:2302.00403 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

namespace BlockLie

/-! ### 1. Non-degeneracy, Block bracket, and Lie criterion -/

section Nondegenerate
variable {F A : Type*} [AddCommMonoid F] [AddZeroClass A]

/-- A biadditive map `f : A →+ A →+ F` is non-degenerate if its left kernel is `{0}`. -/
@[expose] def IsNondegenerate (f : A →+ A →+ F) : Prop :=
  ∀ a : A, (∀ b : A, f a b = 0) ↔ a = 0

/-- Definitional unfolding of `LieAlgebra.BlockLie.IsNondegenerate`. -/
theorem isNondegenerate_def (f : A →+ A →+ F) :
    IsNondegenerate f = ∀ a : A, (∀ b : A, f a b = 0) ↔ a = 0 := rfl

/-- Characterization of `LieAlgebra.BlockLie.IsNondegenerate`. -/
@[grind =] theorem isNondegenerate_iff {f : A →+ A →+ F} :
    IsNondegenerate f ↔ ∀ a : A, (∀ b : A, f a b = 0) ↔ a = 0 := Iff.rfl

/-- For a non-degenerate `f` and nonzero `a`, there exists `b` with `f a b ≠ 0`. -/
theorem IsNondegenerate.exists_apply_ne_zero {f : A →+ A →+ F} (hf : IsNondegenerate f)
    {a : A} (ha : a ≠ 0) : ∃ b : A, f a b ≠ 0 := by
  by_contra! h; exact ha ((hf a).mp h)

/-- For a non-degenerate `f` and nonzero `a`, the additive map `f a : A →+ F` is nonzero. -/
theorem IsNondegenerate.apply_ne_zero {f : A →+ A →+ F} (hf : IsNondegenerate f)
    {a : A} (ha : a ≠ 0) : f a ≠ 0 := by
  intro h; obtain ⟨b, hb⟩ := hf.exists_apply_ne_zero ha; exact hb (DFunLike.congr_fun h b)
end Nondegenerate

section TorsionFree
/-- A biadditive map satisfies `f a b = -f b a` whenever `∀ c, f c c = 0`. -/
theorem apply_comm_neg_of_apply_self {F A : Type*} [AddCommGroup F] [AddMonoid A]
    {f : A →+ A →+ F} (hf : ∀ c : A, f c c = 0) (a b : A) : f a b = -f b a := by
  have h := hf (a + b)
  simp only [map_add, AddMonoidHom.add_apply, hf a, hf b, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- If `f` is non-degenerate over a characteristic-zero domain `F`, then `A` is torsion-free. -/
theorem IsNondegenerate.isAddTorsionFree {F A : Type*} [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup A] {f : A →+ A →+ F} (hf : IsNondegenerate f) : IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ h := by
    have hsub : n • (a - b) = 0 := by rw [smul_sub, h, sub_self]
    have ha : a - b = 0 := (hf (a - b)).mp fun c ↦ by
      have hc : f (n • (a - b)) c = 0 := by rw [hsub, map_zero, AddMonoidHom.zero_apply]
      rw [map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul, mul_eq_zero] at hc
      exact hc.resolve_left (Nat.cast_ne_zero.mpr hn)
    exact sub_eq_zero.mp ha

/-- If `A` is nontrivial and admits a non-degenerate `f` over a characteristic-zero domain `F`,
then `A` is infinite. -/
theorem IsNondegenerate.infinite {F A : Type*} [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup A] [Nontrivial A] {f : A →+ A →+ F} (hf : IsNondegenerate f) : Infinite A :=
  let _ : IsAddTorsionFree A := hf.isAddTorsionFree
  let ⟨_, ha⟩ := exists_ne (0 : A)
  Infinite.of_injective _ (IsAddTorsionFree.nsmul_left_injective ha)
end TorsionFree

section BlockBracket
variable {F A : Type*} [CommRing F] [AddCommGroup A]

/-- The Block bilinear bracket on `AddMonoidAlgebra F A` determined by `g` and `f`. -/
@[expose] noncomputable def blockBracket (g : A →+ F) (f : A →+ A →+ F) :
    AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A →ₗ[F] AddMonoidAlgebra F A :=
  (AddMonoidAlgebra.basis A F).constr F fun a ↦
    (AddMonoidAlgebra.basis A F).constr F fun b ↦
      (f a b + g (a - b)) • AddMonoidAlgebra.single (a + b) 1

/-- Definitional unfolding of `LieAlgebra.BlockLie.blockBracket`. -/
theorem blockBracket_def (g : A →+ F) (f : A →+ A →+ F) :
    blockBracket g f =
      (AddMonoidAlgebra.basis A F).constr F fun a ↦
        (AddMonoidAlgebra.basis A F).constr F fun b ↦
          (f a b + g (a - b)) • AddMonoidAlgebra.single (a + b) 1 := rfl

/-- Evaluation of `LieAlgebra.BlockLie.blockBracket` on `single a 1` and `single b 1`. -/
@[simp, grind =] theorem blockBracket_single_single (g : A →+ F) (f : A →+ A →+ F) (a b : A) :
    blockBracket g f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) =
      (f a b + g (a - b)) • AddMonoidAlgebra.single (a + b) 1 := by
  rw [blockBracket_def, ← AddMonoidAlgebra.basis_apply (R := A) F a,
    Module.Basis.constr_basis, ← AddMonoidAlgebra.basis_apply (R := A) F b,
    Module.Basis.constr_basis]

private lemma single_eq_smul_one (a : A) (r : F) :
    AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : F) := by
  simp [AddMonoidAlgebra.smul_single]

/-- When `∀ a, f a a = 0`, `LieAlgebra.BlockLie.blockBracket g f` is skew-symmetric. -/
theorem blockBracket_skew (g : A →+ F) {f : A →+ A →+ F} (hf : ∀ a : A, f a a = 0)
    (x y : AddMonoidAlgebra F A) : blockBracket g f x y = -blockBracket g f y x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂, neg_add]
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂, neg_add]
    | single b s =>
      rw [single_eq_smul_one a r, single_eq_smul_one b s]
      simp only [map_smul, LinearMap.smul_apply, blockBracket_single_single, smul_smul]
      rw [add_comm b a, apply_comm_neg_of_apply_self hf b a, map_sub g b a, map_sub g a b,
        ← neg_smul]
      congr 1; ring

/-- When `∀ a, f a a = 0`, `LieAlgebra.BlockLie.blockBracket g f` is alternating. -/
theorem blockBracket_self (g : A →+ F) {f : A →+ A →+ F} (hf : ∀ a : A, f a a = 0)
    (x : AddMonoidAlgebra F A) : blockBracket g f x x = 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero]
    rw [blockBracket_skew g hf x₂ x₁, neg_add_cancel]
  | single a r =>
    rw [single_eq_smul_one a r]
    simp only [map_smul, LinearMap.smul_apply, blockBracket_single_single, hf a, sub_self,
      map_zero, add_zero, zero_smul, smul_zero]

private lemma blockBracket_jacobi_single (g : A →+ F) {f : A →+ A →+ F}
    (hf : ∀ a : A, f a a = 0) (a b c : A) :
    blockBracket g f (AddMonoidAlgebra.single a 1)
        (blockBracket g f (AddMonoidAlgebra.single b 1) (AddMonoidAlgebra.single c 1)) +
      blockBracket g f (AddMonoidAlgebra.single b 1)
        (blockBracket g f (AddMonoidAlgebra.single c 1) (AddMonoidAlgebra.single a 1)) +
      blockBracket g f (AddMonoidAlgebra.single c 1)
        (blockBracket g f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1)) =
      -(g a * f b c + g b * f c a + g c * f a b) •
        AddMonoidAlgebra.single (a + b + c) 1 := by
  simp only [blockBracket_single_single, map_smul, smul_smul]
  have habc : a + (b + c) = a + b + c ∧ b + (c + a) = a + b + c ∧ c + (a + b) = a + b + c :=
    ⟨by abel, by abel, by abel⟩
  rw [habc.1, habc.2.1, habc.2.2, ← add_smul, ← add_smul]; congr 1
  simp only [map_add, map_sub]
  rw [apply_comm_neg_of_apply_self hf a c, apply_comm_neg_of_apply_self hf b a,
    apply_comm_neg_of_apply_self hf c b]
  ring

private lemma jacobi_add_combine {M : Type*} [AddCommGroup M]
    {a₁ a₂ b₁ b₂ c₁ c₂ : M} (h1 : a₁ + b₁ + c₁ = 0) (h2 : a₂ + b₂ + c₂ = 0) :
    (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) = 0 := by
  calc (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) = (a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

private lemma blockBracket_jacobi_of_single {F A : Type*} [CommRing F] [AddCommGroup A]
    (g : A →+ F) (f : A →+ A →+ F)
    (hsingle : ∀ a b c : A,
      blockBracket g f (AddMonoidAlgebra.single a 1)
          (blockBracket g f (AddMonoidAlgebra.single b 1) (AddMonoidAlgebra.single c 1)) +
        blockBracket g f (AddMonoidAlgebra.single b 1)
          (blockBracket g f (AddMonoidAlgebra.single c 1) (AddMonoidAlgebra.single a 1)) +
        blockBracket g f (AddMonoidAlgebra.single c 1)
          (blockBracket g f (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1)) = 0)
    (x y z : AddMonoidAlgebra F A) :
    blockBracket g f x (blockBracket g f y z) +
      blockBracket g f y (blockBracket g f z x) +
      blockBracket g f z (blockBracket g f x y) = 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply]; exact jacobi_add_combine hx₁ hx₂
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply]; exact jacobi_add_combine hy₁ hy₂
    | single b s =>
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, LinearMap.add_apply]; exact jacobi_add_combine hz₁ hz₂
      | single c t =>
        rw [single_eq_smul_one a r, single_eq_smul_one b s, single_eq_smul_one c t]
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        have h123 : t * s * r = r * s * t ∧ r * t * s = r * s * t ∧ s * r * t = r * s * t :=
          ⟨by ring, by ring, by ring⟩
        rw [h123.1, h123.2.1, h123.2.2, ← smul_add, ← smul_add, hsingle a b c, smul_zero]

/-- When `∀ a, f a a = 0` and either `g = 0` or `f a b = g a * h b - g b * h a`,
`LieAlgebra.BlockLie.blockBracket g f` satisfies the cyclic Jacobi identity. -/
theorem blockBracket_jacobi_of_cond (g : A →+ F) {f : A →+ A →+ F} (hf : ∀ a : A, f a a = 0)
    (hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a)
    (x y z : AddMonoidAlgebra F A) :
    blockBracket g f x (blockBracket g f y z) +
      blockBracket g f y (blockBracket g f z x) +
      blockBracket g f z (blockBracket g f x y) = 0 := by
  refine blockBracket_jacobi_of_single g f (fun a b c ↦ ?_) x y z
  rw [blockBracket_jacobi_single g hf a b c]
  rcases hgf with rfl | ⟨h, hh⟩
  · simp
  · rw [hh b c, hh c a, hh a b]
    have hcoef : -(g a * (g b * h c - g c * h b) + g b * (g c * h a - g a * h c) +
        g c * (g a * h b - g b * h a)) = 0 := by ring
    rw [hcoef, zero_smul]
end BlockBracket

section LieCriterion
/-- Block's criterion: over a field `F`, for an alternating biadditive `f`,
`LieAlgebra.BlockLie.blockBracket g f` is a Lie bracket iff `g = 0` or `f = g ∧ h`. -/
theorem isLieBracket_blockBracket_iff {F A : Type*} [Field F] [AddCommGroup A]
    (g : A →+ F) {f : A →+ A →+ F} (hf : ∀ a : A, f a a = 0) :
    ((∀ x : AddMonoidAlgebra F A, blockBracket g f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        blockBracket g f x (blockBracket g f y z) +
          blockBracket g f y (blockBracket g f z x) +
          blockBracket g f z (blockBracket g f x y) = 0)) ↔
      (g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a) := by
  classical
  refine ⟨fun ⟨_, hJ⟩ ↦ ?_, fun hgf ↦ ⟨blockBracket_self g hf,
    blockBracket_jacobi_of_cond g hf hgf⟩⟩
  by_cases hg : g = 0
  · exact Or.inl hg
  · right
    obtain ⟨c, hc⟩ : ∃ c : A, g c ≠ 0 := by by_contra! h0; exact hg (DFunLike.ext _ _ h0)
    refine ⟨AddMonoidHom.comp (AddMonoidHom.mulLeft (g c)⁻¹) (f c), fun a b ↦ ?_⟩
    have hj := congrArg (fun x : AddMonoidAlgebra F A ↦ x.coeff (a + b + c))
      (hJ (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single b 1) (AddMonoidAlgebra.single c 1))
    rw [blockBracket_jacobi_single g hf a b c] at hj
    simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hj
    have hsum : g a * -f c b + g b * f c a + g c * f a b = 0 := by
      rw [← apply_comm_neg_of_apply_self hf b c]; exact neg_eq_zero.mp hj
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [← sub_eq_zero]
    calc f a b - (g a * ((g c)⁻¹ * f c b) - g b * ((g c)⁻¹ * f c a))
        = (g c)⁻¹ * (g c * f a b) - g a * ((g c)⁻¹ * f c b) + g b * ((g c)⁻¹ * f c a) := by
          have hgc : (g c)⁻¹ * (g c * f a b) = f a b := by
            rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
          rw [hgc]; ring
      _ = (g c)⁻¹ * (g a * -f c b + g b * f c a + g c * f a b) := by ring
      _ = 0 := by rw [hsum, mul_zero]

/-- Block's criterion for anti-symmetric biadditive maps over a field `F` with `2 ≠ 0`. -/
theorem isLieBracket_blockBracket_iff_of_skew {F A : Type*} [Field F] [AddCommGroup A]
    (h2 : (2 : F) ≠ 0) (g : A →+ F) {f : A →+ A →+ F}
    (hf : ∀ a b : A, f a b = -f b a) :
    ((∀ x : AddMonoidAlgebra F A, blockBracket g f x x = 0) ∧
      (∀ x y z : AddMonoidAlgebra F A,
        blockBracket g f x (blockBracket g f y z) +
          blockBracket g f y (blockBracket g f z x) +
          blockBracket g f z (blockBracket g f x y) = 0)) ↔
      (g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a) := by
  have hfself : ∀ a : A, f a a = 0 := fun a ↦ by
    have htwo : (2 : F) * f a a = 0 := by
      calc (2 : F) * f a a = f a a + f a a := two_mul _
        _ = f a a + -f a a := by rw [← hf a a]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left h2
  exact isLieBracket_blockBracket_iff g hfself
end LieCriterion

end BlockLie

/-! ### 2. Canonical Block Lie Algebra Carrier `L(A, g, f)` -/

/-- The Block Lie algebra `L(A, g, f)` over `F` associated to `(A, g, f)`. -/
@[ext]
structure BlockLie {F A : Type*} [CommRing F] [AddCommGroup A]
    (g : A →+ F) (f : A →+ A →+ F) (hf : ∀ a : A, f a a = 0)
    (hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a) where
  /-- Underlying element of `AddMonoidAlgebra F A`. -/
  toAlg : AddMonoidAlgebra F A

namespace BlockLie

section Carrier
variable {F A : Type*} [CommRing F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- Construct an element of `BlockLie g f hf hgf` from `AddMonoidAlgebra F A`. -/
@[expose] def ofAlg (x : AddMonoidAlgebra F A) : BlockLie g f hf hgf := ⟨x⟩

@[simp, grind =] theorem toAlg_ofAlg (x : AddMonoidAlgebra F A) :
    (ofAlg (g := g) (f := f) (hf := hf) (hgf := hgf) x).toAlg = x := rfl

@[simp, grind =] theorem ofAlg_toAlg (x : BlockLie g f hf hgf) : ofAlg x.toAlg = x := rfl

/-- Injectivity of `LieAlgebra.BlockLie.toAlg`. -/
theorem toAlg_injective :
    Function.Injective (toAlg : BlockLie g f hf hgf → AddMonoidAlgebra F A) :=
  fun _ _ h ↦ BlockLie.ext h

noncomputable instance instZero : Zero (BlockLie g f hf hgf) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (BlockLie g f hf hgf) := ⟨fun x y ↦ ⟨x.toAlg + y.toAlg⟩⟩

noncomputable instance instNeg : Neg (BlockLie g f hf hgf) := ⟨fun x ↦ ⟨-x.toAlg⟩⟩

noncomputable instance instSub : Sub (BlockLie g f hf hgf) := ⟨fun x y ↦ ⟨x.toAlg - y.toAlg⟩⟩

noncomputable instance instSMulNat : SMul ℕ (BlockLie g f hf hgf) := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩

noncomputable instance instSMulInt : SMul ℤ (BlockLie g f hf hgf) := ⟨fun z x ↦ ⟨z • x.toAlg⟩⟩

noncomputable instance instSMul : SMul F (BlockLie g f hf hgf) := ⟨fun c x ↦ ⟨c • x.toAlg⟩⟩

noncomputable instance instBracket : Bracket (BlockLie g f hf hgf) (BlockLie g f hf hgf) :=
  ⟨fun x y ↦ ⟨blockBracket g f x.toAlg y.toAlg⟩⟩

@[simp, grind =] theorem toAlg_zero : (0 : BlockLie g f hf hgf).toAlg = 0 := rfl

@[simp, grind =] theorem toAlg_add (x y : BlockLie g f hf hgf) :
    (x + y).toAlg = x.toAlg + y.toAlg := rfl

@[simp, grind =] theorem toAlg_neg (x : BlockLie g f hf hgf) : (-x).toAlg = -x.toAlg := rfl

@[simp, grind =] theorem toAlg_sub (x y : BlockLie g f hf hgf) :
    (x - y).toAlg = x.toAlg - y.toAlg := rfl

@[simp, grind =] theorem toAlg_smul (c : F) (x : BlockLie g f hf hgf) :
    (c • x).toAlg = c • x.toAlg := rfl

@[simp, grind =] theorem toAlg_lie (x y : BlockLie g f hf hgf) :
    ⁅x, y⁆.toAlg = blockBracket g f x.toAlg y.toAlg := rfl

/-- `AddCommGroup` instance on `BlockLie g f hf hgf`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BlockLie g f hf hgf) :=
  toAlg_injective.addCommGroup toAlg rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module F` instance on `BlockLie g f hf hgf`. -/
noncomputable instance instModule : Module F (BlockLie g f hf hgf) :=
  toAlg_injective.module F { toFun := toAlg, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- `LieRing` instance on `BlockLie g f hf hgf`. -/
noncomputable instance instLieRing : LieRing (BlockLie g f hf hgf) where
  add_lie x y z := toAlg_injective (by simp)
  lie_add x y z := toAlg_injective (by simp)
  lie_self x := toAlg_injective (by simpa using blockBracket_self g hf x.toAlg)
  leibniz_lie x y z := toAlg_injective <| by
    have hj := blockBracket_jacobi_of_cond g hf hgf x.toAlg y.toAlg z.toAlg
    rw [blockBracket_skew g hf z.toAlg x.toAlg, map_neg,
      blockBracket_skew g hf z.toAlg (blockBracket g f x.toAlg y.toAlg)] at hj
    simp only [toAlg_lie, toAlg_add]; apply eq_of_sub_eq_zero; rw [← hj]; abel

/-- `LieAlgebra F` instance on `BlockLie g f hf hgf`. -/
noncomputable instance instLieAlgebra : LieAlgebra F (BlockLie g f hf hgf) where
  lie_smul c x y := toAlg_injective (by simp)

/-- `F`-linear equivalence identifying `BlockLie g f hf hgf` with `A →₀ F`. -/
noncomputable def toFinsuppEquiv : BlockLie g f hf hgf ≃ₗ[F] (A →₀ F) where
  toFun x := x.toAlg.coeff
  invFun c := ⟨AddMonoidAlgebra.ofCoeff c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate function underlying `toFinsuppEquiv`. -/
theorem toFinsuppEquiv_apply (x : BlockLie g f hf hgf) :
    toFinsuppEquiv x = x.toAlg.coeff := by rfl

/-- Inverse of `toFinsuppEquiv`. -/
theorem toFinsuppEquiv_symm_apply (c : A →₀ F) :
    (toFinsuppEquiv : BlockLie g f hf hgf ≃ₗ[F] (A →₀ F)).symm c =
      ⟨AddMonoidAlgebra.ofCoeff c⟩ := by rfl

/-- The canonical basis element `u_a` of `BlockLie g f hf hgf` indexed by `a : A`. -/
@[expose] noncomputable def u (a : A) : BlockLie g f hf hgf := ⟨AddMonoidAlgebra.single a 1⟩

/-- Definitional unfolding of `LieAlgebra.BlockLie.u`. -/
theorem u_def (a : A) : (u a : BlockLie g f hf hgf) = ⟨AddMonoidAlgebra.single a 1⟩ := rfl

@[simp, grind =] theorem toAlg_u (a : A) :
    (u a : BlockLie g f hf hgf).toAlg = AddMonoidAlgebra.single a 1 := rfl

@[simp, grind =] theorem toFinsuppEquiv_u (a : A) :
    toFinsuppEquiv (u a : BlockLie g f hf hgf) = Finsupp.single a 1 := by
  ext c; change (u a : BlockLie g f hf hgf).toAlg.coeff c = (Finsupp.single a 1) c; simp

@[simp, grind =] theorem toFinsuppEquiv_symm_single (a : A) (r : F) :
    (toFinsuppEquiv : BlockLie g f hf hgf ≃ₗ[F] (A →₀ F)).symm (Finsupp.single a r) =
      r • u a := by
  apply toAlg_injective; simp [toFinsuppEquiv, AddMonoidAlgebra.smul_single]

/-- The canonical `F`-basis `{u_a | a : A}` of `BlockLie g f hf hgf`. -/
noncomputable def basis : Module.Basis A F (BlockLie g f hf hgf) :=
  Module.Basis.ofRepr toFinsuppEquiv

@[simp, grind =] theorem basis_apply (a : A) :
    (basis : Module.Basis A F (BlockLie g f hf hgf)) a = u a := by
  rw [basis, Module.Basis.coe_ofRepr]; simp

/-- The defining Lie bracket relation `⁅u a, u b⁆ = (f a b + g (a - b)) • u (a + b)`. -/
@[simp, grind =] theorem lie_u_u (a b : A) :
    ⁅(u a : BlockLie g f hf hgf), (u b : BlockLie g f hf hgf)⁆ =
      (f a b + g (a - b)) • u (a + b) := by
  apply toAlg_injective; simp [blockBracket_single_single, AddMonoidAlgebra.smul_single]

/-- Over any nontrivial commutative ring `F`, each basis vector `u a` is nonzero. -/
theorem u_ne_zero [Nontrivial F] (a : A) : (u a : BlockLie g f hf hgf) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : BlockLie g f hf hgf ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_u, Finsupp.single_eq_same, map_zero, FunLike.coe_zero,
    Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `F`, the map `a ↦ u a` is injective. -/
theorem u_injective [Nontrivial F] : Function.Injective (u : A → BlockLie g f hf hgf) := by
  intro a b h
  have h1 := congrArg (fun x : BlockLie g f hf hgf ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_u, Finsupp.single_eq_same] at h1
  by_contra hne; simp [Ne.symm hne] at h1

/-- Two elements of `BlockLie g f hf hgf` are equal iff all their coordinates agree. -/
theorem ext_coeff {x y : BlockLie g f hf hgf}
    (h : ∀ a : A, toFinsuppEquiv x a = toFinsuppEquiv y a) : x = y :=
  toFinsuppEquiv.injective (Finsupp.ext h)

/-- Two `F`-linear maps out of `BlockLie g f hf hgf` agree iff they agree on `u a`. -/
theorem linearMap_ext_u {M : Type*} [AddCommMonoid M] [Module F M]
    {φ₁ φ₂ : BlockLie g f hf hgf →ₗ[F] M} (h : ∀ a : A, φ₁ (u a) = φ₂ (u a)) : φ₁ = φ₂ :=
  (basis : Module.Basis A F (BlockLie g f hf hgf)).ext fun a ↦ by simpa using h a

/-- Two Lie algebra homomorphisms out of `BlockLie g f hf hgf` agree iff they agree on `u a`. -/
theorem ext_u {L' : Type*} [LieRing L'] [LieAlgebra F L']
    {φ₁ φ₂ : BlockLie g f hf hgf →ₗ⁅F⁆ L'} (h : ∀ a : A, φ₁ (u a) = φ₂ (u a)) : φ₁ = φ₂ :=
  LieHom.ext fun x ↦ DFunLike.congr_fun (linearMap_ext_u h) x

/-- Whenever `A` is nontrivial and `f` is non-degenerate, `BlockLie g f hf hgf` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial A] (hfnd : IsNondegenerate f) :
    ¬IsLieAbelian (BlockLie g f hf hgf) := by
  classical
  intro hab
  by_cases hg : g = 0
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨b, hfab⟩ := hfnd.exists_apply_ne_zero ha
    have hlie : ⁅(u a : BlockLie g f hf hgf), (u b : BlockLie g f hf hgf)⁆ = 0 :=
      trivial_lie_zero _ _ _ _
    have hc := congrArg (fun x : BlockLie g f hf hgf ↦ toFinsuppEquiv x (a + b)) hlie
    simp only [lie_u_u, map_smul, toFinsuppEquiv_u, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, FunLike.coe_zero,
      Pi.zero_apply, hg, AddMonoidHom.zero_apply, add_zero] at hc
    exact hfab hc
  · obtain ⟨a, hga⟩ : ∃ a : A, g a ≠ 0 := by by_contra! h0; exact hg (DFunLike.ext _ _ h0)
    have hlie : ⁅(u a : BlockLie g f hf hgf), (u (0 : A) : BlockLie g f hf hgf)⁆ = 0 :=
      trivial_lie_zero _ _ _ _
    have hc := congrArg (fun x : BlockLie g f hf hgf ↦ toFinsuppEquiv x a) hlie
    simp only [lie_u_u, add_zero, sub_zero, map_zero, zero_add, map_smul, toFinsuppEquiv_u,
      FunLike.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      FunLike.coe_zero, Pi.zero_apply] at hc
    exact hga hc
end Carrier

/-! ### 3. Concrete Block Algebras $\mathcal{B}(q)$ on $\mathbb{Z} \times \mathbb{Z}$ -/

section ConcreteBAlg
/-- The additive map $g_q : \mathbb{Z} \times \mathbb{Z} \to F$ given by $(m, i) \mapsto -q m$. -/
@[expose] def blockG {F : Type*} [Ring F] (q : F) : ℤ × ℤ →+ F where
  toFun p := -q * (p.1 : F)
  map_zero' := by simp
  map_add' p₁ p₂ := by simp only [Prod.fst_add, Int.cast_add, mul_add]

@[simp, grind =] theorem blockG_apply {F : Type*} [Ring F] (q : F) (m i : ℤ) :
    blockG q (m, i) = -q * (m : F) := rfl

/-- The biadditive form $((m, i), (n, j)) \mapsto n i - m j$ on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def blockF (F : Type*) [CommRing F] : ℤ × ℤ →+ ℤ × ℤ →+ F where
  toFun p :=
    { toFun := fun q ↦ (q.1 : F) * (p.2 : F) - (p.1 : F) * (q.2 : F)
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  map_zero' := AddMonoidHom.ext fun q ↦ by simp
  map_add' p₁ p₂ := AddMonoidHom.ext fun q ↦ by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, Prod.fst_add,
      Prod.snd_add, Int.cast_add]; ring

@[simp, grind =] theorem blockF_apply (F : Type*) [CommRing F] (m i n j : ℤ) :
    blockF F (m, i) (n, j) = (n : F) * (i : F) - (m : F) * (j : F) := rfl

/-- The auxiliary additive map $h_q : \mathbb{Z} \times \mathbb{Z} \to F$ given by
$(m, i) \mapsto i / q$. -/
@[expose] def blockH {F : Type*} [Field F] (q : F) : ℤ × ℤ →+ F where
  toFun p := (p.2 : F) / q
  map_zero' := by simp
  map_add' p₁ p₂ := by simp only [Prod.snd_add, Int.cast_add, add_div]

@[simp, grind =] theorem blockH_apply {F : Type*} [Field F] (q : F) (m i : ℤ) :
    blockH q (m, i) = (i : F) / q := rfl

/-- `LieAlgebra.BlockLie.blockF F` is alternating on `ℤ × ℤ`. -/
theorem blockF_self (F : Type*) [CommRing F] (x : ℤ × ℤ) : blockF F x x = 0 := by
  rcases x with ⟨m, i⟩; simp

/-- Over any characteristic-zero commutative ring `F`, `blockF F` is non-degenerate. -/
theorem isNondegenerate_blockF (F : Type*) [CommRing F] [CharZero F] :
    IsNondegenerate (blockF F) := by
  rintro ⟨m, i⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hm : (m : F) = 0 := by simpa using h (0, -1)
  have hi : (i : F) = 0 := by simpa using h (1, 0)
  rw [Int.cast_eq_zero] at hm hi; exact Prod.ext hm hi

/-- When `q ≠ 0`, `blockF F a b = blockG q a * blockH q b - blockG q b * blockH q a`. -/
theorem blockF_eq_of_ne_zero {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (a b : ℤ × ℤ) :
    blockF F a b = blockG q a * blockH q b - blockG q b * blockH q a := by
  rcases a with ⟨m, i⟩; rcases b with ⟨n, j⟩
  simp only [blockF_apply, blockG_apply, blockH_apply]
  have h1 : -q * (m : F) * ((j : F) / q) = -(m : F) * (j : F) := by
    rw [neg_mul, neg_mul, mul_right_comm q (m : F) ((j : F) / q), mul_div_cancel₀ _ hq]; ring
  have h2 : -q * (n : F) * ((i : F) / q) = -(n : F) * (i : F) := by
    rw [neg_mul, neg_mul, mul_right_comm q (n : F) ((i : F) / q), mul_div_cancel₀ _ hq]; ring
  rw [h1, h2]; ring

/-- Structure coefficient identity `(n i - m j) + (-q)(m - n) = n(i + q) - m(j + q)`. -/
theorem blockF_add_blockG_sub {F : Type*} [CommRing F] (q : F) (m i n j : ℤ) :
    blockF F (m, i) (n, j) + blockG q ((m, i) - (n, j)) =
      (n : F) * ((i : F) + q) - (m : F) * ((j : F) + q) := by
  rw [Prod.mk_sub_mk, blockF_apply, blockG_apply, Int.cast_sub]
  ring

/-- Over any commutative ring `F`, `blockBracket (blockG q) (blockF F)` satisfies the cyclic Jacobi
identity on `AddMonoidAlgebra F (ℤ × ℤ)`. -/
theorem blockBracket_jacobi_blockG_blockF {F : Type*} [CommRing F] (q : F)
    (x y z : AddMonoidAlgebra F (ℤ × ℤ)) :
    blockBracket (blockG q) (blockF F) x (blockBracket (blockG q) (blockF F) y z) +
      blockBracket (blockG q) (blockF F) y (blockBracket (blockG q) (blockF F) z x) +
      blockBracket (blockG q) (blockF F) z (blockBracket (blockG q) (blockF F) x y) = 0 := by
  refine blockBracket_jacobi_of_single (blockG q) (blockF F) (fun a b c ↦ ?_) x y z
  rw [blockBracket_jacobi_single (blockG q) (blockF_self F) a b c]
  rcases a with ⟨m₁, i₁⟩; rcases b with ⟨m₂, i₂⟩; rcases c with ⟨m₃, i₃⟩
  have hcoef : -(blockG q (m₁, i₁) * blockF F (m₂, i₂) (m₃, i₃) +
      blockG q (m₂, i₂) * blockF F (m₃, i₃) (m₁, i₁) +
      blockG q (m₃, i₃) * blockF F (m₁, i₁) (m₂, i₂)) = 0 := by
    simp only [blockG_apply, blockF_apply]; ring
  rw [hcoef, zero_smul]

/-- The concrete parameters `(blockG q, blockF F)` satisfy Block's Lie condition. -/
theorem blockB_lieCond {F : Type*} [Field F] (q : F) :
    blockG q = 0 ∨ ∃ h : ℤ × ℤ →+ F, ∀ a b : ℤ × ℤ,
      blockF F a b = blockG q a * h b - blockG q b * h a := by
  by_cases hq : q = 0
  · left; ext ⟨m, i⟩; simp [hq]
  · exact Or.inr ⟨blockH q, blockF_eq_of_ne_zero hq⟩

/-- The concrete Block Lie algebra $\mathcal{B}(q)$ over a field `F`. -/
abbrev BAlg (F : Type*) [Field F] (q : F) : Type _ :=
  BlockLie (blockG q) (blockF F) (blockF_self F) (blockB_lieCond q)

/-- Defining Lie bracket on basis elements of `LieAlgebra.BlockLie.BAlg F q`. -/
theorem lie_u_u_BAlg {F : Type*} [Field F] (q : F) (m i n j : ℤ) :
    ⁅(u (m, i) : BAlg F q), (u (n, j) : BAlg F q)⁆ =
      ((n : F) * ((i : F) + q) - (m : F) * ((j : F) + q)) • u (m + n, i + j) := by
  rw [lie_u_u, Prod.mk_add_mk, blockF_add_blockG_sub]
end ConcreteBAlg

/-! ### 4. Center and Derived Ideal (`Z(L)` and `[L, L]`) -/

section CenterAndDerived

section SpanHelper
variable {F A : Type*} [CommRing F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

/-- Coordinate characterization of membership in the `F`-span of `u '' s`. -/
theorem mem_span_u_iff {s : Set A} {x : BlockLie g f hf hgf} :
    x ∈ Submodule.span F ((u : A → BlockLie g f hf hgf) '' s) ↔
      ∀ a : A, toFinsuppEquiv x a ≠ 0 → a ∈ s := by
  let e : BlockLie g f hf hgf →ₗ[F] (A →₀ F) :=
    (toFinsuppEquiv : BlockLie g f hf hgf ≃ₗ[F] (A →₀ F)).toLinearMap
  have heq : x ∈ Submodule.span F ((u : A → BlockLie g f hf hgf) '' s) ↔
      toFinsuppEquiv x ∈
        Submodule.map e (Submodule.span F ((u : A → BlockLie g f hf hgf) '' s)) := by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have hmap : (e : BlockLie g f hf hgf → (A →₀ F)) '' ((u : A → BlockLie g f hf hgf) '' s) =
      (fun a : A ↦ Finsupp.single a (1 : F)) '' s := by ext c; simp [e, Set.mem_image]
  rw [heq, Submodule.map_span, hmap, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported']
  simp [not_imp_comm]

/-- Membership of a basis element `u a` in `Submodule.span F (u '' s)`. -/
@[simp, grind =] theorem u_mem_span_u_iff [Nontrivial F] {s : Set A} {a : A} :
    (u a : BlockLie g f hf hgf) ∈ Submodule.span F ((u : A → BlockLie g f hf hgf) '' s) ↔
      a ∈ s := by
  rw [mem_span_u_iff]
  refine ⟨fun h ↦ h a (by simp), fun ha c hc ↦ ?_⟩
  by_cases hca : c = a
  · exact hca ▸ ha
  · exact False.elim (hc (by simp [Ne.symm hca]))

/-- Coordinate extraction at `a + b` for `⁅x, u b⁆` in `BlockLie g f hf hgf`. -/
theorem toFinsuppEquiv_lie_u_right_add (x : BlockLie g f hf hgf) (a b : A) :
    toFinsuppEquiv ⁅x, (u b : BlockLie g f hf hgf)⁆ (a + b) =
      toFinsuppEquiv x a * (f a b + g (a - b)) := by
  let lhs : BlockLie g f hf hgf →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv ⁅y, (u b : BlockLie g f hf hgf)⁆ (a + b)
      map_add' := fun _ _ ↦ by simp [add_lie], map_smul' := fun _ _ ↦ by simp [smul_lie] }
  let rhs : BlockLie g f hf hgf →ₗ[F] F :=
    { toFun := fun y ↦ toFinsuppEquiv y a * (f a b + g (a - b))
      map_add' := fun _ _ ↦ by simp [add_mul], map_smul' := fun _ _ ↦ by simp [mul_assoc] }
  change lhs x = rhs x
  have heq : lhs = rhs := linearMap_ext_u fun c ↦ by
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, lie_u_u, map_smul,
      toFinsuppEquiv_u, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · have hcab : c + b ≠ a + b := fun h ↦ hca (add_right_cancel h)
      rw [Finsupp.single_eq_of_ne (Ne.symm hca), Finsupp.single_eq_of_ne (Ne.symm hcab)]; simp
  exact DFunLike.congr_fun heq x
end SpanHelper

section FieldCenterAndDerived
variable {F A : Type*} [Field F] [AddCommGroup A]
  {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
  {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}

private lemma lie_u_eq_zero {x : BlockLie g f hf hgf}
    (hx : ∀ y : BlockLie g f hf hgf, ⁅y, x⁆ = 0) (b : A) :
    ⁅x, (u b : BlockLie g f hf hgf)⁆ = 0 := by
  rw [← lie_skew, hx (u b), neg_zero]

private lemma mem_maxTriv_of_coord_eq_zero {x : BlockLie g f hf hgf}
    (hx : ∀ b c : A, toFinsuppEquiv x (c - b) * (f (c - b) b + g (c - b - b)) = 0)
    (y : BlockLie g f hf hgf) : ⁅y, x⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
  have hlin : ad F (BlockLie g f hf hgf) x = 0 := linearMap_ext_u fun b ↦ by
    rw [ad_apply, LinearMap.zero_apply]
    refine ext_coeff fun c ↦ ?_
    have hc := toFinsuppEquiv_lie_u_right_add x (c - b) b
    rw [sub_add_cancel] at hc; rw [hc, hx b c]; simp
  simpa [ad_apply] using DFunLike.congr_fun hlin y

private lemma u_add_mem_derivedSeries_one {a b : A} {c : F} (hc : c ≠ 0)
    (heq : f a b + g (a - b) = c) :
    (u (a + b) : BlockLie g f hf hgf) ∈
      (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
  have hmem : ⁅(u a : BlockLie g f hf hgf), (u b : BlockLie g f hf hgf)⁆ ∈
      (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  rw [lie_u_u, heq] at hmem
  have hsmul := (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule.smul_mem c⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul

private lemma lie_mem_submodule_of_u {S : Submodule F (BlockLie g f hf hgf)}
    (h : ∀ a b : A, ⁅(u a : BlockLie g f hf hgf), (u b : BlockLie g f hf hgf)⁆ ∈ S)
    (x y : BlockLie g f hf hgf) : ⁅x, y⁆ ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero]
  let Φ : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] (BlockLie g f hf hgf ⧸ S) :=
    { toFun := fun x' ↦
        { toFun := fun y' ↦ S.mkQ ⁅x', y'⁆
          map_add' := fun _ _ ↦ by simp [lie_add]
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      map_add' := fun _ _ ↦ by ext; simp [add_lie]
      map_smul' := fun _ _ ↦ by ext; simp [smul_lie] }
  have hzero : Φ = 0 := linearMap_ext_u fun a ↦ linearMap_ext_u fun b ↦ by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h a b
  exact DFunLike.congr_fun (DFunLike.congr_fun hzero x) y

/-- When `g = 0` and `f` is non-degenerate, the center of `BlockLie g f hf hgf` is
`span {u 0}`. -/
theorem center_toSubmodule_eq_of_g_eq_zero (hg : g = 0) (hfnd : IsNondegenerate f) :
    (center F (BlockLie g f hf hgf)).toSubmodule = Submodule.span F {u (0 : A)} := by
  have hset : ({u (0 : A)} : Set (BlockLie g f hf hgf)) =
      (u : A → BlockLie g f hf hgf) '' {a | a = 0} := by ext; simp
  rw [hset]; ext x
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, mem_span_u_iff]
  refine ⟨fun hx a hxa ↦ ?_, fun hx ↦ mem_maxTriv_of_coord_eq_zero fun b c ↦ ?_⟩
  · by_contra ha; obtain ⟨b, hfab⟩ := hfnd.exists_apply_ne_zero ha
    have hc := toFinsuppEquiv_lie_u_right_add x a b
    have hg0 : g (a - b) = 0 := by rw [hg]; rfl
    rw [lie_u_eq_zero hx b, map_zero, FunLike.coe_zero, Pi.zero_apply, hg0, add_zero] at hc
    exact hfab ((mul_eq_zero.mp hc.symm).resolve_left hxa)
  · by_cases hcb : toFinsuppEquiv x (c - b) = 0
    · simp [hcb]
    · have h0 : c - b = 0 := hx (c - b) hcb; simp [h0, hg]

/-- When `g ≠ 0` and `f a b = g a * h b - g b * h a`, the center is
`span (u '' {a | g a = 0 ∧ h a + 1 = 0})`. -/
theorem center_toSubmodule_eq_of_g_ne_zero (hg : g ≠ 0) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a) :
    (center F (BlockLie g f hf hgf)).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a = 0 ∧ h a + 1 = 0}) := by
  classical
  ext x
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, mem_span_u_iff]
  refine ⟨fun hx a hxa ↦ ?_, fun hx ↦ mem_maxTriv_of_coord_eq_zero fun b c ↦ ?_⟩
  · have hc0 := toFinsuppEquiv_lie_u_right_add x a 0
    rw [add_zero, sub_zero, lie_u_eq_zero hx 0, map_zero, FunLike.coe_zero, Pi.zero_apply,
      map_zero, zero_add] at hc0
    have hga : g a = 0 := (mul_eq_zero.mp hc0.symm).resolve_left hxa
    obtain ⟨b, hgb⟩ : ∃ b : A, g b ≠ 0 := by by_contra! hzero; exact hg (DFunLike.ext _ _ hzero)
    have hcb := toFinsuppEquiv_lie_u_right_add x a b
    rw [lie_u_eq_zero hx b, map_zero, FunLike.coe_zero, Pi.zero_apply, hh a b, map_sub, hga,
      zero_mul, zero_sub, zero_sub] at hcb
    have hmul : toFinsuppEquiv x a * (-g b * (h a + 1)) = 0 := by
      calc toFinsuppEquiv x a * (-g b * (h a + 1)) =
            toFinsuppEquiv x a * (-(g b * h a) + -g b) := by ring
        _ = 0 := hcb.symm
    exact ⟨hga, (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hxa)).resolve_left
      (neg_ne_zero.mpr hgb)⟩
  · by_cases hcb : toFinsuppEquiv x (c - b) = 0
    · simp [hcb]
    · obtain ⟨hga, hha⟩ := hx (c - b) hcb
      have hgb' : g (c - b - b) = -g b := by rw [map_sub, hga, zero_sub]
      have hha' : h (c - b) = -1 := eq_neg_of_add_eq_zero_left hha
      rw [hh (c - b) b, hga, zero_mul, zero_sub, hgb', hha']; ring

/-- When `g = 0` and `f` is non-degenerate, the derived ideal `[L, L]` is
`span (u '' {a | a ≠ 0})`. -/
theorem derivedSeries_one_toSubmodule_eq_of_g_eq_zero (hg : g = 0)
    (hfnd : IsNondegenerate f) :
    (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | a ≠ 0}) := by
  classical
  have hleft : (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule ≤
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | a ≠ 0}) := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    refine lie_mem_submodule_of_u (fun a b ↦ ?_) x y
    rw [mem_span_u_iff, lie_u_u]
    intro c hc0; simp only [Set.mem_ofPred_eq]; rintro rfl
    have hg0 : g (a - b) = 0 := by rw [hg]; rfl
    simp only [map_smul, toFinsuppEquiv_u, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hg0, add_zero] at hc0
    by_cases hab : a + b = 0
    · have hb : b = -a := eq_neg_of_add_eq_zero_right hab; subst hb; simp [hf a] at hc0
    · exact hc0 (by rw [Finsupp.single_eq_of_ne (Ne.symm hab), mul_zero])
  refine le_antisymm hleft ?_
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hfab⟩ := hfnd.exists_apply_ne_zero ha
  simpa [sub_add_cancel] using
    u_add_mem_derivedSeries_one (g := g) (f := f) (hf := hf) (hgf := hgf) (a := a - b) (b := b)
      hfab (by simp [hg, hf b])

/-- When `g ≠ 0` and `f a b = g a * h b - g b * h a`, the derived ideal `[L, L]` is
`span (u '' {a | g a ≠ 0 ∨ h a + 2 ≠ 0})`. -/
theorem derivedSeries_one_toSubmodule_eq_of_g_ne_zero (hg : g ≠ 0) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a) :
    (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule =
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a ≠ 0 ∨ h a + 2 ≠ 0}) := by
  classical
  have hleft : (derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule ≤
      Submodule.span F ((u : A → BlockLie g f hf hgf) '' {a | g a ≠ 0 ∨ h a + 2 ≠ 0}) := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    refine lie_mem_submodule_of_u (fun a b ↦ ?_) x y
    rw [lie_u_u]
    by_cases hc : g (a + b) = 0 ∧ h (a + b) + 2 = 0
    · obtain ⟨hga, hha⟩ := hc
      have hgb : g b = -g a := eq_neg_of_add_eq_zero_right (by simpa [map_add] using hga)
      have hhb : h b = -h a - 2 := by
        have hadd : h a + h b + 2 = 0 := by simpa [map_add] using hha
        rw [← sub_eq_zero]; calc h b - (-h a - 2) = h a + h b + 2 := by ring
          _ = 0 := hadd
      have hcoef : f a b + g (a - b) = 0 := by rw [hh a b, map_sub, hgb, hhb]; ring
      rw [hcoef, zero_smul]; exact Submodule.zero_mem _
    · rw [not_and_or] at hc
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, hc, rfl⟩)
  refine le_antisymm hleft ?_
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  by_cases hga : g a = 0
  · have hha : h a + 2 ≠ 0 := ha.resolve_left (not_not.mpr hga)
    obtain ⟨b, hgb⟩ : ∃ b : A, g b ≠ 0 := by by_contra! hzero; exact hg (DFunLike.ext _ _ hzero)
    simpa [sub_add_cancel] using
      u_add_mem_derivedSeries_one (g := g) (f := f) (hf := hf) (hgf := hgf) (a := a - b) (b := b)
        (mul_ne_zero (neg_ne_zero.mpr hgb) hha)
        (by rw [hh (a - b) b, map_sub, map_sub, map_sub, map_sub, hga]; ring)
  · simpa using
      u_add_mem_derivedSeries_one (g := g) (f := f) (hf := hf) (hgf := hgf) (a := a) (b := 0)
        hga (by simp)

namespace BAlg

/-- Every element `x ∈ center K (BAlg K q)` has `toFinsuppEquiv x (m, i) = 0` whenever
`m ≠ 0` or `(i : K) + q ≠ 0`. -/
theorem coord_eq_zero_of_mem_center {K : Type*} [Field K] [CharZero K] {q : K}
    {x : BAlg K q} (hx : x ∈ center K (BAlg K q)) {m i : ℤ}
    (hmi : m ≠ 0 ∨ (i : K) + q ≠ 0) :
    toFinsuppEquiv x (m, i) = 0 := by
  by_contra hnz
  by_cases hq : q = 0
  · subst hq
    have hmem : x ∈ (center K (BAlg K 0)).toSubmodule := hx
    rw [center_toSubmodule_eq_of_g_eq_zero (hf := blockF_self K) (hgf := blockB_lieCond 0)
      (by ext ⟨a, b⟩; simp) (isNondegenerate_blockF K)] at hmem
    have hset : ({(u (0 : ℤ × ℤ) : BAlg K 0)} : Set (BAlg K 0)) =
        (u : ℤ × ℤ → BAlg K 0) '' {a | a = 0} := by ext; simp
    rw [hset, mem_span_u_iff] at hmem
    have h0 := hmem (m, i) hnz
    rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩
    simp at hmi
  · have hg : blockG q ≠ 0 := fun h ↦ by
      have h1 := DFunLike.congr_fun h (1, 0); simp [hq] at h1
    have hmem : x ∈ (center K (BAlg K q)).toSubmodule := hx
    rw [center_toSubmodule_eq_of_g_ne_zero hg (blockF_eq_of_ne_zero hq), mem_span_u_iff] at hmem
    obtain ⟨hgm, hhi⟩ := hmem (m, i) hnz
    simp only [blockG_apply, neg_mul, neg_eq_zero, mul_eq_zero, hq, false_or,
      Int.cast_eq_zero] at hgm
    have hi : (i : K) + q = 0 := by
      calc (i : K) + q = ((i : K) / q + 1) * q := by rw [add_mul, div_mul_cancel₀ _ hq, one_mul]
        _ = 0 := by rw [show (i : K) / q + 1 = 0 from hhi, zero_mul]
    rcases hmi with hm | hne
    · exact hm hgm
    · exact hne hi

/-- For `q₀ : ℤ`, the center $Z(\mathcal{B}_K(q_0))$ as a `K`-submodule equals
$\langle u_{(0, -q_0)} \rangle$. -/
theorem center_eq_span_of_int {K : Type*} [Field K] [CharZero K] (q₀ : ℤ) :
    (center K (BAlg K (q₀ : K))).toSubmodule =
      Submodule.span K {(u ((0 : ℤ), -q₀) : BAlg K (q₀ : K))} := by
  by_cases hq : q₀ = 0
  · subst hq
    have h0 : ((0 : ℤ), -(0 : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
    have hg : blockG ((0 : ℤ) : K) = 0 := by ext ⟨a, b⟩; simp
    have hc := center_toSubmodule_eq_of_g_eq_zero (hf := blockF_self K)
      (hgf := blockB_lieCond ((0 : ℤ) : K)) hg (isNondegenerate_blockF K)
    rw [h0]; exact hc
  · have hq' : (q₀ : K) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hg : blockG (q₀ : K) ≠ 0 := fun h ↦ by
      have h1 := DFunLike.congr_fun h (1, 0); simp [hq'] at h1
    rw [center_toSubmodule_eq_of_g_ne_zero hg (blockF_eq_of_ne_zero hq')]
    have hset : {(m, i) : ℤ × ℤ | blockG (q₀ : K) (m, i) = 0 ∧
        blockH (q₀ : K) (m, i) + 1 = 0} = {(0, -q₀)} := by
      ext ⟨m, i⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, blockG_apply,
        blockH_apply, neg_mul, neg_eq_zero, mul_eq_zero, hq', false_or, Int.cast_eq_zero]
      constructor
      · rintro ⟨hm, hi⟩
        refine ⟨hm, ?_⟩
        have hsum : (i : K) + (q₀ : K) = 0 := by
          calc (i : K) + (q₀ : K) = ((i : K) / (q₀ : K) + 1) * (q₀ : K) := by
                rw [add_mul, div_mul_cancel₀ _ hq', one_mul]
            _ = 0 := by rw [hi, zero_mul]
        exact Int.cast_injective (by push_cast; linear_combination hsum)
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        push_cast
        rw [neg_div, div_self hq', neg_add_cancel]
    rw [hset, Set.image_singleton]

/-- When `q ∉ Set.range Int.cast`, the center $Z(\mathcal{B}_F(q))$ is `⊥`. -/
theorem center_eq_bot_of_not_int {F : Type*} [Field F] {q : F}
    (hq : ∀ n : ℤ, q ≠ (n : F)) :
    center F (BAlg F q) = ⊥ := by
  have hq0 : q ≠ 0 := by simpa using hq 0
  have hg : blockG q ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (1, 0); simp [hq0] at h1
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
    center_toSubmodule_eq_of_g_ne_zero hg (blockF_eq_of_ne_zero hq0)]
  have hempty : {(m, i) : ℤ × ℤ | blockG q (m, i) = 0 ∧ blockH q (m, i) + 1 = 0} = ∅ := by
    ext ⟨m, i⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, blockG_apply,
      blockH_apply]
    intro _ hzero
    have hsum : (i : F) + q = 0 := by
      calc (i : F) + q = ((i : F) / q + 1) * q := by rw [add_mul, div_mul_cancel₀ _ hq0, one_mul]
        _ = 0 := by rw [hzero, zero_mul]
    exact hq (-i) (by push_cast; linear_combination hsum)
  rw [hempty, Set.image_empty, Submodule.span_empty]

/-- When `q ∉ Set.range Int.cast`, $\mathrm{Ann}^Q(\mathcal{B}_F(q)) = \bot$. -/
theorem annQ_eq_bot_of_not_int {F : Type*} [Field F] {q : F}
    (hq : ∀ n : ℤ, q ≠ (n : F)) :
    LieAlgebra.annQSubmodule F (BAlg F q) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_annQSubmodule_iff] at hg
  have hg0 : g = 0 := LinearMap.ext fun x ↦ by
    have hx := hg x
    rwa [center_eq_bot_of_not_int hq, LieSubmodule.mem_bot] at hx
  simp [hg0]

private lemma exists_lie_eq_u_of_m_ne_zero {K : Type*} [Field K] [CharZero K] {q : K} {m : ℤ}
    (hm : m ≠ 0) (i : ℤ) :
    ∃ x y : BAlg K q, ⁅x, y⁆ = u (m, i) := by
  have hm' : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
  by_cases hq0 : q = 0
  · refine ⟨(m : K)⁻¹ • (u ((0 : ℤ), (1 : ℤ)) : BAlg K q), u (m, i - 1), ?_⟩
    rw [smul_lie, lie_u_u_BAlg, zero_add, add_sub_cancel, smul_smul]
    have hc : (m : K)⁻¹ * ((m : K) * (((1 : ℤ) : K) + q) - ((0 : ℤ) : K) *
        (((i - 1 : ℤ) : K) + q)) = 1 := by
      subst hq0; push_cast; rw [zero_mul, sub_zero, add_zero, mul_one, inv_mul_cancel₀ hm']
    rw [hc, one_smul]
  · refine ⟨((m : K) * q)⁻¹ • (u ((0 : ℤ), (0 : ℤ)) : BAlg K q), u (m, i), ?_⟩
    rw [smul_lie, lie_u_u_BAlg, zero_add, zero_add, smul_smul]
    have hmq : (m : K) * q ≠ 0 := mul_ne_zero hm' hq0
    have hc : ((m : K) * q)⁻¹ *
        ((m : K) * (((0 : ℤ) : K) + q) - ((0 : ℤ) : K) * ((i : K) + q)) = 1 := by
      push_cast; rw [zero_add, zero_mul, sub_zero, inv_mul_cancel₀ hmq]
    rw [hc, one_smul]

/-- Every basis vector `u (m, i)` with `m ≠ 0` or `(i : K) + 2 * q ≠ 0` equals a single
Lie bracket in `BAlg K q`. -/
theorem exists_lie_eq_u_of_ne {K : Type*} [Field K] [CharZero K] {q : K} {m i : ℤ}
    (h : m ≠ 0 ∨ (i : K) + 2 * q ≠ 0) :
    ∃ x y : BAlg K q, ⁅x, y⁆ = u (m, i) := by
  rcases h with hm | hi
  · exact exists_lie_eq_u_of_m_ne_zero hm i
  · by_cases hm : m = 0
    · subst hm
      refine ⟨((i : K) + 2 * q)⁻¹ • (u ((-1 : ℤ), (0 : ℤ)) : BAlg K q), u (1, i), ?_⟩
      rw [smul_lie, lie_u_u_BAlg, neg_add_cancel, zero_add, smul_smul]
      have hc : ((i : K) + 2 * q)⁻¹ *
          ((1 : ℤ) * (((0 : ℤ) : K) + q) - (-1 : ℤ) * ((i : K) + q)) = 1 := by
        have hsum : ((1 : ℤ) : K) * (((0 : ℤ) : K) + q) - ((-1 : ℤ) : K) * ((i : K) + q) =
            (i : K) + 2 * q := by push_cast; ring
        rw [hsum, inv_mul_cancel₀ hi]
      rw [hc, one_smul]
    · exact exists_lie_eq_u_of_m_ne_zero hm i

end BAlg

/-- `LieAlgebra.BlockLie.BAlg ℚ q` is non-abelian for every `q : ℚ`. -/
theorem not_isLieAbelian_BAlg (q : ℚ) : ¬IsLieAbelian (BAlg ℚ q) :=
  not_isLieAbelian (isNondegenerate_blockF ℚ)

/-- `u (0, -1)` lies in the center of `BAlg ℚ 1`. -/
theorem mem_center_BAlg_one :
    (u ((0 : ℤ), (-1 : ℤ)) : BAlg ℚ 1) ∈ center ℚ (BAlg ℚ 1) := by
  change (u ((0 : ℤ), (-1 : ℤ)) : BAlg ℚ 1) ∈ LieModule.maxTrivSubmodule ℚ (BAlg ℚ 1) (BAlg ℚ 1)
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  have hlin : (ad ℚ (BAlg ℚ 1) (u ((0 : ℤ), (-1 : ℤ)))) = 0 :=
    linearMap_ext_u fun ⟨n, j⟩ ↦ by
      rw [ad_apply, LinearMap.zero_apply, ← lie_skew, lie_u_u_BAlg]
      simp
  rw [← lie_skew, neg_eq_zero]
  simpa [ad_apply] using DFunLike.congr_fun hlin y

/-- The center of `BAlg ℚ ((2 : ℚ)⁻¹)` is trivial (`⊥`). -/
theorem center_BAlg_inv_two : center ℚ (BAlg ℚ ((2 : ℚ)⁻¹)) = ⊥ :=
  BAlg.center_eq_bot_of_not_int fun n hn ↦ by
    have h2 : (2 : ℤ) * n = 1 := by
      exact_mod_cast (by linear_combination -2 * hn : ((2 : ℤ) * n : ℚ) = 1)
    omega
end FieldCenterAndDerived
end CenterAndDerived
end BlockLie
end LieAlgebra
