/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorAlgebraClassification.IntCrossedProduct

/-!
# Toeplitz Extensions and the Exact Toeplitz Sequence

For any unital complex $C^*$-algebra `A` in universe `u` and $\ast$-automorphism
`α : A ≃⋆ₐ[ℂ] A`, this file constructs the universal Pimsner–Voiculescu Toeplitz extension
$\mathcal{T}(A, \alpha)$, the Fock and block-matrix compact representations on
$\ell^2(\mathbb{N}, H)$, and the natural exact Toeplitz sequence
$$0 \longrightarrow \mathcal{K}(A) \xrightarrow{\;\phi\;} \mathcal{T}(A, \alpha)
  \xrightarrow{\;\pi\;} A \rtimes_\alpha \mathbb{Z} \longrightarrow 0.$$

## Main declarations

- `CStarAlgebra.ToeplitzPoly`, `CStarAlgebra.ToeplitzPoly.single`,
  `CStarAlgebra.ToeplitzPoly.bicycMul`, `CStarAlgebra.ToeplitzPoly.l1Bound`,
  `CStarAlgebra.ToeplitzPoly.liftAlg`: algebraic Toeplitz $\ast$-algebra and its universal lift.
- `CStarAlgebra.ToeplitzExt`, `CStarAlgebra.ToeplitzExt.ofA`,
  `CStarAlgebra.ToeplitzExt.isometryV`, `CStarAlgebra.ToeplitzExt.lift`,
  `CStarAlgebra.ToeplitzExt.map`, `CStarAlgebra.ToeplitzExt.extendAut`,
  `CStarAlgebra.ToeplitzExt.shiftEndo`: universal Toeplitz $C^*$-algebra, universal property,
  functoriality, automorphism extension, and shift endomorphism.
- `CStarAlgebra.SeqHilb`, `CStarAlgebra.shiftOp`, `CStarAlgebra.shiftAdjOp`,
  `CStarAlgebra.matUnitOp`, `CStarAlgebra.compactRep`, `CStarAlgebra.diagRep`,
  `CStarAlgebra.fockRep`: Fock and compact representations on $\ell^2(\mathbb{N}, H)$.
- `CStarAlgebra.ToeplitzExt.defectProj`, `CStarAlgebra.ToeplitzExt.compactEmbedding`,
  `CStarAlgebra.ToeplitzExt.quotientMap`: defect projection and exact Toeplitz sequence.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra InnerProductSpace ENNReal

namespace CStarAlgebra

/-! ### 1. Toeplitz Extension $\mathcal{T}(A, \alpha)$ -/

section ToeplitzExt

universe u w

/-- Algebraic Toeplitz $\ast$-algebra $(\mathbb{N} \times \mathbb{N}) \to_0 A$ representing
formal sums $\sum_{i, j} \iota(a_{i,j}) v^i (v^*)^j$ with $v^* v = 1$ and $v \iota(a) =
\iota(\alpha(a)) v$. -/
structure ToeplitzPoly (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) : Type u where
  /-- Coefficient finitely supported function on `ℕ × ℕ`. -/
  toFinsupp : (ℕ × ℕ) →₀ A

namespace ToeplitzPoly

variable {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}

@[ext] lemma ext {f g : ToeplitzPoly A α} (h : f.toFinsupp = g.toFinsupp) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Single monomial $\iota(a) v^i (v^*)^j$. -/
def single (i j : ℕ) (a : A) : ToeplitzPoly A α := ⟨Finsupp.single (i, j) a⟩

/-- Zero element of `ToeplitzPoly A α`. -/
instance instZero : Zero (ToeplitzPoly A α) := ⟨⟨0⟩⟩

/-- Pointwise addition on `ToeplitzPoly A α`. -/
instance instAdd : Add (ToeplitzPoly A α) := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Pointwise negation on `ToeplitzPoly A α`. -/
instance instNeg : Neg (ToeplitzPoly A α) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Pointwise subtraction on `ToeplitzPoly A α`. -/
instance instSub : Sub (ToeplitzPoly A α) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Complex scalar multiplication on `ToeplitzPoly A α`. -/
instance instSMul : SMul ℂ (ToeplitzPoly A α) := ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

/-- Additive commutative group structure on `ToeplitzPoly A α`. -/
instance instAddCommGroup : AddCommGroup (ToeplitzPoly A α) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `ToeplitzPoly A α`. -/
instance instModule : Module ℂ (ToeplitzPoly A α) where
  one_smul _ := ext (one_smul ℂ _)
  mul_smul c d _ := ext (mul_smul c d _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c d _ := ext (add_smul c d _)
  zero_smul _ := ext (zero_smul ℂ _)

lemma single_zero (i j : ℕ) : single (α := α) i j 0 = 0 := ext (Finsupp.single_zero _)

lemma single_add (i j : ℕ) (a b : A) :
    single (α := α) i j (a + b) = single i j a + single i j b := ext (Finsupp.single_add _ _ _)

lemma single_smul (i j : ℕ) (c : ℂ) (a : A) :
    single (α := α) i j (c • a) = c • single i j a := ext (Finsupp.smul_single c (i, j) a).symm

lemma induction_linear {p : ToeplitzPoly A α → Prop}
    (h0 : p 0) (hs : ∀ i j a, p (single i j a)) (hadd : ∀ f g, p f → p g → p (f + g))
    (f : ToeplitzPoly A α) : p f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add q a g _ _ ih => exact hadd (single q.1 q.2 a) ⟨g⟩ (hs q.1 q.2 a) ih

/-- Multiplicative unit `1 = single 0 0 1` of `ToeplitzPoly A α`. -/
instance instOne : One (ToeplitzPoly A α) := ⟨single 0 0 1⟩

/-- Nontriviality of `ToeplitzPoly A α` inherited from `A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (ToeplitzPoly A α) :=
  ⟨⟨0, 1, fun h ↦ by
    have h01 := congrArg (fun f ↦ f.toFinsupp (0, 0)) h
    change (0 : (ℕ × ℕ) →₀ A) (0, 0) = (Finsupp.single (0, 0) (1 : A)) (0, 0) at h01
    simp at h01⟩⟩

/-- Bicyclic monoid multiplication `(i, j) ⋆ (k, l) = (i + (k - j), l + (j - k))`. -/
def bicycMul (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 + (q.1 - p.2), q.2 + (p.2 - q.1))

lemma bicycMul_assoc (p q r : ℕ × ℕ) :
    bicycMul (bicycMul p q) r = bicycMul p (bicycMul q r) := by
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩; rcases r with ⟨r₁, r₂⟩
  exact Prod.ext (by simp only [bicycMul]; omega) (by simp only [bicycMul]; omega)

lemma bicycMul_diff (p q : ℕ × ℕ) :
    ((bicycMul p q).1 : ℤ) - ((bicycMul p q).2 : ℤ) =
      ((p.1 : ℤ) - (p.2 : ℤ)) + ((q.1 : ℤ) - (q.2 : ℤ)) := by
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩; simp only [bicycMul]; omega

/-- Twisted bicyclic multiplication on `ToeplitzPoly A α`. -/
instance instMul : Mul (ToeplitzPoly A α) :=
  ⟨fun f g ↦ ⟨f.toFinsupp.sum fun p a ↦ g.toFinsupp.sum fun q b ↦
    Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)⟩⟩

/-- Twisted star involution on `ToeplitzPoly A α`. -/
instance instStar : Star (ToeplitzPoly A α) :=
  ⟨fun f ↦ ⟨f.toFinsupp.sum fun p a ↦
    Finsupp.single (p.2, p.1) (autPow α ((p.2 : ℤ) - (p.1 : ℤ)) (star a))⟩⟩

lemma single_mul_single (i j k l : ℕ) (a b : A) :
    single (α := α) i j a * single k l b =
      single (i + (k - j)) (l + (j - k)) (a * autPow α ((i : ℤ) - (j : ℤ)) b) := by
  refine ext (by
    change (Finsupp.single (i, j) a).sum (fun p x ↦ (Finsupp.single (k, l) b).sum fun q y ↦
      Finsupp.single (bicycMul p q) (x * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) y)) = _
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; rfl)

lemma star_single (i j : ℕ) (a : A) :
    star (single (α := α) i j a) =
      single j i (autPow α ((j : ℤ) - (i : ℤ)) (star a)) := by
  refine ext (by
    change (Finsupp.single (i, j) a).sum (fun p x ↦
      Finsupp.single (p.2, p.1) (autPow α ((p.2 : ℤ) - (p.1 : ℤ)) (star x))) = _
    rw [Finsupp.sum_single_index (by simp)]; rfl)

lemma left_distrib' (f g h : ToeplitzPoly A α) : f * (g + h) = f * g + f * h := by
  refine ext ?_
  change f.toFinsupp.sum (fun p a ↦ (g.toFinsupp + h.toFinsupp).sum fun q b ↦
    Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) = _
  have hinner : ∀ p a, (g.toFinsupp + h.toFinsupp).sum (fun q b ↦
      Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) =
      (g.toFinsupp.sum fun q b ↦
        Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) +
      (h.toFinsupp.sum fun q b ↦
        Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) := fun p a ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])
  simp_rw [hinner]; exact Finsupp.sum_add

lemma right_distrib' (f g h : ToeplitzPoly A α) : (f + g) * h = f * h + g * h := by
  refine ext ?_
  change (f.toFinsupp + g.toFinsupp).sum (fun p a ↦ h.toFinsupp.sum fun q b ↦
    Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) = _
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p a₁ a₂ ↦ ?_)
  have h1 : ∀ q b,
      Finsupp.single (bicycMul p q) ((a₁ + a₂) * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b) =
      Finsupp.single (bicycMul p q) (a₁ * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b) +
      Finsupp.single (bicycMul p q) (a₂ * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b) :=
    fun q b ↦ by rw [add_mul, Finsupp.single_add]
  simp_rw [h1]; exact Finsupp.sum_add

lemma zero_mul' (f : ToeplitzPoly A α) : 0 * f = 0 := by
  refine ext ?_
  change (0 : (ℕ × ℕ) →₀ A).sum (fun p a ↦ f.toFinsupp.sum fun q b ↦
    Finsupp.single (bicycMul p q) (a * autPow α ((p.1 : ℤ) - (p.2 : ℤ)) b)) = 0
  exact Finsupp.sum_zero_index

lemma mul_zero' (f : ToeplitzPoly A α) : f * 0 = 0 :=
  ext (by change f.toFinsupp.sum (fun _ _ ↦ (0 : (ℕ × ℕ) →₀ A).sum _) = 0; simp)

lemma mul_assoc' (f g h : ToeplitzPoly A α) : f * g * h = f * (g * h) := by
  induction f using induction_linear with
  | h0 => simp only [zero_mul']
  | hadd f₁ f₂ ih₁ ih₂ => simp only [right_distrib', ih₁, ih₂]
  | hs i j a =>
    induction g using induction_linear with
    | h0 => simp only [mul_zero', zero_mul']
    | hadd g₁ g₂ ih₁ ih₂ => simp only [left_distrib', right_distrib', ih₁, ih₂]
    | hs k l b =>
      induction h using induction_linear with
      | h0 => simp only [mul_zero']
      | hadd h₁ h₂ ih₁ ih₂ => simp only [left_distrib', ih₁, ih₂]
      | hs r s c =>
        simp only [single_mul_single, map_mul, ← autPow_add, mul_assoc]
        have hba := bicycMul_assoc (i, j) (k, l) (r, s)
        have h1 : i + (k - j) + (r - (l + (j - k))) = i + (k + (r - l) - j) :=
          congrArg Prod.fst hba
        have h2 : s + (l + (j - k) - r) = s + (l - r) + (j - (k + (r - l))) :=
          congrArg Prod.snd hba
        have h3 : ((i + (k - j) : ℕ) : ℤ) - ((l + (j - k) : ℕ) : ℤ) =
            ((i : ℤ) - (j : ℤ)) + ((k : ℤ) - (l : ℤ)) := bicycMul_diff (i, j) (k, l)
        rw [h1, h2, h3]

lemma one_mul' (f : ToeplitzPoly A α) : 1 * f = f := by
  induction f using induction_linear with
  | h0 => exact mul_zero' 1
  | hadd f₁ f₂ ih₁ ih₂ => rw [left_distrib', ih₁, ih₂]
  | hs k l b =>
    change single (α := α) 0 0 1 * single k l b = single k l b; rw [single_mul_single]; simp

lemma mul_one' (f : ToeplitzPoly A α) : f * 1 = f := by
  induction f using induction_linear with
  | h0 => exact zero_mul' 1
  | hadd f₁ f₂ ih₁ ih₂ => rw [right_distrib', ih₁, ih₂]
  | hs i j a =>
    change single (α := α) i j a * single 0 0 1 = single i j a; rw [single_mul_single]; simp

/-- Unital ring structure on `ToeplitzPoly A α`. -/
instance instRing : Ring (ToeplitzPoly A α) where
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

lemma smul_mul_assoc' (c : ℂ) (f g : ToeplitzPoly A α) :
    (c • f) * g = c • (f * g) := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp only [smul_add, add_mul, ih₁, ih₂]
  | hs i j a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, smul_add, ih₁, ih₂]
    | hs k l b =>
      rw [← single_smul, single_mul_single, single_mul_single, smul_mul_assoc, single_smul]

lemma mul_smul_comm' (c : ℂ) (f g : ToeplitzPoly A α) :
    f * (c • g) = c • (f * g) := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, smul_add, ih₁, ih₂]
  | hs i j a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ ih₁ ih₂ => simp only [smul_add, mul_add, ih₁, ih₂]
    | hs k l b =>
      rw [← single_smul, single_mul_single, single_mul_single, map_smul, mul_smul_comm, single_smul]

/-- Complex algebra structure on `ToeplitzPoly A α`. -/
instance instAlgebra : Algebra ℂ (ToeplitzPoly A α) :=
  Algebra.ofModule smul_mul_assoc' mul_smul_comm'

lemma star_add' (f g : ToeplitzPoly A α) : star (f + g) = star f + star g := by
  refine ext ?_
  change (f.toFinsupp + g.toFinsupp).sum (fun p a ↦
    Finsupp.single (p.2, p.1) (autPow α ((p.2 : ℤ) - (p.1 : ℤ)) (star a))) = _
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [star_add, map_add, Finsupp.single_add])

lemma star_zero' : star (0 : ToeplitzPoly A α) = 0 := by
  refine ext ?_
  change (0 : (ℕ × ℕ) →₀ A).sum (fun p a ↦
    Finsupp.single (p.2, p.1) (autPow α ((p.2 : ℤ) - (p.1 : ℤ)) (star a))) = 0
  exact Finsupp.sum_zero_index

/-- Star-ring structure on `ToeplitzPoly A α`. -/
instance instStarRing : StarRing (ToeplitzPoly A α) where
  star_involutive f := by
    induction f using induction_linear with
    | h0 => simp [star_zero']
    | hadd f₁ f₂ ih₁ ih₂ => rw [star_add', star_add', ih₁, ih₂]
    | hs i j a =>
      rw [star_single, star_single, map_star, ← autPow_add]
      have h0 : ((i : ℤ) - (j : ℤ)) + ((j : ℤ) - (i : ℤ)) = 0 := by ring
      rw [h0, autPow_zero]; simp
  star_mul f g := by
    induction f using induction_linear with
    | h0 => simp [star_zero']
    | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, mul_add, star_add', ih₁, ih₂]
    | hs i j a =>
      induction g using induction_linear with
      | h0 => simp [star_zero']
      | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, add_mul, star_add', ih₁, ih₂]
      | hs k l b =>
        rw [single_mul_single, star_single, star_single, star_single, single_mul_single,
          star_mul, map_mul, ← map_star, ← autPow_add, ← autPow_add]
        have h1 : ((l + (j - k) : ℕ) : ℤ) - ((i + (k - j) : ℕ) : ℤ) =
            ((l : ℤ) - (k : ℤ)) + ((j : ℤ) - (i : ℤ)) := by omega
        have h2 : ((l : ℤ) - (k : ℤ)) + ((j : ℤ) - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) =
            (l : ℤ) - (k : ℤ) := by ring
        rw [h1, h2]
  star_add := star_add'

/-- Complex star-module structure on `ToeplitzPoly A α`. -/
instance instStarModule : StarModule ℂ (ToeplitzPoly A α) where
  star_smul c f := by
    induction f using induction_linear with
    | h0 => simp
    | hadd f₁ f₂ ih₁ ih₂ => simp only [smul_add, star_add, ih₁, ih₂]
    | hs i j a =>
      rw [← single_smul, star_single, star_single, star_smul, map_smul, single_smul]

/-- The $\ell^1$ bounding function on `ToeplitzPoly A α`. -/
def l1Bound (f : ToeplitzPoly A α) : ℝ :=
  ∑ p ∈ f.toFinsupp.support, ‖f.toFinsupp p‖

lemma l1Bound_nonneg (f : ToeplitzPoly A α) : 0 ≤ l1Bound f :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

lemma eq_sum_single (f : ToeplitzPoly A α) :
    f = ∑ p ∈ f.toFinsupp.support, single p.1 p.2 (f.toFinsupp p) := by
  refine ext ?_
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ToeplitzPoly A α),
      (∑ p ∈ s, g p).toFinsupp = ∑ p ∈ s, (g p).toFinsupp := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hsum]; exact (Finsupp.sum_single f.toFinsupp).symm

/-- Universal algebraic homomorphism from `ToeplitzPoly A α` determined by an isometric
covariant pair `(ρ, V)`. -/
def liftAlg {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) : ToeplitzPoly A α →⋆ₐ[ℂ] D := by
  have hcov_star : ∀ a, star V * ρ a = ρ (α.symm a) * star V := fun a ↦ by
    have h := congrArg star (hcov (star (α.symm a)))
    simp only [star_mul, ← map_star, α.apply_symm_apply, star_star] at h
    exact h.symm
  have hcov_pow : ∀ (i : ℕ) (a : A), V ^ i * ρ a = ρ (autPow α i a) * V ^ i := fun i a ↦ by
    induction i generalizing a with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_assoc, hcov, ← mul_assoc, ih, mul_assoc, Nat.cast_add, Nat.cast_one,
        autPow_add, autPow_one]
  have hcov_spow : ∀ (j : ℕ) (a : A),
      star V ^ j * ρ a = ρ (autPow α (-(j : ℤ)) a) * star V ^ j := fun j a ↦ by
    induction j generalizing a with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, hcov_star, ← mul_assoc, ih, mul_assoc, Nat.cast_add, Nat.cast_one,
        neg_add, autPow_add, autPow_neg_one]
  have hspow_pow : ∀ j k : ℕ,
      star V ^ j * V ^ k = V ^ (k - j) * star V ^ (j - k) := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (star V) V, hV, one_mul,
          ih k, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
  let φ : ToeplitzPoly A α → D := fun f ↦
    f.toFinsupp.sum fun p a ↦ ρ a * V ^ p.1 * star V ^ p.2
  have hφ_single : ∀ i j a, φ (single i j a) = ρ a * V ^ i * star V ^ j := fun i j a ↦
    Finsupp.sum_single_index (by simp)
  have hφ_add : ∀ f g, φ (f + g) = φ f + φ g := fun f g ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
  have hφ_zero : φ 0 = 0 := Finsupp.sum_zero_index
  refine
    { toFun := φ
      map_one' := by change φ (single 0 0 1) = 1; rw [hφ_single]; simp
      map_zero' := hφ_zero
      map_add' := hφ_add
      commutes' := fun c ↦ by
        change φ (c • single 0 0 1) = algebraMap ℂ D c
        rw [← single_smul, hφ_single, map_smul, map_one, pow_zero, pow_zero, mul_one, mul_one,
          Algebra.algebraMap_eq_smul_one]
      map_mul' := fun f g ↦ by
        induction f using induction_linear with
        | h0 => simp [hφ_zero]
        | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, hφ_add, ih₁, ih₂]
        | hs i j a =>
          induction g using induction_linear with
          | h0 => simp [hφ_zero]
          | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, hφ_add, ih₁, ih₂]
          | hs k l b =>
            rw [single_mul_single, hφ_single, hφ_single, hφ_single]
            calc ρ (a * autPow α ((i : ℤ) - (j : ℤ)) b) * V ^ (i + (k - j)) *
                    star V ^ (l + (j - k))
                = ρ a * ρ (autPow α ((i : ℤ) - (j : ℤ)) b) * (V ^ i * V ^ (k - j)) *
                    (star V ^ (j - k) * star V ^ l) := by
                  rw [map_mul, pow_add, Nat.add_comm l (j - k), pow_add]
              _ = ρ a * (ρ (autPow α ((i : ℤ) - (j : ℤ)) b) * V ^ i) *
                    (V ^ (k - j) * star V ^ (j - k)) * star V ^ l := by
                  simp only [mul_assoc]
              _ = ρ a * (V ^ i * ρ (autPow α (-(j : ℤ)) b)) *
                    (star V ^ j * V ^ k) * star V ^ l := by
                  rw [hspow_pow, hcov_pow, ← autPow_add, sub_eq_add_neg]
              _ = ρ a * V ^ i * (ρ (autPow α (-(j : ℤ)) b) * star V ^ j) *
                    V ^ k * star V ^ l := by simp only [mul_assoc]
              _ = ρ a * V ^ i * (star V ^ j * ρ b) * V ^ k * star V ^ l := by
                  rw [← hcov_spow]
              _ = (ρ a * V ^ i * star V ^ j) * (ρ b * V ^ k * star V ^ l) := by
                  simp only [mul_assoc]
      map_star' := fun f ↦ by
        induction f using induction_linear with
        | h0 => simp [hφ_zero]
        | hadd f₁ f₂ ih₁ ih₂ => simp only [star_add, hφ_add, ih₁, ih₂]
        | hs i j a =>
          rw [star_single, hφ_single, hφ_single, star_mul, star_mul, star_pow, star_star]
          calc ρ (autPow α ((j : ℤ) - (i : ℤ)) (star a)) * V ^ j * star V ^ i
              = (ρ (autPow α ((j : ℤ) + -(i : ℤ)) (star a)) * V ^ j) * star V ^ i := by
                rw [sub_eq_add_neg]
            _ = (V ^ j * ρ (autPow α (-(i : ℤ)) (star a))) * star V ^ i := by
                rw [autPow_add, ← hcov_pow]
            _ = V ^ j * (ρ (autPow α (-(i : ℤ)) (star a)) * star V ^ i) := by rw [mul_assoc]
            _ = V ^ j * (star V ^ i * ρ (star a)) := by rw [← hcov_spow]
            _ = V ^ j * (star V ^ i * star (ρ a)) := by rw [map_star]
            _ = V ^ j * (star (V ^ i) * star (ρ a)) := by rw [star_pow] }

lemma liftAlg_single {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) (i j : ℕ) (a : A) :
    liftAlg ρ V hV hcov (single i j a) = ρ a * V ^ i * star V ^ j := by
  change (Finsupp.single (i, j) a).sum (fun p b ↦ ρ b * V ^ p.1 * star V ^ p.2) = _
  exact Finsupp.sum_single_index (by simp)

lemma liftAlg_norm_le {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) (f : ToeplitzPoly A α) :
    ‖liftAlg ρ V hV hcov f‖ ≤ l1Bound f := by
  have hone : ‖(1 : D)‖ ≤ 1 := by
    have hsq : ‖(1 : D)‖ * ‖(1 : D)‖ = ‖(1 : D)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
    nlinarith [norm_nonneg (1 : D)]
  have hnorm_V : ‖V‖ ≤ 1 := by
    have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hV]; exact hone
    nlinarith [norm_nonneg V]
  have hnorm_pow : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 := fun n ↦ by
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (V ^ n), norm_nonneg V])
  have hnorm_spow : ∀ n : ℕ, ‖star V ^ n‖ ≤ 1 := fun n ↦ by
    rw [← star_pow, norm_star]; exact hnorm_pow n
  change ‖∑ p ∈ f.toFinsupp.support, ρ (f.toFinsupp p) * V ^ p.1 * star V ^ p.2‖ ≤
    ∑ p ∈ f.toFinsupp.support, ‖f.toFinsupp p‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hρ : ‖ρ (f.toFinsupp p)‖ ≤ ‖f.toFinsupp p‖ := NonUnitalStarAlgHom.norm_apply_le ρ _
  have h1 : ‖ρ (f.toFinsupp p) * V ^ p.1‖ ≤ ‖f.toFinsupp p‖ :=
    (norm_mul_le _ _).trans (by nlinarith [hnorm_pow p.1, norm_nonneg (ρ (f.toFinsupp p))])
  exact (norm_mul_le _ _).trans
    (by nlinarith [hnorm_spow p.2, norm_nonneg (ρ (f.toFinsupp p) * V ^ p.1)])

end ToeplitzPoly

/-- The Pimsner–Voiculescu Toeplitz extension $\mathcal{T}(A, \alpha)$, in the same universe `u`
as `A`. -/
abbrev ToeplitzExt (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) : Type u :=
  EnvelopingCStar (ToeplitzPoly A α) ToeplitzPoly.l1Bound ToeplitzPoly.l1Bound_nonneg

namespace ToeplitzExt

/-- Canonical unital $\ast$-homomorphism $\iota : A \to \mathcal{T}(A, \alpha)$. -/
def ofA (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] ToeplitzExt A α where
  toFun a := EnvelopingCStar.of (ToeplitzPoly.single (α := α) 0 0 a)
  map_one' := map_one EnvelopingCStar.of
  map_mul' a b := by rw [← map_mul, ToeplitzPoly.single_mul_single]; simp
  map_zero' := by rw [ToeplitzPoly.single_zero, map_zero]
  map_add' a b := by rw [ToeplitzPoly.single_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ToeplitzPoly.single_smul, map_smul]
    change c • EnvelopingCStar.of (1 : ToeplitzPoly A α) = _
    rw [map_one, Algebra.algebraMap_eq_smul_one]
  map_star' a := by rw [← map_star, ToeplitzPoly.star_single]; simp

/-- Canonical implementing isometry $v \in \mathcal{T}(A, \alpha)$. -/
def isometryV (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) : ToeplitzExt A α :=
  EnvelopingCStar.of (ToeplitzPoly.single (α := α) 1 0 1)

lemma isometryV_star_mul {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    star (isometryV A α) * isometryV A α = 1 := by
  rw [isometryV, ← map_star, ← map_mul, ToeplitzPoly.star_single, ToeplitzPoly.single_mul_single]
  simp only [star_one, map_one, mul_one, Nat.sub_self, add_zero]
  exact map_one EnvelopingCStar.of

lemma isometryV_mul_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    isometryV A α * ofA A α a = ofA A α (α a) * isometryV A α := by
  change EnvelopingCStar.of (ToeplitzPoly.single 1 0 1) *
      EnvelopingCStar.of (ToeplitzPoly.single 0 0 a) =
    EnvelopingCStar.of (ToeplitzPoly.single 0 0 (α a)) *
      EnvelopingCStar.of (ToeplitzPoly.single 1 0 1)
  rw [← map_mul, ← map_mul, ToeplitzPoly.single_mul_single, ToeplitzPoly.single_mul_single]
  simp

lemma star_isometryV_mul_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    star (isometryV A α) * ofA A α a = ofA A α (α.symm a) * star (isometryV A α) := by
  have h := congrArg star (isometryV_mul_ofA (α := α) (star (α.symm a)))
  simp only [star_mul, ← map_star, α.apply_symm_apply, star_star] at h
  exact h.symm

/-- Universal property of $\mathcal{T}(A, \alpha)$ into any $C^*$-algebra `D`. -/
def lift {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) : ToeplitzExt A α →⋆ₐ[ℂ] D :=
  EnvelopingCStar.lift (ToeplitzPoly.liftAlg ρ V hV hcov)
    (ToeplitzPoly.liftAlg_norm_le ρ V hV hcov)

@[simp] lemma lift_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) (a : A) :
    lift ρ V hV hcov (ofA A α a) = ρ a := by
  rw [lift, ofA]
  change EnvelopingCStar.lift _ _ (EnvelopingCStar.of (ToeplitzPoly.single 0 0 a)) = ρ a
  rw [EnvelopingCStar.lift_of, ToeplitzPoly.liftAlg_single]; simp

@[simp] lemma lift_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w}
    [CStarAlgebra D] (ρ : A →⋆ₐ[ℂ] D) (V : D) (hV : star V * V = 1)
    (hcov : ∀ a, V * ρ a = ρ (α a) * V) : lift ρ V hV hcov (isometryV A α) = V := by
  rw [lift, isometryV, EnvelopingCStar.lift_of, ToeplitzPoly.liftAlg_single]; simp

lemma of_single {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (i j : ℕ) (a : A) :
    EnvelopingCStar.of (B := ToeplitzPoly.l1Bound) (hB := ToeplitzPoly.l1Bound_nonneg)
      (ToeplitzPoly.single (α := α) i j a) =
      ofA A α a * isometryV A α ^ i * star (isometryV A α) ^ j := by
  have hpow : ∀ k : ℕ,
      EnvelopingCStar.of (B := ToeplitzPoly.l1Bound) (hB := ToeplitzPoly.l1Bound_nonneg)
        (ToeplitzPoly.single (α := α) k 0 1) = isometryV A α ^ k := fun k ↦ by
    induction k with
    | zero => exact map_one EnvelopingCStar.of
    | succ k ih =>
      rw [pow_succ, ← ih, isometryV, ← map_mul, ToeplitzPoly.single_mul_single]; simp
  have hspow : ∀ k : ℕ,
      EnvelopingCStar.of (B := ToeplitzPoly.l1Bound) (hB := ToeplitzPoly.l1Bound_nonneg)
        (ToeplitzPoly.single (α := α) 0 k 1) = star (isometryV A α) ^ k := fun k ↦ by
    induction k with
    | zero => exact map_one EnvelopingCStar.of
    | succ k ih =>
      rw [pow_succ', ← ih, isometryV, ← map_star, ← map_mul,
        ToeplitzPoly.star_single, ToeplitzPoly.single_mul_single]; simp
  have hsplit : ToeplitzPoly.single (α := α) i j a =
      ToeplitzPoly.single 0 0 a * ToeplitzPoly.single i 0 1 * ToeplitzPoly.single 0 j 1 := by
    rw [ToeplitzPoly.single_mul_single, ToeplitzPoly.single_mul_single]; simp
  rw [hsplit, map_mul, map_mul, hpow i, hspow j]; rfl

lemma hom_ext {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} {D : Type w} [CStarAlgebra D]
    {φ ψ : ToeplitzExt A α →⋆ₐ[ℂ] D}
    (hA : ∀ a, φ (ofA A α a) = ψ (ofA A α a))
    (hV : φ (isometryV A α) = ψ (isometryV A α)) : φ = ψ := by
  refine EnvelopingCStar.hom_ext fun f ↦ ?_
  rw [ToeplitzPoly.eq_sum_single f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [of_single, map_mul, map_mul, map_mul, map_mul, hA, map_pow, map_pow, map_pow, map_pow,
    map_star, map_star, hV]

/-- Functoriality of $\mathcal{T}(A, \alpha)$ for an equivariant unital $\ast$-homomorphism. -/
def map {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt B β :=
  lift ((ofA B β).comp f) (isometryV B β) isometryV_star_mul fun a ↦ by
    simp only [StarAlgHom.comp_apply, isometryV_mul_ofA, hf]

@[simp] lemma map_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) (a : A) :
    map f hf (ofA A α a) = ofA B β (f a) := lift_ofA _ _ _ _ a

@[simp] lemma map_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type w} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    map f hf (isometryV A α) = isometryV B β := lift_isometryV _ _ _ _

/-- Extension of $\alpha$ to a $\ast$-automorphism $\hat\alpha$ of $\mathcal{T}(A, \alpha)$ fixing
`isometryV`. -/
def extendAut (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α ≃⋆ₐ[ℂ] ToeplitzExt A α := by
  let f : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α :=
    lift ((ofA A α).comp α.toStarAlgHom) (isometryV A α) isometryV_star_mul fun a ↦ by
      simp [isometryV_mul_ofA]
  let g : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α :=
    lift ((ofA A α).comp α.symm.toStarAlgHom) (isometryV A α) isometryV_star_mul fun a ↦ by
      simp [isometryV_mul_ofA, α.apply_symm_apply, α.symm_apply_apply]
  have hfg : f.comp g = StarAlgHom.id ℂ (ToeplitzExt A α) :=
    hom_ext (fun a ↦ by simp [f, g]) (by simp [f, g])
  have hgf : g.comp f = StarAlgHom.id ℂ (ToeplitzExt A α) :=
    hom_ext (fun a ↦ by simp [f, g]) (by simp [f, g])
  exact
    { toFun := f, invFun := g
      left_inv := fun x ↦ congrArg (fun h : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α ↦ h x) hgf
      right_inv := fun x ↦ congrArg (fun h : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α ↦ h x) hfg
      map_mul' := map_mul f, map_add' := map_add f, map_smul' := map_smul f
      map_star' := map_star f }

@[simp] lemma extendAut_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    extendAut A α (ofA A α a) = ofA A α (α a) := lift_ofA _ _ _ _ a

@[simp] lemma extendAut_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    extendAut A α (isometryV A α) = isometryV A α := lift_isometryV _ _ _ _

@[simp] lemma extendAut_symm_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    (extendAut A α).symm (ofA A α a) = ofA A α (α.symm a) := lift_ofA _ _ _ _ a

@[simp] lemma extendAut_symm_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    (extendAut A α).symm (isometryV A α) = isometryV A α := lift_isometryV _ _ _ _

/-- The non-unital shift endomorphism $\beta(x) = v \hat\alpha^{-1}(x) v^*$ on
$\mathcal{T}(A, \alpha)$. -/
def shiftEndo (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α →⋆ₙₐ[ℂ] ToeplitzExt A α where
  toFun x := isometryV A α * (extendAut A α).symm x * star (isometryV A α)
  map_smul' c x := by simp
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  map_mul' x y := by
    rw [map_mul]
    calc isometryV A α * ((extendAut A α).symm x * (extendAut A α).symm y) *
            star (isometryV A α)
        = isometryV A α * (extendAut A α).symm x * (star (isometryV A α) * isometryV A α) *
            (extendAut A α).symm y * star (isometryV A α) := by
          rw [isometryV_star_mul, mul_one]; simp only [mul_assoc]
      _ = (isometryV A α * (extendAut A α).symm x * star (isometryV A α)) *
            (isometryV A α * (extendAut A α).symm y * star (isometryV A α)) := by
          simp only [mul_assoc]
  map_star' x := by simp [star_mul, mul_assoc, map_star]

lemma shiftEndo_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    shiftEndo A α (ofA A α a) = ofA A α a * (isometryV A α * star (isometryV A α)) := by
  change isometryV A α * (extendAut A α).symm (ofA A α a) * star (isometryV A α) = _
  rw [extendAut_symm_ofA, isometryV_mul_ofA, α.apply_symm_apply, mul_assoc]

lemma shiftEndo_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    shiftEndo A α (isometryV A α) =
      isometryV A α * isometryV A α * star (isometryV A α) := by
  change isometryV A α * (extendAut A α).symm (isometryV A α) * star (isometryV A α) = _
  rw [extendAut_symm_isometryV]

end ToeplitzExt

end ToeplitzExt

/-! ### 2. Unilateral shift, block-matrix compact representation, and Fock representation -/

section FockSpace

universe u

/-- Hilbert space $\ell^2(\mathbb{N}, H)$. -/
abbrev SeqHilb (H : Type u) [NormedAddCommGroup H] := lp (fun _ : ℕ ↦ H) 2

/-- Unilateral right shift on $\ell^2(\mathbb{N}, H)$. -/
def shiftOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    SeqHilb H →L[ℂ] SeqHilb H := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : ∀ ξ : SeqHilb H,
      Memℓp (fun n : ℕ ↦ match n with | 0 => (0 : H) | n + 1 => ξ n) 2 := fun ξ ↦ by
    rw [memℓp_gen_iff hpos, ← summable_nat_add_iff 1]
    simpa only [Nat.add_eq] using (memℓp_gen_iff hpos).mp ξ.memℓp
  let f : SeqHilb H →ₗ[ℂ] SeqHilb H :=
    { toFun := fun ξ ↦ ⟨fun n ↦ match n with | 0 => 0 | n + 1 => ξ n, hmem ξ⟩
      map_add' := fun _ _ ↦ by
        ext n; cases n with | zero => exact (add_zero _).symm | succ _ => rfl
      map_smul' := fun c _ ↦ by
        ext n; cases n with | zero => exact (smul_zero c).symm | succ _ => rfl }
  refine f.mkContinuous 1 fun ξ ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
  rw [((memℓp_gen_iff hpos).mp (f ξ).memℓp).tsum_eq_zero_add]
  have h0 : ‖(f ξ : ℕ → H) 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    change ‖(0 : H)‖ ^ (2 : ℝ≥0∞).toReal = 0; simp
  rw [h0, zero_add]; rfl

/-- Left shift (adjoint of `shiftOp`) on $\ell^2(\mathbb{N}, H)$. -/
def shiftAdjOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    SeqHilb H →L[ℂ] SeqHilb H := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : ∀ ξ : SeqHilb H, Memℓp (fun n : ℕ ↦ ξ (n + 1)) 2 := fun ξ ↦ by
    rw [memℓp_gen_iff hpos]; exact (summable_nat_add_iff 1).mpr ((memℓp_gen_iff hpos).mp ξ.memℓp)
  let f : SeqHilb H →ₗ[ℂ] SeqHilb H :=
    { toFun := fun ξ ↦ ⟨fun n ↦ ξ (n + 1), hmem ξ⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
  refine f.mkContinuous 1 fun ξ ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
    (by norm_num)
  rw [((memℓp_gen_iff hpos).mp ξ.memℓp).tsum_eq_zero_add]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma shiftOp_apply_zero (ξ : SeqHilb H) : shiftOp H ξ 0 = 0 := rfl

lemma shiftOp_apply_succ (ξ : SeqHilb H) (n : ℕ) : shiftOp H ξ (n + 1) = ξ n := rfl

lemma shiftAdjOp_apply (ξ : SeqHilb H) (n : ℕ) : shiftAdjOp H ξ n = ξ (n + 1) := rfl

lemma shiftOp_single (n : ℕ) (v : H) :
    shiftOp H (lp.single 2 n v) = lp.single 2 (n + 1) v := by
  ext m
  cases m with
  | zero =>
    rw [shiftOp_apply_zero]
    exact (lp.single_apply_ne (E := fun _ : ℕ ↦ H) 2 (n + 1) v (Nat.zero_ne_add_one n)).symm
  | succ m =>
    rw [shiftOp_apply_succ, lp.single_apply, lp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

lemma shiftOp_pow_single (i n : ℕ) (v : H) :
    (shiftOp H ^ i) (lp.single 2 n v) = lp.single 2 (n + i) v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    change shiftOp H ((shiftOp H ^ i) (lp.single 2 n v)) = lp.single 2 (n + (i + 1)) v
    rw [ih, shiftOp_single, ← Nat.add_assoc]

variable [CompleteSpace H]

lemma star_shiftOp : star (shiftOp H) = shiftAdjOp H := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (shiftAdjOp H) (shiftOp H)).mpr fun ξ η ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsumm : Summable (fun n : ℕ ↦ ⟪ξ n, shiftOp H η n⟫_ℂ) :=
    lp.summable_inner ξ (shiftOp H η)
  rw [hsumm.tsum_eq_zero_add]
  simp only [shiftOp_apply_zero, inner_zero_right, zero_add, shiftOp_apply_succ, shiftAdjOp_apply]

lemma star_shiftOp_mul_shiftOp : star (shiftOp H) * shiftOp H = 1 := by
  ext ξ n; rw [star_shiftOp]; rfl

lemma star_shiftOp_pow_apply (j : ℕ) (ξ : SeqHilb H) (n : ℕ) :
    ((star (shiftOp H) ^ j) ξ) n = ξ (n + j) := by
  induction j generalizing ξ n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    change ((star (shiftOp H) ^ j) (star (shiftOp H) ξ)) n = ξ (n + (j + 1))
    rw [ih, star_shiftOp, shiftAdjOp_apply, Nat.add_assoc]

lemma one_sub_shiftOp_mul_star_apply (ξ : SeqHilb H) :
    ((1 - shiftOp H * star (shiftOp H)) ξ) = lp.single (E := fun _ : ℕ ↦ H) 2 0 (ξ 0) := by
  ext n
  cases n with
  | zero => simp [star_shiftOp, shiftOp_apply_zero]
  | succ n => simp [star_shiftOp, shiftOp_apply_succ, shiftAdjOp_apply]

/-- Single matrix-unit operator `ξ ↦ lp.single 2 i (ρ a (ξ j))` on $\ell^2(\mathbb{N}, H)$. -/
def matUnitOp {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (i j : ℕ) (a : A) : SeqHilb H →L[ℂ] SeqHilb H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ lp.single (E := fun _ : ℕ ↦ H) 2 i (ρ a (ξ j))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
    ‖ρ a‖
    fun ξ ↦ by
      change ‖lp.single (E := fun _ : ℕ ↦ H) 2 i (ρ a (ξ j))‖ ≤ ‖ρ a‖ * ‖ξ‖
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      exact (ContinuousLinearMap.le_opNorm (ρ a) (ξ j)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) ξ j) (norm_nonneg _))

lemma matUnitOp_apply {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (i j : ℕ) (a : A) (ξ : SeqHilb H) :
    matUnitOp ρ i j a ξ = lp.single (E := fun _ : ℕ ↦ H) 2 i (ρ a (ξ j)) := rfl

/-- Block-matrix $\ast$-representation `CompactStabilization A →⋆ₙₐ[ℂ] (SeqHilb H →L[ℂ] SeqHilb H)`
associated to `ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
def compactRep {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabilization A →⋆ₙₐ[ℂ] (SeqHilb H →L[ℂ] SeqHilb H) :=
  CompactStabilization.liftOfSingle (matUnitOp ρ)
    (fun _ _ _ _ ↦ by ext ξ m; simp [matUnitOp_apply, map_add])
    (fun _ _ _ _ ↦ by ext ξ m; simp [matUnitOp_apply, map_smul])
    (fun i j k l a b ↦ by
      ext ξ m
      change (matUnitOp ρ i j a (matUnitOp ρ k l b ξ)) m = _
      rw [matUnitOp_apply, matUnitOp_apply]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, lp.single_apply_self, matUnitOp_apply, map_mul]; rfl
      · simp only [hjk, ↓reduceIte, lp.single_apply_ne (E := fun _ : ℕ ↦ H) 2 k _ hjk, map_zero,
          lp.single_zero]; rfl)
    (fun i j a ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine ((ContinuousLinearMap.eq_adjoint_iff (matUnitOp ρ j i (star a))
        (matUnitOp ρ i j a)).mpr fun ξ η ↦ ?_).symm
      rw [matUnitOp_apply, matUnitOp_apply, lp.inner_single_left, lp.inner_single_right,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star])

@[simp] lemma compactRep_single {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (i j : ℕ) (a : A) :
    compactRep ρ (CompactStabilization.single A i j a) = matUnitOp ρ i j a :=
  CompactStabilization.liftOfSingle_single _ _ _ _ _ i j a

/-- If `ρ` is injective on unital `A`, then `compactRep ρ` is injective on
`CompactStabilization A`. -/
lemma compactRep_injective {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ) :
    Function.Injective (compactRep ρ) := by
  have hcorner : ∀ (y : CompactStabilization A) (i j : ℕ), ∃ a : A,
      CompactStabilization.single A 0 i 1 * y * CompactStabilization.single A j 0 1 =
        CompactStabilization.cornerToCompact A a := fun y i j ↦ by
    have hcl : IsClosed (Set.range (CompactStabilization.cornerToCompact A)) :=
      NonUnitalStarAlgHom.isClosed_setRange _
    let g : CompactStabilization A → CompactStabilization A := fun z ↦
      CompactStabilization.single A 0 i 1 * z * CompactStabilization.single A j 0 1
    have hkill : ∀ (p : ℕ × ℕ) (a : A), p ≠ (i, j) →
        CompactStabilization.single A 0 i 1 * CompactStabilization.single A p.1 p.2 a *
          CompactStabilization.single A j 0 1 = 0 := fun p a hpne ↦ by
      rw [CompactStabilization.single_mul_single]
      split_ifs with hi
      · rw [CompactStabilization.single_mul_single]
        split_ifs with hj
        · exact absurd (Prod.ext hi.symm hj) hpne
        · rfl
      · rw [zero_mul]
    have hmem : y ∈ g ⁻¹' Set.range (CompactStabilization.cornerToCompact A) := by
      induction y using UniformSpace.Completion.induction_on with
      | hp => exact hcl.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      | ih X =>
        refine ⟨X.toFinsupp (i, j), ?_⟩
        change CompactStabilization.cornerToCompact A (X.toFinsupp (i, j)) =
          CompactStabilization.single A 0 i 1 * CompactStabilization.ofFinMat A X *
            CompactStabilization.single A j 0 1
        rw [CompactStabilization.cornerToCompact_apply]
        conv_rhs => rw [FinMat.sum_single X, map_sum, Finset.mul_sum, Finset.sum_mul]
        by_cases hmem : (i, j) ∈ X.toFinsupp.support
        · rw [Finset.sum_eq_single (i, j)]
          · change CompactStabilization.single A 0 0 (X.toFinsupp (i, j)) =
              CompactStabilization.single A 0 i 1 *
                CompactStabilization.single A i j (X.toFinsupp (i, j)) *
                CompactStabilization.single A j 0 1
            simp [CompactStabilization.single_mul_single]
          · intro p _ hpne; exact hkill p (X.toFinsupp p) hpne
          · intro hni; exact absurd hmem hni
        · rw [Finsupp.notMem_support_iff.mp hmem, CompactStabilization.single_zero]
          exact (Finset.sum_eq_zero fun p hp ↦
            hkill p (X.toFinsupp p) (fun heq ↦ hmem (heq ▸ hp))).symm
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha.symm⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hblock_zero : ∀ i j : ℕ,
      CompactStabilization.single A i i 1 * x * CompactStabilization.single A j j 1 = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := hcorner x i j
    have ha0 : a = 0 := by
      have hmap := congrArg (compactRep ρ) ha
      rw [map_mul, map_mul, hx, mul_zero, zero_mul, CompactStabilization.cornerToCompact_apply,
        compactRep_single] at hmap
      apply hρ
      rw [map_zero]
      ext v
      have hv := congrArg
        (fun T : SeqHilb H →L[ℂ] SeqHilb H ↦ (T (lp.single (E := fun _ : ℕ ↦ H) 2 0 v)) 0) hmap
      simp only [matUnitOp_apply, lp.single_apply_self] at hv
      exact hv.symm
    rw [ha0, map_zero] at ha
    calc CompactStabilization.single A i i 1 * x * CompactStabilization.single A j j 1
        = CompactStabilization.single A i 0 1 *
            (CompactStabilization.single A 0 i 1 * x * CompactStabilization.single A j 0 1) *
            CompactStabilization.single A 0 j 1 := by
          simp only [← mul_assoc]; simp [CompactStabilization.single_mul_single]
          simp only [mul_assoc]; simp [CompactStabilization.single_mul_single]
      _ = 0 := by rw [ha, mul_zero, zero_mul]
  let P : ℕ → CompactStabilization A := fun N ↦
    ∑ i ∈ Finset.range N, CompactStabilization.single A i i 1
  have hP_proj : ∀ N, IsStarProjection (P N) := fun N ↦
    { isIdempotentElem := by
        change P N * P N = P N
        simp only [P, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [CompactStabilization.single_mul_single]
        · intro j _ hji; simp [CompactStabilization.single_mul_single, hji]
        · intro hni; exact absurd hi hni
      isSelfAdjoint := by
        rw [IsSelfAdjoint, star_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [CompactStabilization.star_single, star_one] }
  have hP_norm : ∀ N, ‖P N‖ ≤ 1 := fun N ↦ by
    have hsq : ‖P N‖ * ‖P N‖ ≤ ‖P N‖ := by
      rw [← CStarRing.norm_star_mul_self, (hP_proj N).isSelfAdjoint.star_eq,
        (hP_proj N).isIdempotentElem.eq]
    nlinarith [norm_nonneg (P N)]
  have hPxP_zero : ∀ N, P N * x * P N = 0 := fun N ↦ by
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hblock_zero j i
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg x)
  rw [zero_add]
  obtain ⟨X, hX⟩ :=
    (UniformSpace.Completion.denseRange_coe (α := FinMat A)).exists_dist_lt x
      (by linarith : 0 < ε / 3)
  have hX' : ‖CompactStabilization.ofFinMat A X - x‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]; exact hX
  let N := X.bound
  have hPX_single : ∀ i j : ℕ, i < N → j < N → ∀ a : A,
      P N * CompactStabilization.single A i j a * P N = CompactStabilization.single A i j a := by
    intro i j hi hj a
    have hL : P N * CompactStabilization.single A i j a = CompactStabilization.single A i j a := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · simp [CompactStabilization.single_mul_single]
      · intro r _ hri; simp [CompactStabilization.single_mul_single, hri]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    rw [hL, Finset.mul_sum, Finset.sum_eq_single j]
    · simp [CompactStabilization.single_mul_single]
    · intro r _ hrj; simp [CompactStabilization.single_mul_single, Ne.symm hrj]
    · intro hni; exact absurd (Finset.mem_range.mpr hj) hni
  have hPX : P N * CompactStabilization.ofFinMat A X * P N = CompactStabilization.ofFinMat A X := by
    have hsum := congrArg (CompactStabilization.ofFinMat A) (FinMat.sum_single X)
    rw [map_sum] at hsum
    conv_lhs => rw [hsum, Finset.mul_sum (a := P N), Finset.sum_mul]
    rw [hsum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt := FinMat.lt_bound_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact hPX_single p.1 p.2 hlt.1 hlt.2 (X.toFinsupp p)
  have hdiff : ‖CompactStabilization.ofFinMat A X‖ < ε / 3 := by
    rw [← hPX, ← sub_zero (P N * CompactStabilization.ofFinMat A X * P N), ← hPxP_zero N,
      show P N * CompactStabilization.ofFinMat A X * P N - P N * x * P N =
        P N * (CompactStabilization.ofFinMat A X - x) * P N by rw [mul_sub, sub_mul]]
    have h1 : ‖P N * (CompactStabilization.ofFinMat A X - x)‖ ≤
        ‖CompactStabilization.ofFinMat A X - x‖ :=
      (norm_mul_le _ _).trans (by
        nlinarith [hP_norm N, norm_nonneg (CompactStabilization.ofFinMat A X - x)])
    have h2 : ‖P N * (CompactStabilization.ofFinMat A X - x) * P N‖ ≤
        ‖CompactStabilization.ofFinMat A X - x‖ :=
      (norm_mul_le _ _).trans (by
        nlinarith [hP_norm N, norm_nonneg (P N * (CompactStabilization.ofFinMat A X - x))])
    exact lt_of_le_of_lt h2 hX'
  calc ‖x‖ = ‖CompactStabilization.ofFinMat A X - (CompactStabilization.ofFinMat A X - x)‖ := by
        rw [sub_sub_cancel]
    _ ≤ ‖CompactStabilization.ofFinMat A X‖ + ‖CompactStabilization.ofFinMat A X - x‖ :=
        norm_sub_le _ _
    _ ≤ ε := by linarith

lemma norm_rho_autPow_le {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (n : ℕ) :
    ‖ρ (autPow α (-(n : ℤ)) a)‖ ≤ ‖a‖ := by
  have h1 : ‖ρ (autPow α (-(n : ℤ)) a)‖ ≤ ‖autPow α (-(n : ℤ)) a‖ :=
    NonUnitalStarAlgHom.norm_apply_le ρ _
  have h2 : ‖autPow α (-(n : ℤ)) a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (autPow α (-(n : ℤ))).toNonUnitalStarAlgHom
      (autPow α (-(n : ℤ))).injective a
  linarith

/-- Diagonal representation `diagRep ρ α a = ⊕_{n ≥ 0} ρ (α^{-n} a)` on $\ell^2(\mathbb{N}, H)$. -/
def diagRep {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] (SeqHilb H →L[ℂ] SeqHilb H) where
  toFun a :=
    lp.mapCLM 2 (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) a)) (norm_nonneg a) (norm_rho_autPow_le ρ α a)
  map_one' := by
    have h : (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) 1)) =
        (fun _ : ℕ ↦ ContinuousLinearMap.id ℂ H) := by ext n v; simp
    rw [lp.mapCLM_congr h (norm_nonneg 1) (norm_rho_autPow_le ρ α 1)
      (by norm_num : (0 : ℝ) ≤ 1) (fun _ ↦ ContinuousLinearMap.norm_id_le)]
    exact lp.mapCLM_id (by norm_num) (fun _ ↦ ContinuousLinearMap.norm_id_le)
  map_zero' := by
    have h : (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) 0)) = (fun _ : ℕ ↦ (0 : H →L[ℂ] H)) := by
      ext n v; simp
    rw [lp.mapCLM_congr h (norm_nonneg 0) (norm_rho_autPow_le ρ α 0) le_rfl (fun _ ↦ by simp)]
    exact lp.mapCLM_zero le_rfl (fun _ ↦ by simp)
  map_add' a b := by
    have h : (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) (a + b))) =
        (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) a) + ρ (autPow α (-(n : ℤ)) b)) := by ext n v; simp
    have hle : ∀ n : ℕ, ‖ρ (autPow α (-(n : ℤ)) a) + ρ (autPow α (-(n : ℤ)) b)‖ ≤ ‖a‖ + ‖b‖ :=
      fun n ↦ (norm_add_le _ _).trans
        (add_le_add (norm_rho_autPow_le ρ α a n) (norm_rho_autPow_le ρ α b n))
    rw [lp.mapCLM_congr h (norm_nonneg (a + b)) (norm_rho_autPow_le ρ α (a + b))
      (add_nonneg (norm_nonneg a) (norm_nonneg b)) hle]
    exact lp.mapCLM_add _ _ (norm_nonneg a) (norm_rho_autPow_le ρ α a)
      (norm_nonneg b) (norm_rho_autPow_le ρ α b)
      (add_nonneg (norm_nonneg a) (norm_nonneg b)) hle
  map_mul' a b := by
    have h : (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) (a * b))) =
        (fun n : ℕ ↦ (ρ (autPow α (-(n : ℤ)) a)).comp (ρ (autPow α (-(n : ℤ)) b))) := by
      ext n v; simp
    have hle : ∀ n : ℕ,
        ‖(ρ (autPow α (-(n : ℤ)) a)).comp (ρ (autPow α (-(n : ℤ)) b))‖ ≤ ‖a‖ * ‖b‖ := fun n ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_rho_autPow_le ρ α a n) (norm_rho_autPow_le ρ α b n)
          (norm_nonneg _) (norm_nonneg _))
    rw [lp.mapCLM_congr h (norm_nonneg (a * b)) (norm_rho_autPow_le ρ α (a * b))
      (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hle]
    exact lp.mapCLM_comp _ _ (norm_nonneg a) (norm_rho_autPow_le ρ α a)
      (norm_nonneg b) (norm_rho_autPow_le ρ α b)
      (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hle
  commutes' c := by
    ext ξ n
    change ρ (autPow α (-(n : ℤ)) (algebraMap ℂ A c)) (ξ n) = c • ξ n
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one]
    rfl
  map_star' a := by
    have h : (fun n : ℕ ↦ ρ (autPow α (-(n : ℤ)) (star a))) =
        (fun n : ℕ ↦ star (ρ (autPow α (-(n : ℤ)) a))) := by ext n v; simp [map_star]
    have hle : ∀ n : ℕ, ‖star (ρ (autPow α (-(n : ℤ)) a))‖ ≤ ‖a‖ := fun n ↦ by
      rw [norm_star]; exact norm_rho_autPow_le ρ α a n
    rw [lp.mapCLM_congr h (norm_nonneg (star a)) (norm_rho_autPow_le ρ α (star a))
      (norm_nonneg a) hle]
    exact (lp.star_mapCLM _ (norm_nonneg a) (norm_rho_autPow_le ρ α a) (norm_nonneg a) hle).symm

lemma diagRep_apply {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (ξ : SeqHilb H) (n : ℕ) :
    diagRep ρ α a ξ n = ρ (autPow α (-(n : ℤ)) a) (ξ n) := rfl

lemma shiftOp_mul_diagRep {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    shiftOp H * diagRep ρ α a = diagRep ρ α (α a) * shiftOp H := by
  ext ξ n
  cases n with
  | zero =>
    change shiftOp H (diagRep ρ α a ξ) 0 = ρ (autPow α 0 (α a)) (shiftOp H ξ 0)
    simp [shiftOp_apply_zero]
  | succ n =>
    change shiftOp H (diagRep ρ α a ξ) (n + 1) =
      ρ (autPow α (-((n + 1 : ℕ) : ℤ)) (α a)) (shiftOp H ξ (n + 1))
    rw [shiftOp_apply_succ, shiftOp_apply_succ, diagRep_apply]
    congr 2
    rw [Nat.cast_add, Nat.cast_one, neg_add, autPow_add, autPow_neg_one, α.symm_apply_apply]

/-- Fock $\ast$-representation $\mathcal{T}(A, \alpha) \to \mathcal{B}(\ell^2(\mathbb{N}, H))$
sending `ofA a ↦ diagRep ρ α a` and `isometryV ↦ shiftOp H`. -/
def fockRep {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α →⋆ₐ[ℂ] (SeqHilb H →L[ℂ] SeqHilb H) :=
  ToeplitzExt.lift (diagRep ρ α) (shiftOp H) star_shiftOp_mul_shiftOp (shiftOp_mul_diagRep ρ α)

@[simp]
lemma fockRep_ofA {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    fockRep ρ α (ToeplitzExt.ofA A α a) = diagRep ρ α a :=
  ToeplitzExt.lift_ofA _ _ _ _ a

@[simp]
lemma fockRep_isometryV {A : Type u} [CStarAlgebra A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    fockRep ρ α (ToeplitzExt.isometryV A α) = shiftOp H :=
  ToeplitzExt.lift_isometryV _ _ _ _

end FockSpace

/-! ### 3. The Toeplitz short exact sequence -/

section ToeplitzSES

universe u

namespace ToeplitzExt

/-- Defect projection $e = 1 - v v^* \in \mathcal{T}(A, \alpha)$. -/
def defectProj (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α :=
  1 - isometryV A α * star (isometryV A α)

lemma defectProj_def {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    defectProj A α = 1 - isometryV A α * star (isometryV A α) := rfl

lemma defectProj_mul_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    defectProj A α * isometryV A α = 0 := by
  rw [defectProj_def, sub_mul, one_mul, mul_assoc, isometryV_star_mul, mul_one, sub_self]

lemma star_isometryV_mul_defectProj {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    star (isometryV A α) * defectProj A α = 0 := by
  rw [defectProj_def, mul_sub, mul_one, ← mul_assoc, isometryV_star_mul, one_mul, sub_self]

lemma defectProj_isStarProjection {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    IsStarProjection (defectProj A α) where
  isIdempotentElem := by
    change defectProj A α * defectProj A α = defectProj A α
    calc defectProj A α * defectProj A α
        = (1 - isometryV A α * star (isometryV A α)) * defectProj A α := by rw [defectProj_def]
      _ = defectProj A α - isometryV A α * (star (isometryV A α) * defectProj A α) := by
          rw [sub_mul, one_mul, mul_assoc]
      _ = defectProj A α := by rw [star_isometryV_mul_defectProj, mul_zero, sub_zero]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, defectProj_def, star_sub, star_one, star_mul, star_star]

lemma defectProj_comm_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    defectProj A α * ofA A α a = ofA A α a * defectProj A α := by
  rw [defectProj_def, sub_mul, mul_sub, one_mul, mul_one]
  congr 1
  rw [mul_assoc, star_isometryV_mul_ofA, ← mul_assoc, isometryV_mul_ofA, α.apply_symm_apply,
    mul_assoc]

/-- Canonical non-unital $\ast$-embedding $\phi : \mathcal{K}(A) \hookrightarrow
\mathcal{T}(A, \alpha)$ sending $E_{i,j}(a) \mapsto v^i \iota(a) (1 - v v^*) (v^*)^j$. -/
def compactEmbedding (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    CompactStabilization A →⋆ₙₐ[ℂ] ToeplitzExt A α := by
  let e := defectProj A α
  let v := isometryV A α
  have he_star : star e = e := defectProj_isStarProjection.isSelfAdjoint.star_eq
  have he_idem : e * e = e := defectProj_isStarProjection.isIdempotentElem.eq
  have he_comm : ∀ c : A, e * ofA A α c = ofA A α c * e := defectProj_comm_ofA
  have hsv_comm : ∀ c : A, star v * ofA A α c = ofA A α (α.symm c) * star v :=
    star_isometryV_mul_ofA
  have hspow_pow : ∀ j k : ℕ, star v ^ j * v ^ k = v ^ (k - j) * star v ^ (j - k) := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (star v) v, isometryV_star_mul, one_mul,
          ih k, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
  refine CompactStabilization.liftOfSingle
    (fun i j a ↦ v ^ i * ofA A α a * e * star v ^ j)
    (fun _ _ _ _ ↦ by simp [map_add, mul_add, add_mul])
    (fun _ _ _ _ ↦ by simp [map_smul])
    (fun i j k l a b ↦ ?_)
    (fun i j a ↦ by
      simp only [star_mul, star_pow, star_star, ← map_star, he_star, mul_assoc]
      congr 1; rw [← mul_assoc e, he_comm, mul_assoc])
  have hmid : (v ^ i * ofA A α a * e * star v ^ j) * (v ^ k * ofA A α b * e * star v ^ l) =
      v ^ i * ofA A α a * (e * (star v ^ j * v ^ k) * ofA A α b * e) * star v ^ l := by
    simp only [mul_assoc]
  rw [hmid, hspow_pow]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, map_mul]
    calc v ^ i * ofA A α a * (e * ofA A α b * e) * star v ^ l
        = v ^ i * (ofA A α a * ofA A α b) * (e * e) * star v ^ l := by
          rw [he_comm b]; simp only [mul_assoc]
      _ = v ^ i * (ofA A α a * ofA A α b) * e * star v ^ l := by rw [he_idem]
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hk : k - j = (k - j - 1) + 1 := by omega
      have hev : e * v = 0 := defectProj_mul_isometryV
      calc v ^ i * ofA A α a * (e * (v ^ (k - j) * star v ^ (j - k)) * ofA A α b * e) *
              star v ^ l
          = v ^ i * ofA A α a * ((e * v) * v ^ (k - j - 1) * star v ^ (j - k) * ofA A α b * e) *
              star v ^ l := by nth_rw 1 [hk]; rw [pow_succ']; simp only [mul_assoc]
        _ = 0 := by rw [hev, zero_mul, zero_mul, zero_mul, zero_mul, mul_zero, zero_mul]
    · have hj : j - k = (j - k - 1) + 1 := by omega
      have hkj : k - j = 0 := by omega
      have hsve : star v * e = 0 := star_isometryV_mul_defectProj
      calc v ^ i * ofA A α a * (e * (v ^ (k - j) * star v ^ (j - k)) * ofA A α b * e) *
              star v ^ l
          = v ^ i * ofA A α a * (e * star v ^ (j - k - 1) * (star v * ofA A α b) * e) *
              star v ^ l := by
            rw [hkj, pow_zero, one_mul]; nth_rw 1 [hj]; rw [pow_succ]; simp only [mul_assoc]
        _ = v ^ i * ofA A α a * (e * star v ^ (j - k - 1) * ofA A α (α.symm b) * (star v * e)) *
              star v ^ l := by rw [hsv_comm]; simp only [mul_assoc]
        _ = 0 := by rw [hsve, mul_zero, mul_zero, zero_mul]

@[simp]
lemma compactEmbedding_single {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    (i j : ℕ) (a : A) :
    compactEmbedding A α (CompactStabilization.single A i j a) =
      isometryV A α ^ i * ofA A α a * defectProj A α * star (isometryV A α) ^ j :=
  CompactStabilization.liftOfSingle_single _ _ _ _ _ i j a

lemma fockRep_comp_compactEmbedding {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (fockRep ρ α).toNonUnitalStarAlgHom.comp (compactEmbedding A α) = compactRep ρ := by
  refine CompactStabilization.ext_hom fun i j a ↦ ?_
  simp only [NonUnitalStarAlgHom.comp_apply, compactEmbedding_single, compactRep_single]
  change fockRep ρ α (isometryV A α ^ i * ofA A α a * defectProj A α * star (isometryV A α) ^ j) =
    matUnitOp ρ i j a
  simp only [map_mul, map_pow, map_star, fockRep_ofA, fockRep_isometryV, defectProj_def, map_sub,
    map_one]
  ext ξ m
  change (shiftOp H ^ i) (diagRep ρ α a ((1 - shiftOp H * star (shiftOp H))
    ((star (shiftOp H) ^ j) ξ))) m = (matUnitOp ρ i j a ξ) m
  rw [matUnitOp_apply, one_sub_shiftOp_mul_star_apply, star_shiftOp_pow_apply, zero_add]
  have hdiag : diagRep ρ α a (lp.single (E := fun _ : ℕ ↦ H) 2 0 (ξ j)) =
      lp.single (E := fun _ : ℕ ↦ H) 2 0 (ρ a (ξ j)) := by
    ext r
    rw [diagRep_apply]
    by_cases hr : r = 0
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  rw [hdiag, shiftOp_pow_single, zero_add]

/-- The compact ideal embedding $\phi : \mathcal{K}(A) \to \mathcal{T}(A, \alpha)$ is injective. -/
lemma compactEmbedding_injective (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    Function.Injective (compactEmbedding A α) := by
  obtain ⟨H, _, _, _, ρ, hρ_iso⟩ := CStarAlgebra.exists_unital_isometric_starAlgHom A
  have hcomp := fockRep_comp_compactEmbedding (α := α) ρ
  have hinj :
      Function.Injective ((fockRep ρ α).toNonUnitalStarAlgHom.comp (compactEmbedding A α)) := by
    rw [hcomp]
    exact compactRep_injective ρ hρ_iso.injective
  exact Function.Injective.of_comp hinj

/-- Canonical quotient $\ast$-homomorphism $\pi : \mathcal{T}(A, \alpha) \to
A \rtimes_\alpha \mathbb{Z}$ sending $\iota(a) \mapsto \iota(a)$ and $v \mapsto u$. -/
def quotientMap (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ToeplitzExt A α →⋆ₐ[ℂ] IntCrossedProduct A α :=
  lift (IntCrossedProduct.ofA A α) (IntCrossedProduct.unitaryU A α)
    IntCrossedProduct.unitaryU_star_mul IntCrossedProduct.unitaryU_mul_ofA

@[simp]
lemma quotientMap_ofA {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} (a : A) :
    quotientMap A α (ofA A α a) = IntCrossedProduct.ofA A α a :=
  lift_ofA _ _ _ _ a

@[simp]
lemma quotientMap_isometryV {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    quotientMap A α (isometryV A α) = IntCrossedProduct.unitaryU A α :=
  lift_isometryV _ _ _ _

lemma quotientMap_defectProj {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    quotientMap A α (defectProj A α) = 0 := by
  rw [defectProj_def, map_sub, map_one, map_mul, map_star, quotientMap_isometryV,
    IntCrossedProduct.unitaryU_mul_star, sub_self]

lemma quotientMap_comp_compactEmbedding {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    (quotientMap A α).toNonUnitalStarAlgHom.comp (compactEmbedding A α) = 0 := by
  refine CompactStabilization.ext_hom fun i j a ↦ ?_
  change quotientMap A α (compactEmbedding A α (CompactStabilization.single A i j a)) = 0
  rw [compactEmbedding_single, map_mul, map_mul, quotientMap_defectProj, mul_zero, zero_mul]

lemma quotientMap_comp_shiftEndo {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A} :
    (quotientMap A α).toNonUnitalStarAlgHom.comp (shiftEndo A α) =
      (quotientMap A α).toNonUnitalStarAlgHom := by
  have h1 : ∀ a, quotientMap A α (shiftEndo A α (ofA A α a)) = quotientMap A α (ofA A α a) := by
    intro a
    rw [shiftEndo_ofA, map_mul, map_mul, map_star, quotientMap_isometryV,
      IntCrossedProduct.unitaryU_mul_star, mul_one]
  have h2 : quotientMap A α (shiftEndo A α (isometryV A α)) = quotientMap A α (isometryV A α) := by
    rw [shiftEndo_isometryV, map_mul, map_mul, map_star, quotientMap_isometryV,
      mul_assoc, IntCrossedProduct.unitaryU_mul_star, mul_one]
  have hpow : ∀ k : ℕ, quotientMap A α (shiftEndo A α (isometryV A α ^ k)) =
      quotientMap A α (isometryV A α ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; have h1' := h1 1; rwa [map_one] at h1'
    | succ k ih => rw [pow_succ, map_mul, map_mul, map_mul, ih, h2]
  have hspow : ∀ k : ℕ, quotientMap A α (shiftEndo A α (star (isometryV A α) ^ k)) =
      quotientMap A α (star (isometryV A α) ^ k) := fun k ↦ by
    rw [← star_pow, map_star, map_star, map_star, hpow k]
  refine EnvelopingCStar.nonUnitalHom_ext fun f ↦ ?_
  rw [ToeplitzPoly.eq_sum_single f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [of_single]
  change quotientMap A α (shiftEndo A α (ofA A α (f.toFinsupp p) * isometryV A α ^ p.1 *
    star (isometryV A α) ^ p.2)) =
    quotientMap A α (ofA A α (f.toFinsupp p) * isometryV A α ^ p.1 * star (isometryV A α) ^ p.2)
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, h1, hpow, hspow]

/-- The canonical quotient map $\pi : \mathcal{T}(A, \alpha) \to A \rtimes_\alpha \mathbb{Z}$
is surjective. -/
lemma quotientMap_surjective (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    Function.Surjective (quotientMap A α) := by
  refine StarAlgHom.surjective_of_denseRange ?_
  have hrange : ∀ f : CrossedPoly A α, EnvelopingCStar.of f ∈ Set.range (quotientMap A α) := by
    intro f
    rw [CrossedPoly.eq_sum_single f, map_sum]
    have hmem : ∀ n : ℤ, ∀ a : A,
        EnvelopingCStar.of (B := CrossedPoly.l1Bound) (hB := CrossedPoly.l1Bound_nonneg)
          (CrossedPoly.single (α := α) n a) ∈ Set.range (quotientMap A α) := fun n a ↦ by
      rw [IntCrossedProduct.of_single]
      split_ifs
      · exact ⟨ofA A α a * isometryV A α ^ n.toNat, by simp [map_mul, map_pow]⟩
      · exact ⟨ofA A α a * star (isometryV A α) ^ (-n).toNat, by simp [map_mul, map_pow, map_star]⟩
    have hsub : ∀ s : Finset ℤ,
        (∑ n ∈ s, EnvelopingCStar.of (B := CrossedPoly.l1Bound)
          (hB := CrossedPoly.l1Bound_nonneg) (CrossedPoly.single (α := α) n (f.toFinsupp n))) ∈
          (quotientMap A α).range := fun s ↦
      Subalgebra.sum_mem _ fun n _ ↦ hmem n (f.toFinsupp n)
    exact hsub f.toFinsupp.support
  have hsub : Set.range (EnvelopingCStar.of (R := CrossedPoly A α)
      (B := CrossedPoly.l1Bound) (hB := CrossedPoly.l1Bound_nonneg)) ⊆
      Set.range (quotientMap A α) := by
    rintro _ ⟨f, rfl⟩; exact hrange f
  exact Dense.mono hsub EnvelopingCStar.denseRange_of

/-- Exactness of the Toeplitz sequence: $\ker(\pi) = \mathrm{range}(\phi)$. -/
lemma ker_quotientMap_eq_range_compactEmbedding (A : Type u) [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    ∀ x : ToeplitzExt A α, quotientMap A α x = 0 ↔ x ∈ Set.range (compactEmbedding A α) := by
  have hcl : IsClosed (Set.range (compactEmbedding A α)) :=
    NonUnitalStarAlgHom.isClosed_setRange (compactEmbedding A α)
  have hmul_left : ∀ (y : ToeplitzExt A α) (z : ToeplitzExt A α),
      z ∈ Set.range (compactEmbedding A α) → y * z ∈ Set.range (compactEmbedding A α) := by
    have hgen : ∀ y : ToeplitzExt A α,
        (∀ i j a, y * compactEmbedding A α (CompactStabilization.single A i j a) ∈
          Set.range (compactEmbedding A α)) →
        ∀ z ∈ Set.range (compactEmbedding A α), y * z ∈ Set.range (compactEmbedding A α) := by
      rintro y hy _ ⟨k, rfl⟩
      have hmem : k ∈ (fun w ↦ y * compactEmbedding A α w) ⁻¹'
          Set.range (compactEmbedding A α) := by
        induction k using UniformSpace.Completion.induction_on with
        | hp =>
          exact hcl.preimage
            ((continuous_const (y := y)).mul (map_continuous (compactEmbedding A α)))
        | ih X =>
          change y * compactEmbedding A α (CompactStabilization.ofFinMat A X) ∈
            Set.range (compactEmbedding A α)
          rw [FinMat.sum_single X, map_sum, map_sum, Finset.mul_sum]
          exact Submodule.sum_mem (compactEmbedding A α).range.toSubmodule fun p _ ↦
            hy p.1 p.2 (X.toFinsupp p)
      exact hmem
    have hofA : ∀ b, ∀ z ∈ Set.range (compactEmbedding A α),
        ofA A α b * z ∈ Set.range (compactEmbedding A α) := fun b ↦
      hgen (ofA A α b) fun i j a ↦ by
        refine ⟨CompactStabilization.single A i j (autPow α (-(i : ℤ)) b * a), ?_⟩
        rw [compactEmbedding_single, compactEmbedding_single, map_mul]
        have hcomm : ∀ n : ℕ, ∀ c : A,
            ofA A α c * isometryV A α ^ n =
              isometryV A α ^ n * ofA A α (autPow α (-(n : ℤ)) c) := by
          intro n
          induction n with
          | zero => intro c; simp
          | succ n ih =>
            intro c
            have h1 : ofA A α c * isometryV A α = isometryV A α * ofA A α (α.symm c) := by
              rw [isometryV_mul_ofA, α.apply_symm_apply]
            rw [pow_succ', ← mul_assoc, h1, mul_assoc, ih, mul_assoc]
            congr 3
            rw [Nat.cast_add, Nat.cast_one, neg_add, ← autPow_neg_one (α := α) c, ← autPow_add]
        calc isometryV A α ^ i * (ofA A α (autPow α (-(i : ℤ)) b) * ofA A α a) *
                defectProj A α * star (isometryV A α) ^ j
            = (isometryV A α ^ i * ofA A α (autPow α (-(i : ℤ)) b)) * ofA A α a *
                defectProj A α * star (isometryV A α) ^ j := by simp only [mul_assoc]
          _ = (ofA A α b * isometryV A α ^ i) * ofA A α a *
                defectProj A α * star (isometryV A α) ^ j := by rw [← hcomm i b]
          _ = ofA A α b * (isometryV A α ^ i * ofA A α a * defectProj A α *
                star (isometryV A α) ^ j) := by simp only [mul_assoc]
    have hv : ∀ z ∈ Set.range (compactEmbedding A α),
        isometryV A α * z ∈ Set.range (compactEmbedding A α) :=
      hgen (isometryV A α) fun i j a ↦
        ⟨CompactStabilization.single A (i + 1) j a, by
          rw [compactEmbedding_single, compactEmbedding_single, pow_succ']; simp only [mul_assoc]⟩
    have hvstar : ∀ z ∈ Set.range (compactEmbedding A α),
        star (isometryV A α) * z ∈ Set.range (compactEmbedding A α) :=
      hgen (star (isometryV A α)) fun i j a ↦ by
        cases i with
        | zero =>
          refine ⟨0, ?_⟩
          rw [map_zero, compactEmbedding_single, pow_zero, one_mul, ← mul_assoc, ← mul_assoc,
            star_isometryV_mul_ofA, mul_assoc (ofA A α _), star_isometryV_mul_defectProj,
            mul_zero, zero_mul]
        | succ i =>
          refine ⟨CompactStabilization.single A i j a, ?_⟩
          rw [compactEmbedding_single, compactEmbedding_single, pow_succ']
          simp only [← mul_assoc]
          rw [isometryV_star_mul, one_mul]
    intro y z hz
    have hmem : y ∈ (fun w : ToeplitzExt A α ↦ w * z) ⁻¹' Set.range (compactEmbedding A α) := by
      induction y using UniformSpace.Completion.induction_on with
      | hp => exact hcl.preimage (continuous_id.mul continuous_const)
      | ih f =>
        change EnvelopingCStar.of (EnvelopingPre.ofPre f) * z ∈ Set.range (compactEmbedding A α)
        rw [ToeplitzPoly.eq_sum_single (EnvelopingPre.ofPre f), map_sum, Finset.sum_mul]
        refine Submodule.sum_mem (compactEmbedding A α).range.toSubmodule fun p _ ↦ ?_
        rw [of_single, mul_assoc, mul_assoc]
        apply hofA
        have hpow_mem : ∀ k : ℕ, ∀ w ∈ Set.range (compactEmbedding A α),
            isometryV A α ^ k * w ∈ Set.range (compactEmbedding A α) := fun k ↦ by
          induction k with
          | zero => intro w hw; simpa using hw
          | succ k ih => intro w hw; rw [pow_succ', mul_assoc]; exact hv _ (ih w hw)
        have hspow_mem : ∀ k : ℕ, ∀ w ∈ Set.range (compactEmbedding A α),
            star (isometryV A α) ^ k * w ∈ Set.range (compactEmbedding A α) := fun k ↦ by
          induction k with
          | zero => intro w hw; simpa using hw
          | succ k ih => intro w hw; rw [pow_succ', mul_assoc]; exact hvstar _ (ih w hw)
        exact hpow_mem p.1 _ (hspow_mem p.2 z hz)
    exact hmem
  have hmul_right : ∀ (z : ToeplitzExt A α) (y : ToeplitzExt A α),
      z ∈ Set.range (compactEmbedding A α) → z * y ∈ Set.range (compactEmbedding A α) := by
    intro z y ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hmul_left (star y) (star z) ⟨star k, by rw [map_star, hk]⟩
    exact ⟨star m, by rw [map_star, hm, star_mul, star_star, star_star]⟩
  let I : TwoSidedIdeal (ToeplitzExt A α) :=
    TwoSidedIdeal.mk' (Set.range (compactEmbedding A α))
      ⟨0, map_zero _⟩
      (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
      (fun ⟨a, ha⟩ ↦ ⟨-a, by rw [map_neg, ha]⟩)
      (fun {x y} hy ↦ hmul_left x y hy)
      (fun {x y} hx ↦ hmul_right x y hx)
  have hmem_of_ker : ∀ (J : TwoSidedIdeal (ToeplitzExt A α))
      [IsClosed (J : Set (ToeplitzExt A α))], defectProj A α ∈ J →
      ∀ x : ToeplitzExt A α, quotientMap A α x = 0 → x ∈ J := by
    intro J _ hJ x hx
    let q : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α ⧸ J :=
      TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J
    have hqv1 : star (q (isometryV A α)) * q (isometryV A α) = 1 := by
      rw [← map_star, ← map_mul, isometryV_star_mul, map_one]
    have hqv2 : q (isometryV A α) * star (q (isometryV A α)) = 1 := by
      have he0 : q (defectProj A α) = 0 := by
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.eq_zero_iff_mem]
        exact hJ
      rw [defectProj_def, map_sub, map_one, map_mul, map_star] at he0
      exact (sub_eq_zero.mp he0).symm
    let ψ : IntCrossedProduct A α →⋆ₐ[ℂ] ToeplitzExt A α ⧸ J :=
      IntCrossedProduct.lift (q.comp (ofA A α)) (q (isometryV A α)) hqv1 hqv2 fun a ↦ by
        change q (isometryV A α) * q (ofA A α a) = q (ofA A α (α a)) * q (isometryV A α)
        rw [← map_mul, ← map_mul, isometryV_mul_ofA]
    have hψπ : ψ.comp (quotientMap A α) = q :=
      hom_ext
        (fun a ↦ by
          change ψ (quotientMap A α (ofA A α a)) = q (ofA A α a)
          rw [quotientMap_ofA]
          exact IntCrossedProduct.lift_ofA (q.comp (ofA A α)) (q (isometryV A α)) hqv1 hqv2 _ a)
        (by
          change ψ (quotientMap A α (isometryV A α)) = q (isometryV A α)
          rw [quotientMap_isometryV]
          exact IntCrossedProduct.lift_unitaryU (q.comp (ofA A α)) (q (isometryV A α)) hqv1 hqv2 _)
    have hqx : q x = 0 := by
      have h := congrArg (fun f : ToeplitzExt A α →⋆ₐ[ℂ] ToeplitzExt A α ⧸ J ↦ f x) hψπ
      simp only [StarAlgHom.comp_apply, hx, map_zero] at h
      exact h.symm
    rwa [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hqx
  have hdef_mem : defectProj A α ∈ I :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr
      ⟨CompactStabilization.single A 0 0 1, by simp [compactEmbedding_single]⟩
  have hI_cl : IsClosed (I : Set (ToeplitzExt A α)) := by
    have hI_eq : (I : Set (ToeplitzExt A α)) = Set.range (compactEmbedding A α) :=
      Set.ext fun w ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ w
    rw [hI_eq]; exact hcl
  intro x
  constructor
  · intro hx
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (@hmem_of_ker I hI_cl hdef_mem x hx)
  · rintro ⟨k, rfl⟩
    exact congrArg (fun f : CompactStabilization A →⋆ₙₐ[ℂ] IntCrossedProduct A α ↦ f k)
      (quotientMap_comp_compactEmbedding (α := α))

lemma map_comp_compactEmbedding {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type u} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    (map f hf).toNonUnitalStarAlgHom.comp (compactEmbedding A α) =
      (compactEmbedding B β).comp (CompactStabilization.map f.toNonUnitalStarAlgHom) := by
  refine CompactStabilization.ext_hom fun i j a ↦ ?_
  change map f hf (compactEmbedding A α (CompactStabilization.single A i j a)) =
    compactEmbedding B β (CompactStabilization.map f.toNonUnitalStarAlgHom
      (CompactStabilization.single A i j a))
  rw [compactEmbedding_single, CompactStabilization.map_single, compactEmbedding_single]
  simp [defectProj_def, map_sub, map_mul, map_pow, map_star]

lemma quotientMap_comp_map {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type u} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) :
    (quotientMap B β).comp (map f hf) =
      (IntCrossedProduct.map f hf).comp (quotientMap A α) :=
  hom_ext (fun a ↦ by simp) (by simp)

end ToeplitzExt

end ToeplitzSES

end CStarAlgebra

end
