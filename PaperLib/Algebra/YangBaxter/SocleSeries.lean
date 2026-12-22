module

public import PaperLib.Algebra.YangBaxter.JacobsonRadical
public import PaperLib.Algebra.YangBaxter.RightBraceIdeal

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The Ascending Socle Series and Two-Sided Brace Nilpotency

This module develops the **ascending socle series** (`YangBaxter.RightBrace.socleSeries`) of a
right brace, its ideal and monotonicity properties (`YangBaxter.RightBrace.instIsIdealSocleSeries`,
`YangBaxter.RightBrace.socleSeries_mono`), its characterization via right-associated iterated ring
products (`YangBaxter.RightBrace.rightFoldRingMul`,
`YangBaxter.RightBrace.mem_socleSeries_iff_rightFoldRingMul`), the nilpotency criterion for
two-sided braces in terms of $(n + 1)$-fold products in `PaperLib.YangBaxter.RingOfTwoSidedBrace`
(`NonUnitalRing.finProd`, `YangBaxter.RingOfTwoSidedBrace.toBrace_finProd`,
`YangBaxter.TwoSidedBrace.socleSeries_eq_top_iff`,
`YangBaxter.TwoSidedBrace.socleSeries_eq_top_iff_list_prod`), and concrete separation witnesses on
`YangBaxter.Unitri3F2RightBrace`, `ZMod4LeftBraceᵐᵒᵖ`, `ZMod4LeftBrace`,
`PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat`,
`YangBaxter.Dihedral6LeftBraceᵐᵒᵖ`, and `YangBaxter.TrivialRightBrace (ZMod 2)`. All results are
proved under standard Lean axioms.

## Main declarations

- `YangBaxter.RightBrace.socleSeries`, `YangBaxter.RightBrace.instIsIdealSocleSeries`,
  `YangBaxter.RightBrace.mem_socleSeries_succ_iff_mk_mem_socle`,
  `YangBaxter.RightBrace.mem_socleSeries_succ_iff`,
  `YangBaxter.RightBrace.socleSeries_one_eq_socle`, `YangBaxter.RightBrace.socleSeries_mono`,
  `YangBaxter.RightBrace.socleSeries_eq_bot_of_socle_eq_bot`: ascending socle series, ideal
  structure, step recursion, and monotonicity.
- `YangBaxter.RightBrace.rightFoldRingMul`,
  `YangBaxter.RightBrace.mem_socleSeries_iff_rightFoldRingMul`: right-associated iterated ring
  multiplication and membership characterization of $\mathrm{Soc}_n(A)$.
- `NonUnitalRing.finProd`, `NonUnitalRing.inr_finProd`,
  `YangBaxter.RingOfTwoSidedBrace.toBrace_finProd`,
  `YangBaxter.TwoSidedBrace.socleSeries_eq_top_iff`,
  `YangBaxter.TwoSidedBrace.socleSeries_eq_top_iff_list_prod`: $(n + 1)$-fold ring products and
  nilpotency criterion for two-sided braces.
- `YangBaxter.Unitri3F2RightBrace`, `YangBaxter.Unitri3F2RightBrace.socle_eq_bot`,
  `YangBaxter.Unitri3F2RightBrace.socleSeries_eq_bot`,
  `YangBaxter.RightBrace.zmod4Op_socleSeries_one_ne_top_and_two_eq_top`,
  `YangBaxter.RightBrace.zmod4_socleSeries_one_ne_top_and_two_eq_top`,
  `YangBaxter.RightBrace.adjoint_strictUpperTri3Rat_socleSeries_one_ne_top`,
  `YangBaxter.RightBrace.adjoint_strictUpperTri3Rat_socleSeries_two_and_three_eq_top`,
  `YangBaxter.RightBrace.dihedral6Op_socle_and_socleSeries_witness`,
  `YangBaxter.RightBrace.exists_nontrivial_socle_eq_bot`,
  `YangBaxter.RightBrace.exists_nontrivial_isSimple`,
  `YangBaxter.RightBrace.exists_nontrivial_not_isSimple`: concrete finite and infinite separation
  witnesses.

## References

* Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander, *On the extraordinary
  construction of cycle sets by Wolfgang Rump*, arXiv:2106.05149 (2021) (source licensed under
  CC BY 4.0).
-/

public section

section SocleSeries

namespace YangBaxter.RightBrace

variable {A : Type*} [RightBrace A]

variable (A) in
private def socleSeriesSub : ℕ → {I : Subgroup A // IsIdeal I}
  | 0 => ⟨⊥, instIsIdealBot⟩
  | n + 1 =>
    let p := socleSeriesSub n; let _ := p.property
    ⟨(socle (A ⧸ IsRightIdeal.toAddSubgroup p.val)).comap (Quotient.mk p.val).toMonoidHom,
      IsIdeal.comap (Quotient.mk p.val) (socle _)⟩

variable (A) in
/-- The **ascending socle series** $(\mathrm{Soc}_n(A))_{n \in \mathbb{N}}$ of a right brace $A$,
with $\mathrm{Soc}_0(A) = \bot$ and $\mathrm{Soc}_{n+1}(A) = \pi_n^{-1}(\mathrm{socle}(A /
\mathrm{Soc}_n(A))) = \{x \in A \mid \forall a \in A,\, \mathrm{ringMul}(a, x) \in
\mathrm{Soc}_n(A)\}$. -/
def socleSeries (n : ℕ) : Subgroup A := (socleSeriesSub A n).val

/-- Every term `RightBrace.socleSeries` $A$ $n$ is an ideal of $A$. -/
instance instIsIdealSocleSeries (n : ℕ) : IsIdeal (socleSeries A n) := by
  exact (socleSeriesSub A n).property

/-- Base step of `RightBrace.socleSeries`: $\mathrm{Soc}_0(A) = \bot$. -/
@[simp, grind =] theorem socleSeries_zero : socleSeries A 0 = ⊥ := by rfl

variable (A) in
/-- Recursive step of `RightBrace.socleSeries`: $\mathrm{Soc}_{n+1}(A)$ is the preimage of
`RightBrace.socle` $(A / \mathrm{Soc}_n(A))$ along `RightBrace.Quotient.mk`. -/
theorem socleSeries_succ (n : ℕ) :
    socleSeries A (n + 1) =
      (socle (A ⧸ IsRightIdeal.toAddSubgroup (socleSeries A n))).comap
        (Quotient.mk (socleSeries A n)).toMonoidHom := by
  rfl

@[grind =] theorem mem_socleSeries_zero_iff {x : A} : x ∈ socleSeries A 0 ↔ x = 0 := by
  rw [socleSeries_zero, Subgroup.mem_bot, one_eq_zero]

/-- An element $x \in A$ lies in `RightBrace.socleSeries` $A$ $(n + 1)$ iff its class in
$A / \mathrm{Soc}_n(A)$ lies in `RightBrace.socle`. -/
theorem mem_socleSeries_succ_iff_mk_mem_socle {n : ℕ} {x : A} :
    x ∈ socleSeries A (n + 1) ↔
      Quotient.mk (socleSeries A n) x ∈
        socle (A ⧸ IsRightIdeal.toAddSubgroup (socleSeries A n)) := by
  rfl

/-- An element $x \in A$ lies in `RightBrace.socleSeries` $A$ $(n + 1)$ iff
$\mathrm{ringMul}(a, x) \in \mathrm{Soc}_n(A)$ for all $a \in A$. -/
theorem mem_socleSeries_succ_iff {n : ℕ} {x : A} :
    x ∈ socleSeries A (n + 1) ↔ ∀ a : A, ringMul a x ∈ socleSeries A n := by
  rw [mem_socleSeries_succ_iff_mk_mem_socle, mem_socle_iff_ringMul]
  refine ⟨fun h a ↦ ?_, fun h q ↦ ?_⟩
  · have ha := h (Quotient.mk (socleSeries A n) a)
    rwa [← (Quotient.mk (socleSeries A n)).map_ringMul a x, Quotient.mk_eq_zero_iff] at ha
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective (socleSeries A n) q
    rw [← (Quotient.mk (socleSeries A n)).map_ringMul a x, Quotient.mk_eq_zero_iff]; exact h a

/-- The first term $\mathrm{Soc}_1(A)$ of `RightBrace.socleSeries` equals `RightBrace.socle` $A$. -/
@[simp, grind =] theorem socleSeries_one_eq_socle : socleSeries A 1 = socle A := by
  ext x; simp only [mem_socleSeries_succ_iff, mem_socleSeries_zero_iff, mem_socle_iff_ringMul]

/-- Each term of `RightBrace.socleSeries` is contained in the next. -/
theorem socleSeries_le_succ (n : ℕ) : socleSeries A n ≤ socleSeries A (n + 1) := fun _ hx ↦
  mem_socleSeries_succ_iff.mpr fun a ↦ IsIdeal.ringMul_mem_left a hx

/-- The ascending socle series `RightBrace.socleSeries` $A$ is monotone. -/
theorem socleSeries_mono : Monotone (socleSeries A) :=
  monotone_nat_of_le_succ socleSeries_le_succ

/-- If `RightBrace.socle` $A = \bot$, then `RightBrace.socleSeries` $A$ $n = \bot$ for all $n$. -/
theorem socleSeries_eq_bot_of_socle_eq_bot (h : socle A = ⊥) (n : ℕ) :
    socleSeries A n = ⊥ := by
  induction n with
  | zero => exact socleSeries_zero
  | succ n ih =>
    ext x; rw [mem_socleSeries_succ_iff, ih]; simp only [Subgroup.mem_bot, one_eq_zero]
    rw [← mem_socle_iff_ringMul, h, Subgroup.mem_bot, one_eq_zero]

/-- Right-associated iterated ring product $b_1 * (b_2 * (\cdots * (b_n * a)\cdots))$. -/
def rightFoldRingMul (bs : List A) (a : A) : A := bs.foldr ringMul a

/-- Definitional equality for `RightBrace.rightFoldRingMul`. -/
theorem rightFoldRingMul_def (bs : List A) (a : A) :
    rightFoldRingMul bs a = bs.foldr ringMul a := by rfl

@[simp, grind =] theorem rightFoldRingMul_nil (a : A) : rightFoldRingMul [] a = a := by rfl

@[simp, grind =] theorem rightFoldRingMul_cons (b : A) (bs : List A) (a : A) :
    rightFoldRingMul (b :: bs) a = ringMul b (rightFoldRingMul bs a) := by rfl

@[simp, grind =] theorem rightFoldRingMul_concat (bs : List A) (b a : A) :
    rightFoldRingMul (bs ++ [b]) a = rightFoldRingMul bs (ringMul b a) := by
  induction bs with
  | nil => rw [List.nil_append, rightFoldRingMul_cons, rightFoldRingMul_nil, rightFoldRingMul_nil]
  | cons c cs ih => simp only [List.cons_append, rightFoldRingMul_cons, ih]

/-- **Iterated ring-product characterization**: $a \in \mathrm{Soc}_n(A)$ iff
$b_1 * (b_2 * (\cdots * (b_n * a)\cdots)) = 0$ for all $b_1, \dots, b_n \in A$. -/
theorem mem_socleSeries_iff_rightFoldRingMul {n : ℕ} {a : A} :
    a ∈ socleSeries A n ↔ ∀ bs : List A, bs.length = n → rightFoldRingMul bs a = 0 := by
  induction n generalizing a with
  | zero =>
    rw [mem_socleSeries_zero_iff]
    exact ⟨fun ha bs hbs ↦ by rw [List.length_eq_zero_iff.mp hbs, rightFoldRingMul_nil, ha],
      fun h ↦ by simpa only [rightFoldRingMul_nil] using h [] rfl⟩
  | succ n ih =>
    rw [mem_socleSeries_succ_iff]; constructor
    · intro h cs hlen
      cases cs using List.reverseRecOn with
      | nil => cases hlen
      | append_singleton bs b =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        rw [rightFoldRingMul_concat]; exact (ih.mp (h b)) bs hlen
    · intro h b; rw [ih]; intro bs hbs
      rw [← rightFoldRingMul_concat]; exact h (bs ++ [b]) (by simp [hbs])

end YangBaxter.RightBrace

namespace NonUnitalRing

/-- Right-associated $(n + 1)$-fold product $f(0) * (f(1) * \cdots * f(n))$ in a multiplicative
type $R$. -/
def finProd {R : Type*} [Mul R] : ∀ {n : ℕ}, (Fin (n + 1) → R) → R
  | 0, f => f 0
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

@[simp, grind =] theorem finProd_zero {R : Type*} [Mul R] (f : Fin 1 → R) :
    finProd f = f 0 := by rfl

@[simp, grind =] theorem finProd_succ {R : Type*} [Mul R] {n : ℕ} (f : Fin (n + 2) → R) :
    finProd f = f 0 * finProd (fun i ↦ f i.succ) := by rfl

/-- Embedding `NonUnitalRing.finProd` into `Unitization ℤ R` agrees with `List.prod`. -/
theorem inr_finProd {R : Type*} [NonUnitalRing R] :
    ∀ {n : ℕ} (f : Fin (n + 1) → R),
      ((finProd f : R) : Unitization ℤ R) =
        (List.ofFn fun i : Fin (n + 1) ↦ (f i : Unitization ℤ R)).prod
  | 0, f => by simp [finProd]
  | _ + 1, f => by
    rw [finProd_succ, Unitization.inr_mul, inr_finProd (fun i ↦ f i.succ)]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]

end NonUnitalRing

namespace YangBaxter

namespace RingOfTwoSidedBrace

/-- Extracting the brace element of `NonUnitalRing.finProd` in
`PaperLib.YangBaxter.RingOfTwoSidedBrace` $A$ coincides with `RightBrace.rightFoldRingMul`. -/
theorem toBrace_finProd {A : Type*} [TwoSidedBrace A] :
    ∀ {n : ℕ} (f : Fin (n + 1) → PaperLib.YangBaxter.RingOfTwoSidedBrace A),
      (NonUnitalRing.finProd f).toBrace =
        RightBrace.rightFoldRingMul (List.ofFn fun i : Fin n ↦ (f i.castSucc).toBrace)
          (f (Fin.last n)).toBrace
  | 0, f => by simp [NonUnitalRing.finProd_zero]
  | _ + 1, f => by
    rw [NonUnitalRing.finProd_succ, PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_mul,
      LeftBrace.ringMul_apply, ← RightBrace.ringMul_apply, toBrace_finProd (fun i ↦ f i.succ),
      List.ofFn_succ, RightBrace.rightFoldRingMul_cons]
    rfl

end RingOfTwoSidedBrace

namespace TwoSidedBrace

/-- **Nilpotency criterion for two-sided braces**: $\mathrm{Soc}_n(A) = A$ iff every
$(n + 1)$-fold product vanishes in the Jacobson radical ring
`PaperLib.YangBaxter.RingOfTwoSidedBrace` $A$. -/
theorem socleSeries_eq_top_iff {A : Type*} [TwoSidedBrace A] (n : ℕ) :
    RightBrace.socleSeries A n = ⊤ ↔
      ∀ f : Fin (n + 1) → PaperLib.YangBaxter.RingOfTwoSidedBrace A,
        NonUnitalRing.finProd f = 0 := by
  rw [Subgroup.eq_top_iff']; constructor
  · intro h f
    have ha := (RightBrace.mem_socleSeries_iff_rightFoldRingMul.mp (h (f (Fin.last n)).toBrace))
      (List.ofFn fun i : Fin n ↦ (f i.castSucc).toBrace) List.length_ofFn
    exact PaperLib.YangBaxter.RingOfTwoSidedBrace.ext
      (by rw [RingOfTwoSidedBrace.toBrace_finProd, ha]; rfl)
  · intro h a; rw [RightBrace.mem_socleSeries_iff_rightFoldRingMul]; intro bs hbs
    let g : Fin n → PaperLib.YangBaxter.RingOfTwoSidedBrace A := fun i ↦
      PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace (bs[i.val]'(hbs ▸ i.isLt))
    let f : Fin (n + 1) → PaperLib.YangBaxter.RingOfTwoSidedBrace A :=
      Fin.snoc g (PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace a)
    have hf := congrArg PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace (h f)
    have hlist : (List.ofFn fun i : Fin n ↦ (f i.castSucc).toBrace) = bs := by
      refine List.ext_getElem (by simp [hbs]) fun i hi1 hi2 ↦ ?_; simp [f, g]
    have hlast : (f (Fin.last n)).toBrace = a := by simp [f]
    rw [RingOfTwoSidedBrace.toBrace_finProd, hlist, hlast] at hf; exact hf

/-- Equivalent unitization formulation of `TwoSidedBrace.socleSeries_eq_top_iff` via `List.prod`.
-/
theorem socleSeries_eq_top_iff_list_prod {A : Type*} [TwoSidedBrace A] (n : ℕ) :
    RightBrace.socleSeries A n = ⊤ ↔
      ∀ f : Fin (n + 1) → PaperLib.YangBaxter.RingOfTwoSidedBrace A,
        (List.ofFn fun i : Fin (n + 1) ↦
          (f i : Unitization ℤ (PaperLib.YangBaxter.RingOfTwoSidedBrace A))).prod = 0 := by
  rw [socleSeries_eq_top_iff]; refine forall_congr' fun f ↦ ?_
  rw [← NonUnitalRing.inr_finProd, ← Unitization.inr_zero (R := ℤ)]
  exact Unitization.inr_injective.eq_iff.symm

end TwoSidedBrace

end YangBaxter

end SocleSeries

section Witnesses

namespace YangBaxter

/-- Carrier type for an $8$-element right brace on $(\mathbb{Z}/2\mathbb{Z})^3$ with trivial socle
and trivial ascending socle series. -/
structure Unitri3F2RightBrace where
  /-- Construct an element of `Unitri3F2RightBrace` from coordinates in `ZMod 2`. -/
  mk ::
  /-- First coordinate in `ZMod 2`. -/
  x : ZMod 2
  /-- Second coordinate in `ZMod 2`. -/
  y : ZMod 2
  /-- Third coordinate in `ZMod 2`. -/
  z : ZMod 2
  deriving DecidableEq

namespace Unitri3F2RightBrace

/-- Extensionality for `Unitri3F2RightBrace`. -/
@[ext] theorem ext {u v : Unitri3F2RightBrace}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

/-- Equivalence between `Unitri3F2RightBrace` and `ZMod 2 × ZMod 2 × ZMod 2`. -/
@[expose]
def equiv : Unitri3F2RightBrace ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
  ⟨fun u ↦ (u.x, u.y, u.z), fun p ↦ mk p.1 p.2.1 p.2.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `Unitri3F2RightBrace.equiv`. -/
theorem equiv_def : (equiv : Unitri3F2RightBrace → ZMod 2 × ZMod 2 × ZMod 2) =
    fun u ↦ (u.x, u.y, u.z) := rfl

@[simp, grind =] theorem equiv_apply (u : Unitri3F2RightBrace) : equiv u = (u.x, u.y, u.z) := rfl

@[simp, grind =] theorem equiv_symm_apply (p : ZMod 2 × ZMod 2 × ZMod 2) :
    equiv.symm p = mk p.1 p.2.1 p.2.2 := rfl

/-- `Unitri3F2RightBrace` has finite cardinality $8$. -/
instance instFintype : Fintype Unitri3F2RightBrace :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) equiv.symm

/-- `Unitri3F2RightBrace` is nontrivial. -/
instance instNontrivial : Nontrivial Unitri3F2RightBrace := ⟨⟨mk 0 0 0, mk 0 0 1, by decide⟩⟩

/-- Componentwise additive commutative group structure on `Unitri3F2RightBrace`. -/
instance instAddCommGroup : AddCommGroup Unitri3F2RightBrace where
  zero := mk 0 0 0; add u v := mk (u.x + v.x) (u.y + v.y) (u.z + v.z)
  neg u := mk (-u.x) (-u.y) (-u.z); sub u v := mk (u.x - v.x) (u.y - v.y) (u.z - v.z)
  nsmul n u := mk (n • u.x) (n • u.y) (n • u.z); zsmul n u := mk (n • u.x) (n • u.y) (n • u.z)
  add_assoc u v w := ext (add_assoc u.x v.x w.x) (add_assoc u.y v.y w.y) (add_assoc u.z v.z w.z)
  zero_add u := ext (zero_add u.x) (zero_add u.y) (zero_add u.z)
  add_zero u := ext (add_zero u.x) (add_zero u.y) (add_zero u.z)
  neg_add_cancel u := ext (neg_add_cancel u.x) (neg_add_cancel u.y) (neg_add_cancel u.z)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.x v.x) (sub_eq_add_neg u.y v.y)
    (sub_eq_add_neg u.z v.z)
  nsmul_zero u := ext (zero_nsmul u.x) (zero_nsmul u.y) (zero_nsmul u.z)
  nsmul_succ n u := ext (succ_nsmul u.x n) (succ_nsmul u.y n) (succ_nsmul u.z n)
  zsmul_zero' u := ext (zero_zsmul u.x) (zero_zsmul u.y) (zero_zsmul u.z)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.x) (SubNegMonoid.zsmul_succ' n u.y)
    (SubNegMonoid.zsmul_succ' n u.z)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.x) (SubNegMonoid.zsmul_neg' n u.y)
    (SubNegMonoid.zsmul_neg' n u.z)
  add_comm u v := ext (add_comm u.x v.x) (add_comm u.y v.y) (add_comm u.z v.z)

@[simp, grind =] theorem x_zero : (0 : Unitri3F2RightBrace).x = 0 := rfl

@[simp, grind =] theorem y_zero : (0 : Unitri3F2RightBrace).y = 0 := rfl

@[simp, grind =] theorem z_zero : (0 : Unitri3F2RightBrace).z = 0 := rfl

@[simp, grind =] theorem x_add (u v : Unitri3F2RightBrace) : (u + v).x = u.x + v.x := rfl

@[simp, grind =] theorem y_add (u v : Unitri3F2RightBrace) : (u + v).y = u.y + v.y := rfl

@[simp, grind =] theorem z_add (u v : Unitri3F2RightBrace) : (u + v).z = u.z + v.z := rfl

/-- Right $\lambda$-action map for `Unitri3F2RightBrace`. -/
@[expose]
def lam (v u : Unitri3F2RightBrace) : Unitri3F2RightBrace :=
  mk (u.x + v.z * u.y + (v.y + v.x * v.z) * u.z) (u.y + (v.x + v.y + v.y * v.z) * u.z) u.z

/-- Circle multiplication map for `Unitri3F2RightBrace`. -/
@[expose]
def mulOp (u v : Unitri3F2RightBrace) : Unitri3F2RightBrace := lam v u + v

private theorem lam_add (v a b : Unitri3F2RightBrace) : lam v (a + b) = lam v a + lam v b := by
  apply ext <;> dsimp only [lam] <;> simp only [x_add, y_add, z_add] <;> ring

private theorem coeff1_mul (b c : Unitri3F2RightBrace) : (mulOp b c).z = c.z + b.z := by
  revert b c; decide

private theorem coeff2_mul (b c : Unitri3F2RightBrace) :
    (mulOp b c).y + (mulOp b c).x * (mulOp b c).z =
      (c.y + c.x * c.z) + c.z * (b.x + b.y + b.y * b.z) + (b.y + b.x * b.z) := by
  revert b c; decide

private theorem coeff3_mul (b c : Unitri3F2RightBrace) :
    (mulOp b c).x + (mulOp b c).y + (mulOp b c).y * (mulOp b c).z =
      (c.x + c.y + c.y * c.z) + (b.x + b.y + b.y * b.z) := by
  revert b c; decide

private theorem lam_mul_apply (b c a : Unitri3F2RightBrace) :
    lam (mulOp b c) a = lam c (lam b a) := by
  apply ext
  · dsimp only [lam]; rw [coeff2_mul, coeff1_mul]; ring
  · dsimp only [lam]; rw [coeff3_mul]; ring
  · rfl

/-- Multiplicative group structure of order $8$ on `Unitri3F2RightBrace`. -/
instance instGroup : Group Unitri3F2RightBrace where
  one := mk 0 0 0; mul := mulOp; inv u := mk u.x (u.y + u.x * u.z) u.z
  mul_assoc a b c := by
    change mulOp (mulOp a b) c = mulOp a (mulOp b c)
    calc mulOp (mulOp a b) c = lam c (lam b a + b) + c := rfl
      _ = (lam c (lam b a) + lam c b) + c := by rw [lam_add]
      _ = lam (mulOp b c) a + (lam c b + c) := by rw [lam_mul_apply, add_assoc]
      _ = mulOp a (mulOp b c) := rfl
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- `Unitri3F2RightBrace` is a genuine $8$-element right brace. -/
instance instRightBrace : RightBrace Unitri3F2RightBrace where
  add_mul_add_self a b c := by
    change mulOp (a + b) c + c = mulOp a c + mulOp b c
    calc mulOp (a + b) c + c = lam c (a + b) + c + c := rfl
      _ = (lam c a + lam c b) + c + c := by rw [lam_add]
      _ = (lam c a + c) + (lam c b + c) := by abel
      _ = mulOp a c + mulOp b c := rfl

@[simp, grind =] theorem x_mul (u v : Unitri3F2RightBrace) :
    (u * v).x = u.x + v.z * u.y + (v.y + v.x * v.z) * u.z + v.x := rfl

@[simp, grind =] theorem y_mul (u v : Unitri3F2RightBrace) :
    (u * v).y = u.y + (v.x + v.y + v.y * v.z) * u.z + v.y := rfl

@[simp, grind =] theorem z_mul (u v : Unitri3F2RightBrace) : (u * v).z = u.z + v.z := rfl

/-- `Unitri3F2RightBrace` fails `RightBrace.IsTrivial`. -/
theorem not_isTrivial : ¬ RightBrace.IsTrivial Unitri3F2RightBrace := by
  intro h; have hy := congrArg y (h (mk 0 0 1) (mk 1 0 0)); revert hy; decide

/-- The socle of `Unitri3F2RightBrace` is trivial ($\bot$). -/
theorem socle_eq_bot : RightBrace.socle Unitri3F2RightBrace = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro u hu; rw [RightBrace.mem_socle_iff] at hu
  have h1 := hu (mk 0 1 0); have h2 := hu (mk 0 0 1)
  have hx1 := congrArg x h1; have hx2 := congrArg x h2; have hy2 := congrArg y h2
  clear hu h1 h2
  revert u hx1 hx2 hy2; decide

/-- Every term of the ascending socle series of `Unitri3F2RightBrace` is trivial ($\bot$). -/
theorem socleSeries_eq_bot (n : ℕ) : RightBrace.socleSeries Unitri3F2RightBrace n = ⊥ :=
  RightBrace.socleSeries_eq_bot_of_socle_eq_bot socle_eq_bot n

end Unitri3F2RightBrace

namespace RightBrace

/-- `RightBrace.socleSeries ZMod4LeftBraceᵐᵒᵖ 1 ≠ ⊤` and `2 = ⊤`. -/
theorem zmod4Op_socleSeries_one_ne_top_and_two_eq_top :
    socleSeries ZMod4LeftBraceᵐᵒᵖ 1 ≠ ⊤ ∧ socleSeries ZMod4LeftBraceᵐᵒᵖ 2 = ⊤ := by
  refine ⟨by rw [socleSeries_one_eq_socle]; exact zmod4Op_socle_ne_bot_and_ne_top.2, ?_⟩
  rw [Subgroup.eq_top_iff']; intro a; rw [mem_socleSeries_iff_rightFoldRingMul]; intro bs hbs
  match bs with
  | [b₁, b₂] =>
    obtain ⟨u₁, rfl⟩ := MulOpposite.op_surjective b₁
    obtain ⟨u₂, rfl⟩ := MulOpposite.op_surjective b₂
    obtain ⟨ua, rfl⟩ := MulOpposite.op_surjective a
    rw [rightFoldRingMul_cons, rightFoldRingMul_cons, rightFoldRingMul_nil,
      ringMul_apply, ringMul_apply]
    apply MulOpposite.unop_injective
    change (((ua * u₂ - u₂ - ua) * u₁) - u₁ - (ua * u₂ - u₂ - ua)) = 0
    revert u₁ u₂ ua; decide
  | [] | [_] | _ :: _ :: _ :: _ => cases hbs

/-- `ZMod4LeftBrace` (as a `TwoSidedBrace`) satisfies `socleSeries ZMod4LeftBrace 1 ≠ ⊤` and
`socleSeries ZMod4LeftBrace 2 = ⊤`. -/
theorem zmod4_socleSeries_one_ne_top_and_two_eq_top :
    socleSeries ZMod4LeftBrace 1 ≠ ⊤ ∧ socleSeries ZMod4LeftBrace 2 = ⊤ := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · rw [socleSeries_one_eq_socle] at htop
    have h1 := mem_socle_iff.mp (htop ▸ Subgroup.mem_top (ZMod4LeftBrace.mk 1))
      (ZMod4LeftBrace.mk 1)
    revert h1; decide
  · rw [TwoSidedBrace.socleSeries_eq_top_iff]; intro f
    apply PaperLib.YangBaxter.RingOfTwoSidedBrace.ext
    simp only [NonUnitalRing.finProd_succ, NonUnitalRing.finProd_zero,
      PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_mul]
    have hdec : ∀ x₀ x₁ x₂ : ZMod4LeftBrace,
        LeftBrace.ringMul x₀ (LeftBrace.ringMul x₁ x₂) = 0 := by decide
    exact hdec (f 0).toBrace (f (Fin.succ 0)).toBrace (f (Fin.succ 0).succ).toBrace

section AdjointStrictUpperTri3Rat

open scoped PaperLib.NonUnitalRing

/-- `PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat` is a
non-commutative two-sided brace. -/
theorem adjoint_strictUpperTri3Rat_noncommutative :
    (PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE01 :
        PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat) *
      PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE12 ≠
      PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE12 *
        PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE01 := by
  intro h; have hr := congrArg PaperLib.YangBaxter.AdjointBrace.toRing h
  rw [PaperLib.YangBaxter.AdjointBrace.toRing_mul,
    PaperLib.YangBaxter.AdjointBrace.toRing_mul] at hr
  have hmul : PaperLib.NonUnitalRing.strictUpperE01 * PaperLib.NonUnitalRing.strictUpperE12 =
      PaperLib.NonUnitalRing.strictUpperE12 * PaperLib.NonUnitalRing.strictUpperE01 := by
    rw [add_comm PaperLib.NonUnitalRing.strictUpperE12 PaperLib.NonUnitalRing.strictUpperE01] at hr
    exact add_left_cancel hr
  exact PaperLib.NonUnitalRing.strictUpperTri3Rat_noncommutative hmul

/-- On `PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat`,
`socleSeries ... 1 ≠ ⊤`. -/
theorem adjoint_strictUpperTri3Rat_socleSeries_one_ne_top :
    socleSeries (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat)
      1 ≠ ⊤ := by
  intro htop; rw [TwoSidedBrace.socleSeries_eq_top_iff] at htop
  have h12 := congrArg
    (fun x : PaperLib.YangBaxter.RingOfTwoSidedBrace
        (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat) ↦
      x.toBrace.toRing)
    (htop ![PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace
        (PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE01),
      PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace
        (PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE12)])
  have h21 := congrArg
    (fun x : PaperLib.YangBaxter.RingOfTwoSidedBrace
        (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat) ↦
      x.toBrace.toRing)
    (htop ![PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace
        (PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE12),
      PaperLib.YangBaxter.RingOfTwoSidedBrace.ofBrace
        (PaperLib.YangBaxter.AdjointBrace.ofRing PaperLib.NonUnitalRing.strictUpperE01)])
  simp only [NonUnitalRing.finProd_succ, NonUnitalRing.finProd_zero,
    PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_mul, LeftBrace.ringMul_apply,
    PaperLib.YangBaxter.AdjointBrace.toRing_sub, PaperLib.YangBaxter.AdjointBrace.toRing_mul,
    PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_zero,
    PaperLib.YangBaxter.AdjointBrace.toRing_zero] at h12 h21
  have e12 :
      PaperLib.NonUnitalRing.strictUpperE01 * PaperLib.NonUnitalRing.strictUpperE12 = 0 := by
    rw [← h12]; abel
  have e21 :
      PaperLib.NonUnitalRing.strictUpperE12 * PaperLib.NonUnitalRing.strictUpperE01 = 0 := by
    rw [← h21]; abel
  exact PaperLib.NonUnitalRing.strictUpperTri3Rat_noncommutative (e12.trans e21.symm)

private theorem strictUpperTri3Rat_triple_mul_eq_zero
    (A B C : PaperLib.NonUnitalRing.strictUpperTri3Rat) : A * (B * C) = 0 := by
  refine Subtype.ext ?_; ext i j
  let MA : Matrix (Fin 3) (Fin 3) ℚ := A; let MB : Matrix (Fin 3) (Fin 3) ℚ := B
  let MC : Matrix (Fin 3) (Fin 3) ℚ := C; change (MA * (MB * MC)) i j = 0
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hki : k ≤ i
  · have hA : MA i k = 0 := A.property i k hki; simp [hA]
  · by_cases hlk : l ≤ k
    · have hB : MB k l = 0 := B.property k l hlk; simp [hB]
    · have hjl : j ≤ l := by omega
      have hC : MC l j = 0 := C.property l j hjl; simp [hC]

/-- On `PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat`,
`socleSeries ... 2 = ⊤` and `3 = ⊤`. -/
theorem adjoint_strictUpperTri3Rat_socleSeries_two_and_three_eq_top :
    socleSeries (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat)
      2 = ⊤ ∧
      socleSeries (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat)
        3 = ⊤ := by
  have h2 :
      socleSeries (PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat)
        2 = ⊤ := by
    rw [TwoSidedBrace.socleSeries_eq_top_iff]; intro f
    apply PaperLib.YangBaxter.RingOfTwoSidedBrace.ext
    apply PaperLib.YangBaxter.AdjointBrace.ext
    have h012 := strictUpperTri3Rat_triple_mul_eq_zero
      (f 0).toBrace.toRing (f 1).toBrace.toRing (f 2).toBrace.toRing
    simp only [NonUnitalRing.finProd_succ, NonUnitalRing.finProd_zero,
      PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_mul, LeftBrace.ringMul_apply,
      PaperLib.YangBaxter.AdjointBrace.toRing_sub, PaperLib.YangBaxter.AdjointBrace.toRing_mul,
      PaperLib.YangBaxter.RingOfTwoSidedBrace.toBrace_zero,
      PaperLib.YangBaxter.AdjointBrace.toRing_zero]
    rw [← h012]; noncomm_ring
  exact ⟨h2, top_unique (h2 ▸ socleSeries_le_succ 2)⟩

end AdjointStrictUpperTri3Rat

private theorem dihedral6_ringMul_snd (u v : Dihedral6LeftBrace) : (u * v - v - u).snd = 0 := by
  rw [Dihedral6LeftBrace.snd_sub, Dihedral6LeftBrace.snd_sub, Dihedral6LeftBrace.snd_mul]; abel

private theorem dihedral6_mul_of_snd_zero {u v : Dihedral6LeftBrace} (hu : u.snd = 0) :
    u * v = v + u := by
  apply Dihedral6LeftBrace.ext
  · rw [Dihedral6LeftBrace.fst_mul, hu]; simp [add_comm]
  · rw [Dihedral6LeftBrace.snd_mul, Dihedral6LeftBrace.snd_add, hu, zero_add, add_zero]

/-- On `Dihedral6LeftBraceᵐᵒᵖ`, `MulOpposite.op (Dihedral6LeftBrace.mk 1 0)` lies in
`RightBrace.socle`, `MulOpposite.op (Dihedral6LeftBrace.mk 0 1)` does not, `Dihedral6LeftBraceᵐᵒᵖ`
is not simple, `socleSeries ... 1 ≠ ⊤`, and `socleSeries ... 2 = ⊤`. -/
theorem dihedral6Op_socle_and_socleSeries_witness :
    ¬ IsTrivial Dihedral6LeftBraceᵐᵒᵖ ∧
      MulOpposite.op (Dihedral6LeftBrace.mk 1 0) ∈ socle Dihedral6LeftBraceᵐᵒᵖ ∧
      MulOpposite.op (Dihedral6LeftBrace.mk 0 1) ∉ socle Dihedral6LeftBraceᵐᵒᵖ ∧
      ¬ IsSimple Dihedral6LeftBraceᵐᵒᵖ ∧
      socleSeries Dihedral6LeftBraceᵐᵒᵖ 1 ≠ ⊤ ∧
      socleSeries Dihedral6LeftBraceᵐᵒᵖ 2 = ⊤ := by
  have hnt : ¬ IsTrivial Dihedral6LeftBraceᵐᵒᵖ := fun h ↦ by
    have h1 := congrArg (fun x : Dihedral6LeftBraceᵐᵒᵖ ↦ x.unop)
      (h (MulOpposite.op (Dihedral6LeftBrace.mk 1 0)) (MulOpposite.op (Dihedral6LeftBrace.mk 0 1)))
    revert h1; decide
  have hmem : MulOpposite.op (Dihedral6LeftBrace.mk 1 0) ∈ socle Dihedral6LeftBraceᵐᵒᵖ := by
    rw [mem_socle_iff]; intro b; obtain ⟨hb, rfl⟩ := MulOpposite.op_surjective b
    apply MulOpposite.unop_injective; exact dihedral6_mul_of_snd_zero rfl
  have hnmem : MulOpposite.op (Dihedral6LeftBrace.mk 0 1) ∉ socle Dihedral6LeftBraceᵐᵒᵖ := by
    intro h; have h1 := congrArg (fun x : Dihedral6LeftBraceᵐᵒᵖ ↦ x.unop)
      (mem_socle_iff.mp h (MulOpposite.op (Dihedral6LeftBrace.mk 1 0)))
    revert h1; decide
  have hbot : socle Dihedral6LeftBraceᵐᵒᵖ ≠ ⊥ := fun hb ↦ by
    have hm := hmem; rw [hb, Subgroup.mem_bot] at hm
    have h1 := congrArg (fun x : Dihedral6LeftBraceᵐᵒᵖ ↦ x.unop.fst) hm; revert h1; decide
  have htop : socle Dihedral6LeftBraceᵐᵒᵖ ≠ ⊤ := fun ht ↦ hnmem (ht ▸ Subgroup.mem_top _)
  have hnsimp : ¬ IsSimple Dihedral6LeftBraceᵐᵒᵖ := fun hS ↦
    ((isSimple_iff.mp hS).2 (socle Dihedral6LeftBraceᵐᵒᵖ) instIsIdealSocle).elim hbot htop
  have hs1 : socleSeries Dihedral6LeftBraceᵐᵒᵖ 1 ≠ ⊤ := by rw [socleSeries_one_eq_socle]; exact htop
  have hs2 : socleSeries Dihedral6LeftBraceᵐᵒᵖ 2 = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro a; rw [mem_socleSeries_iff_rightFoldRingMul]; intro bs hbs
    match bs with
    | [b₁, b₂] =>
      obtain ⟨u₁, rfl⟩ := MulOpposite.op_surjective b₁
      obtain ⟨u₂, rfl⟩ := MulOpposite.op_surjective b₂
      obtain ⟨ua, rfl⟩ := MulOpposite.op_surjective a
      rw [rightFoldRingMul_cons, rightFoldRingMul_cons, rightFoldRingMul_nil,
        ringMul_apply, ringMul_apply]
      apply MulOpposite.unop_injective
      change (ua * u₂ - u₂ - ua) * u₁ - u₁ - (ua * u₂ - u₂ - ua) = 0
      rw [dihedral6_mul_of_snd_zero (dihedral6_ringMul_snd ua u₂)]; abel
    | [] | [_] | _ :: _ :: _ :: _ => cases hbs
  exact ⟨hnt, hmem, hnmem, hnsimp, hs1, hs2⟩

/-- Positive separation witness: nontrivial centerless right brace with $\mathrm{Soc}_n(A) = \bot$.
-/
theorem exists_nontrivial_socle_eq_bot :
    ∃ (A : Type) (inst : RightBrace A), Nontrivial A ∧
      @socle A inst = ⊥ ∧ ∀ n : ℕ, @socleSeries A inst n = ⊥ :=
  ⟨Unitri3F2RightBrace, inferInstance, inferInstance,
    Unitri3F2RightBrace.socle_eq_bot, Unitri3F2RightBrace.socleSeries_eq_bot⟩

/-- Positive separation witness for `RightBrace.IsSimple` on a nontrivial carrier. -/
theorem exists_nontrivial_isSimple :
    ∃ (A : Type) (inst : RightBrace A), Nontrivial A ∧ @IsSimple A inst :=
  ⟨TrivialRightBrace (ZMod 2), inferInstance, inferInstance, isSimple_trivialRightBrace_zmod2⟩

/-- Negative separation witness for `RightBrace.IsSimple` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isSimple :
    ∃ (A : Type) (inst : RightBrace A), Nontrivial A ∧ ¬ @IsSimple A inst :=
  ⟨Dihedral6LeftBraceᵐᵒᵖ, inferInstance, inferInstance,
    dihedral6Op_socle_and_socleSeries_witness.2.2.2.1⟩

end RightBrace

end YangBaxter

end Witnesses
