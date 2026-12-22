module

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Right Leibniz Bimodules, Semidirect Products, and Low-Degree Cohomology

This module develops Loday–Pirashvili representations (bimodules), semidirect products, and
low-degree cochain cohomology for right Leibniz algebras over arbitrary commutative rings:

- **Right Leibniz bimodules** (`RightLeibnizAlgebra.Bimodule`): `R`-modules `V` equipped with
  `R`-bilinear left and right actions `rhoL, rhoR : L →ₗ[R] (V →ₗ[R] V)` satisfying the three
  Loday–Pirashvili right Leibniz representation identities, together with the trivial bimodule
  (`Bimodule.trivial`), the adjoint bimodule (`Bimodule.adjoint`), and derived action identities
  (`Bimodule.rhoL_rhoL_add_rhoR`, `Bimodule.rhoR_lie_self`, `Bimodule.rhoR_lie_add_swap`).
- **Semidirect products**: the `R`-bilinear semidirect bracket (`Bimodule.semidirectBracket`),
  its split characterization (`Bimodule.semidirectBracket_rightLeibniz_iff`) showing that the
  semidirect bracket on `L × V` satisfies the right Leibniz identity if and only if `(rhoL, rhoR)`
  forms a `Bimodule`, and the bundled right Leibniz algebra `Bimodule.Semidirect ρ` with split
  exact sequence morphisms (`Semidirect.inl`, `Semidirect.inr`, `Semidirect.fstHom`).
- **Low-degree Loday–Pirashvili cohomology**: cochain differentials `Bimodule.d0`, `Bimodule.d1`,
  `Bimodule.d2`, square-zero identities `Bimodule.d1_d0` and `Bimodule.d2_d1`, cocycle and
  coboundary submodules `Bimodule.cocycle1`, `Bimodule.coboundary1Submodule`,
  `Bimodule.cocycle2`, `Bimodule.coboundary2Submodule`, and cohomology `R`-modules
  `Bimodule.Cohomology0`, `Bimodule.Cohomology1`, `Bimodule.Cohomology2`.
- **Non-alternating witness**: explicit non-Lie witnesses (`Bimodule.exists_d1_diag_ne_zero` and
  `Bimodule.exists_semidirect_adjoint_lie_self_ne_zero`) on `RightLeibnizWitness R` over any
  nontrivial commutative ring `R`, showing in particular that right Leibniz `1`-coboundaries need
  not vanish on the diagonal even in characteristic `2`.

## Main declarations

- `RightLeibnizAlgebra.Bimodule`, `RightLeibnizAlgebra.Bimodule.trivial`,
  `RightLeibnizAlgebra.Bimodule.adjoint`, `RightLeibnizAlgebra.Bimodule.rhoL_rhoL_add_rhoR`.
- `RightLeibnizAlgebra.Bimodule.semidirectBracket`,
  `RightLeibnizAlgebra.Bimodule.semidirectBracket_rightLeibniz_iff`,
  `RightLeibnizAlgebra.Bimodule.Semidirect`.
- `RightLeibnizAlgebra.Bimodule.d0`, `RightLeibnizAlgebra.Bimodule.d1`,
  `RightLeibnizAlgebra.Bimodule.d2`, `RightLeibnizAlgebra.Bimodule.d1_d0`,
  `RightLeibnizAlgebra.Bimodule.d2_d1`, `RightLeibnizAlgebra.Bimodule.cocycle1`,
  `RightLeibnizAlgebra.Bimodule.coboundary1Submodule`, `RightLeibnizAlgebra.Bimodule.cocycle2`,
  `RightLeibnizAlgebra.Bimodule.coboundary2Submodule`, `RightLeibnizAlgebra.Bimodule.Cohomology0`,
  `RightLeibnizAlgebra.Bimodule.Cohomology1`, `RightLeibnizAlgebra.Bimodule.Cohomology2`.
- `RightLeibnizAlgebra.Bimodule.exists_d1_diag_ne_zero`,
  `RightLeibnizAlgebra.Bimodule.exists_semidirect_adjoint_lie_self_ne_zero`.

## References

* Xueru Wu, Yao Ma, Liangyun Chen, *Deformations of relative Rota-Baxter operators on Leibniz
  Triple Systems*, arXiv:2210.04589 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace RightLeibnizAlgebra

/-! ### Right Leibniz bimodules and canonical examples -/

/-- A bimodule (representation) `(V; ρˡ, ρʳ)` of a right Leibniz `R`-algebra `(L, [·, ·])`
consists of `R`-bilinear left and right actions `rhoL, rhoR : L →ₗ[R] (V →ₗ[R] V)` satisfying the
three Loday–Pirashvili right Leibniz representation identities. -/
@[ext]
structure Bimodule (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V] where
  /-- Left action `ρˡ(x) v` (corresponding to `⁅x, v⁆`). -/
  rhoL : L →ₗ[R] (V →ₗ[R] V)
  /-- Right action `ρʳ(x) v` (corresponding to `⁅v, x⁆`). -/
  rhoR : L →ₗ[R] (V →ₗ[R] V)
  /-- First Loday–Pirashvili identity: `ρˡ(⁅x, y⁆) v = ρʳ(y)(ρˡ(x) v) - ρˡ(x)(ρʳ(y) v)`. -/
  rhoL_lie_comm : ∀ (x y : L) (v : V),
    rhoL ⁅x, y⁆ v = rhoR y (rhoL x v) - rhoL x (rhoR y v)
  /-- Second Loday–Pirashvili identity: `ρˡ(⁅x, y⁆) v = ρˡ(x)(ρˡ(y) v) + ρʳ(y)(ρˡ(x) v)`. -/
  rhoL_lie_add : ∀ (x y : L) (v : V),
    rhoL ⁅x, y⁆ v = rhoL x (rhoL y v) + rhoR y (rhoL x v)
  /-- Third Loday–Pirashvili identity: `ρʳ(⁅x, y⁆) v = ρʳ(y)(ρʳ(x) v) - ρʳ(x)(ρʳ(y) v)`. -/
  rhoR_lie : ∀ (x y : L) (v : V),
    rhoR ⁅x, y⁆ v = rhoR y (rhoR x v) - rhoR x (rhoR y v)

namespace Bimodule

section Trivial

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- The trivial right Leibniz bimodule structure on `V` with vanishing left and right actions. -/
def trivial : Bimodule R L V where
  rhoL := 0
  rhoR := 0
  rhoL_lie_comm _ _ _ := by simp
  rhoL_lie_add _ _ _ := by simp
  rhoR_lie _ _ _ := by simp

@[simp, grind =]
theorem trivial_rhoL : (trivial R L V).rhoL = 0 := by rfl

@[simp, grind =]
theorem trivial_rhoR : (trivial R L V).rhoR = 0 := by rfl

/-- `Bimodule R L V` is inhabited by the trivial bimodule `trivial R L V`. -/
instance instInhabited : Inhabited (Bimodule R L V) := ⟨trivial R L V⟩

end Trivial

section Adjoint

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The adjoint bimodule of a right Leibniz algebra `L` on itself:
`ρˡ(x) v = ⁅x, v⁆` and `ρʳ(x) v = ⁅v, x⁆`. -/
def adjoint : Bimodule R L L where
  rhoL :=
    { toFun := fun x ↦
        { toFun := fun v ↦ ⁅x, v⁆
          map_add' := fun _ _ ↦ RightLeibnizRing.lie_add _ _ _
          map_smul' := fun _ _ ↦ RightLeibnizAlgebra.lie_smul _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightLeibnizRing.add_lie _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightLeibnizAlgebra.smul_lie _ _ _ }
  rhoR :=
    { toFun := fun x ↦
        { toFun := fun v ↦ ⁅v, x⁆
          map_add' := fun _ _ ↦ RightLeibnizRing.add_lie _ _ _
          map_smul' := fun _ _ ↦ RightLeibnizAlgebra.smul_lie _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightLeibnizRing.lie_add _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightLeibnizAlgebra.lie_smul _ _ _ }
  rhoL_lie_comm x y v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h := RightLeibnizRing.lie_leibniz x v y
    rw [h]; abel
  rhoL_lie_add x y v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h := RightLeibnizRing.lie_leibniz x y v
    rw [h]; abel
  rhoR_lie x y v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact RightLeibnizRing.lie_leibniz v x y

@[simp, grind =]
theorem adjoint_rhoL (x v : L) : (adjoint R L).rhoL x v = ⁅x, v⁆ := by rfl

@[simp, grind =]
theorem adjoint_rhoR (x v : L) : (adjoint R L).rhoR x v = ⁅v, x⁆ := by rfl

end Adjoint

section ActionIdentities

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Immediate consequence of the first two bimodule axioms:
`ρˡ(x)(ρˡ(y) v) + ρˡ(x)(ρʳ(y) v) = 0`. -/
theorem rhoL_rhoL_add_rhoR (ρ : Bimodule R L V) (x y : L) (v : V) :
    ρ.rhoL x (ρ.rhoL y v) + ρ.rhoL x (ρ.rhoR y v) = 0 := by
  have h1 := ρ.rhoL_lie_comm x y v
  have h2 := ρ.rhoL_lie_add x y v
  have hdiff : (ρ.rhoL x (ρ.rhoL y v) + ρ.rhoR y (ρ.rhoL x v)) -
      (ρ.rhoR y (ρ.rhoL x v) - ρ.rhoL x (ρ.rhoR y v)) = 0 := by
    rw [← h2, ← h1, sub_self]
  calc
    ρ.rhoL x (ρ.rhoL y v) + ρ.rhoL x (ρ.rhoR y v)
      = (ρ.rhoL x (ρ.rhoL y v) + ρ.rhoR y (ρ.rhoL x v)) -
          (ρ.rhoR y (ρ.rhoL x v) - ρ.rhoL x (ρ.rhoR y v)) := by abel
    _ = 0 := hdiff

/-- Diagonal brackets `⁅x, x⁆` annihilate every right Leibniz bimodule from the right. -/
@[simp]
theorem rhoR_lie_self (ρ : Bimodule R L V) (x : L) (v : V) : ρ.rhoR ⁅x, x⁆ v = 0 := by
  rw [ρ.rhoR_lie x x v, sub_self]

/-- Symmetrized brackets `⁅x, y⁆ + ⁅y, x⁆` annihilate every right Leibniz bimodule from the
right. -/
theorem rhoR_lie_add_swap (ρ : Bimodule R L V) (x y : L) (v : V) :
    ρ.rhoR (⁅x, y⁆ + ⁅y, x⁆) v = 0 := by
  rw [map_add, LinearMap.add_apply, ρ.rhoR_lie x y v, ρ.rhoR_lie y x v]; abel

end ActionIdentities

/-! ### Semidirect product characterization and algebra structure -/

section SemidirectSection

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Candidate `R`-bilinear semidirect bracket `[(x, u), (y, v)] = (⁅x, y⁆, rhoL x v + rhoR y u)`
on `L × V` determined by two `R`-bilinear maps `rhoL, rhoR : L →ₗ[R] (V →ₗ[R] V)`. -/
def semidirectBracket (rhoL rhoR : L →ₗ[R] (V →ₗ[R] V)) :
    (L × V) →ₗ[R] (L × V) →ₗ[R] (L × V) where
  toFun p :=
    { toFun := fun q ↦ (⁅p.1, q.1⁆, rhoL p.1 q.2 + rhoR q.1 p.2)
      map_add' := fun q₁ q₂ ↦ by
        ext
        · exact RightLeibnizRing.lie_add p.1 q₁.1 q₂.1
        · simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply]; abel
      map_smul' := fun c q ↦ by
        ext
        · exact RightLeibnizAlgebra.lie_smul c p.1 q.1
        · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, LinearMap.smul_apply,
            RingHom.id_apply, smul_add] }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    ext
    · exact RightLeibnizRing.add_lie p₁.1 p₂.1 q.1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, map_add]; abel
  map_smul' c p := LinearMap.ext fun q ↦ by
    ext
    · exact RightLeibnizAlgebra.smul_lie c p.1 q.1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
        Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]

/-- Explicit pair formula for `Bimodule.semidirectBracket`. -/
theorem semidirectBracket_def (rhoL rhoR : L →ₗ[R] (V →ₗ[R] V)) (p q : L × V) :
    semidirectBracket rhoL rhoR p q = (⁅p.1, q.1⁆, rhoL p.1 q.2 + rhoR q.1 p.2) := by rfl

/-- First coordinate of `semidirectBracket rhoL rhoR p q`. -/
@[simp, grind =]
theorem semidirectBracket_fst (rhoL rhoR : L →ₗ[R] (V →ₗ[R] V)) (p q : L × V) :
    (semidirectBracket rhoL rhoR p q).1 = ⁅p.1, q.1⁆ := by rfl

/-- Second coordinate of `semidirectBracket rhoL rhoR p q`. -/
@[simp, grind =]
theorem semidirectBracket_snd (rhoL rhoR : L →ₗ[R] (V →ₗ[R] V)) (p q : L × V) :
    (semidirectBracket rhoL rhoR p q).2 = rhoL p.1 q.2 + rhoR q.1 p.2 := by rfl

/-- Semidirect split characterization: `semidirectBracket rhoL rhoR` satisfies the right Leibniz
identity on `L × V` if and only if `(rhoL, rhoR)` satisfies the three `Bimodule` axioms. -/
theorem semidirectBracket_rightLeibniz_iff (rhoL rhoR : L →ₗ[R] (V →ₗ[R] V)) :
    (∀ p q s : L × V,
      semidirectBracket rhoL rhoR p (semidirectBracket rhoL rhoR q s) =
        semidirectBracket rhoL rhoR (semidirectBracket rhoL rhoR p q) s -
          semidirectBracket rhoL rhoR (semidirectBracket rhoL rhoR p s) q) ↔
      Nonempty { ρ : Bimodule R L V // ρ.rhoL = rhoL ∧ ρ.rhoR = rhoR } := by
  constructor
  · intro h
    have hcomm : ∀ (x y : L) (v : V),
        rhoL ⁅x, y⁆ v = rhoR y (rhoL x v) - rhoL x (rhoR y v) := fun x y v ↦ by
      have hs := congrArg Prod.snd (h (x, 0) (0, v) (y, 0))
      simp only [semidirectBracket_snd, semidirectBracket_fst, Prod.snd_sub, map_zero,
        RightLeibnizRing.zero_lie, RightLeibnizRing.lie_zero, zero_add, add_zero] at hs
      have h' := eq_add_of_sub_eq hs.symm
      rw [add_comm] at h'
      exact eq_sub_of_add_eq h'.symm
    have hadd : ∀ (x y : L) (v : V),
        rhoL ⁅x, y⁆ v = rhoL x (rhoL y v) + rhoR y (rhoL x v) := fun x y v ↦ by
      have hs := congrArg Prod.snd (h (x, 0) (y, 0) (0, v))
      simp only [semidirectBracket_snd, semidirectBracket_fst, Prod.snd_sub, map_zero,
        RightLeibnizRing.lie_zero, zero_add, add_zero] at hs
      exact eq_add_of_sub_eq hs.symm
    have hR : ∀ (x y : L) (v : V),
        rhoR ⁅x, y⁆ v = rhoR y (rhoR x v) - rhoR x (rhoR y v) := fun x y v ↦ by
      have hs := congrArg Prod.snd (h (0, v) (x, 0) (y, 0))
      simp only [semidirectBracket_snd, semidirectBracket_fst, Prod.snd_sub, map_zero,
        RightLeibnizRing.zero_lie, zero_add, add_zero] at hs
      exact hs
    exact ⟨⟨⟨rhoL, rhoR, hcomm, hadd, hR⟩, rfl, rfl⟩⟩
  · rintro ⟨⟨ρ, rfl, rfl⟩⟩ p q s
    ext
    · exact RightLeibnizRing.lie_leibniz p.1 q.1 s.1
    · simp only [semidirectBracket_snd, semidirectBracket_fst, Prod.snd_sub, map_add]
      have h1 := ρ.rhoL_lie_comm p.1 s.1 q.2
      have h2 := ρ.rhoL_lie_add p.1 q.1 s.2
      have h3 := ρ.rhoR_lie q.1 s.1 p.2
      rw [h1, h2, h3]
      abel

/-- Carrier wrapper for the semidirect product right Leibniz algebra `L ⊕ V` associated to
`ρ : Bimodule R L V`. -/
@[ext]
structure Semidirect (_ρ : Bimodule R L V) : Type (max v w) where
  /-- First (`L`) component. -/
  fst : L
  /-- Second (`V`) component. -/
  snd : V

/-- Addition on `Semidirect ρ`. -/
instance Semidirect.instAdd (ρ : Bimodule R L V) : Add ρ.Semidirect :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

/-- Zero on `Semidirect ρ`. -/
instance Semidirect.instZero (ρ : Bimodule R L V) : Zero ρ.Semidirect :=
  ⟨⟨0, 0⟩⟩

/-- Negation on `Semidirect ρ`. -/
instance Semidirect.instNeg (ρ : Bimodule R L V) : Neg ρ.Semidirect :=
  ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

/-- Subtraction on `Semidirect ρ`. -/
instance Semidirect.instSub (ρ : Bimodule R L V) : Sub ρ.Semidirect :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

/-- `R`-scalar multiplication on `Semidirect ρ`. -/
instance Semidirect.instSMul (ρ : Bimodule R L V) : SMul R ρ.Semidirect :=
  ⟨fun c p ↦ ⟨c • p.fst, c • p.snd⟩⟩

/-- `Semidirect ρ` is inhabited by `0`. -/
instance Semidirect.instInhabited (ρ : Bimodule R L V) : Inhabited ρ.Semidirect := ⟨0⟩

@[simp] theorem Semidirect.zero_fst (ρ : Bimodule R L V) : (0 : ρ.Semidirect).fst = 0 := by rfl

@[simp] theorem Semidirect.zero_snd (ρ : Bimodule R L V) : (0 : ρ.Semidirect).snd = 0 := by rfl

@[simp] theorem Semidirect.add_fst (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (p + q).fst = p.fst + q.fst := by rfl

@[simp] theorem Semidirect.add_snd (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (p + q).snd = p.snd + q.snd := by rfl

@[simp] theorem Semidirect.sub_fst (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (p - q).fst = p.fst - q.fst := by rfl

@[simp] theorem Semidirect.sub_snd (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (p - q).snd = p.snd - q.snd := by rfl

@[simp] theorem Semidirect.neg_fst (ρ : Bimodule R L V) (p : ρ.Semidirect) :
    (-p).fst = -p.fst := by rfl

@[simp] theorem Semidirect.neg_snd (ρ : Bimodule R L V) (p : ρ.Semidirect) :
    (-p).snd = -p.snd := by rfl

@[simp] theorem Semidirect.smul_fst (ρ : Bimodule R L V) (c : R) (p : ρ.Semidirect) :
    (c • p).fst = c • p.fst := by rfl

@[simp] theorem Semidirect.smul_snd (ρ : Bimodule R L V) (c : R) (p : ρ.Semidirect) :
    (c • p).snd = c • p.snd := by rfl

/-- Additive group structure on `Semidirect ρ`. -/
instance Semidirect.instAddCommGroup (ρ : Bimodule R L V) : AddCommGroup ρ.Semidirect where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `R`-module structure on `Semidirect ρ`. -/
instance Semidirect.instModule (ρ : Bimodule R L V) : Module R ρ.Semidirect where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- Bracket `[(x, u), (y, v)] = ([x, y], ρˡ(x) v + ρʳ(y) u)` on `Semidirect ρ`. -/
instance Semidirect.instBracket (ρ : Bimodule R L V) : Bracket ρ.Semidirect ρ.Semidirect :=
  ⟨fun p q ↦ ⟨⁅p.fst, q.fst⁆, ρ.rhoL p.fst q.snd + ρ.rhoR q.fst p.snd⟩⟩

@[simp]
theorem Semidirect.bracket_fst (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (⁅p, q⁆ : ρ.Semidirect).fst = ⁅p.fst, q.fst⁆ := by rfl

@[simp]
theorem Semidirect.bracket_snd (ρ : Bimodule R L V) (p q : ρ.Semidirect) :
    (⁅p, q⁆ : ρ.Semidirect).snd = ρ.rhoL p.fst q.snd + ρ.rhoR q.fst p.snd := by rfl

/-- Right Leibniz ring structure on the semidirect product `L ⊕ V`. -/
instance Semidirect.instRightLeibnizRing (ρ : Bimodule R L V) :
    RightLeibnizRing ρ.Semidirect where
  add_lie p q s := by
    ext
    · exact RightLeibnizRing.add_lie p.fst q.fst s.fst
    · simp only [Semidirect.bracket_snd, Semidirect.add_fst, Semidirect.add_snd, map_add,
        LinearMap.add_apply]
      abel
  lie_add p q s := by
    ext
    · exact RightLeibnizRing.lie_add p.fst q.fst s.fst
    · simp only [Semidirect.bracket_snd, Semidirect.add_fst, Semidirect.add_snd, map_add,
        LinearMap.add_apply]
      abel
  lie_leibniz p q s := by
    ext
    · exact RightLeibnizRing.lie_leibniz p.fst q.fst s.fst
    · simp only [Semidirect.bracket_snd, Semidirect.bracket_fst, Semidirect.sub_snd, map_add]
      have h1 := ρ.rhoL_lie_comm p.fst s.fst q.snd
      have h2 := ρ.rhoL_lie_add p.fst q.fst s.snd
      have h3 := ρ.rhoR_lie q.fst s.fst p.snd
      rw [h1, h2, h3]
      abel

/-- Right Leibniz `R`-algebra structure on the semidirect product `L ⊕ V`. -/
instance Semidirect.instRightLeibnizAlgebra (ρ : Bimodule R L V) :
    RightLeibnizAlgebra R ρ.Semidirect where
  smul_lie c p q := by
    ext
    · exact RightLeibnizAlgebra.smul_lie c p.fst q.fst
    · simp only [Semidirect.bracket_snd, Semidirect.smul_fst, Semidirect.smul_snd, map_smul,
        LinearMap.smul_apply, smul_add]
  lie_smul c p q := by
    ext
    · exact RightLeibnizAlgebra.lie_smul c p.fst q.fst
    · simp only [Semidirect.bracket_snd, Semidirect.smul_fst, Semidirect.smul_snd, map_smul,
        LinearMap.smul_apply, smul_add]

/-- Canonical right Leibniz algebra inclusion `L → L ⋉ V`. -/
def Semidirect.inl (ρ : Bimodule R L V) : RightLeibnizHom R L ρ.Semidirect where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' _ _ := by ext <;> simp

@[simp]
theorem Semidirect.inl_apply (ρ : Bimodule R L V) (x : L) :
    Semidirect.inl ρ x = ⟨x, 0⟩ := by rfl

/-- Canonical `R`-linear inclusion `V →ₗ[R] L ⋉ V` as an abelian subalgebra. -/
def Semidirect.inr (ρ : Bimodule R L V) : V →ₗ[R] ρ.Semidirect where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
theorem Semidirect.inr_apply (ρ : Bimodule R L V) (v : V) :
    Semidirect.inr ρ v = ⟨0, v⟩ := by rfl

/-- Canonical projection `L ⋉ V → L` as a right Leibniz algebra homomorphism. -/
def Semidirect.fstHom (ρ : Bimodule R L V) : RightLeibnizHom R ρ.Semidirect L where
  toFun p := p.fst
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  map_lie' _ _ := by rfl

@[simp]
theorem Semidirect.fstHom_apply (ρ : Bimodule R L V) (p : ρ.Semidirect) :
    Semidirect.fstHom ρ p = p.fst := by rfl

end SemidirectSection

/-! ### Low-degree Loday–Pirashvili right-Leibniz differentials and cohomology -/

section Cohomology

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- `0`-coboundary operator `d⁰ : V →ₗ[R] (L →ₗ[R] V)` given by `(d⁰ v) x = ρˡ(x) v`. -/
def d0 (ρ : Bimodule R L V) : V →ₗ[R] (L →ₗ[R] V) :=
  ρ.rhoL.flip

/-- Definitional equality `ρ.d0 = ρ.rhoL.flip`. -/
theorem d0_def (ρ : Bimodule R L V) : ρ.d0 = ρ.rhoL.flip := by rfl

/-- Evaluation formula `(ρ.d0 v) x = ρ.rhoL x v` for the degree-`0` differential. -/
@[simp, grind =]
theorem d0_apply (ρ : Bimodule R L V) (v : V) (x : L) : ρ.d0 v x = ρ.rhoL x v := by rfl

/-- `1`-coboundary operator `d¹ : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] V)` of a right Leibniz
algebra: `(d¹ f)(x, y) = ρˡ(x) f(y) + ρʳ(y) f(x) - f(⁅x, y⁆)`. -/
def d1 (ρ : Bimodule R L V) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ρ.rhoL x (f y) + ρ.rhoR y (f x) - f ⁅x, y⁆
          map_add' := fun a b ↦ by simp; abel
          map_smul' := fun c a ↦ by simp [smul_add, smul_sub] }
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by simp; abel
      map_smul' := fun c a ↦ LinearMap.ext fun y ↦ by simp [smul_add, smul_sub] }
  map_add' f g := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp; abel
  map_smul' c f := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [smul_add, smul_sub]

/-- Evaluation formula for the degree-`1` differential `ρ.d1`. -/
@[simp, grind =]
theorem d1_apply (ρ : Bimodule R L V) (f : L →ₗ[R] V) (x y : L) :
    ρ.d1 f x y = ρ.rhoL x (f y) + ρ.rhoR y (f x) - f ⁅x, y⁆ := by rfl

/-- `2`-coboundary operator `d² : (L →ₗ[R] L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V)` of a
right Leibniz algebra:
`(d² g)(x, y, z) = ρˡ(x) g(y, z) - ρʳ(z) g(x, y) + ρʳ(y) g(x, z)
  + g(x, ⁅y, z⁆) - g(⁅x, y⁆, z) + g(⁅x, z⁆, y)`. -/
def d2 (ρ : Bimodule R L V) :
    (L →ₗ[R] L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) where
  toFun g :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦
                ρ.rhoL x (g y z) - ρ.rhoR z (g x y) + ρ.rhoR y (g x z) +
                  g x ⁅y, z⁆ - g ⁅x, y⁆ z + g ⁅x, z⁆ y
              map_add' := fun a b ↦ by simp; abel
              map_smul' := fun c a ↦ by simp [smul_add, smul_sub] }
          map_add' := fun a b ↦ LinearMap.ext fun z ↦ by simp; abel
          map_smul' := fun c a ↦ LinearMap.ext fun z ↦ by simp [smul_add, smul_sub] }
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp; abel
      map_smul' := fun c a ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        simp [smul_add, smul_sub] }
  map_add' g₁ g₂ := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp; abel
  map_smul' c g := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp [smul_add, smul_sub]

/-- Evaluation formula for the degree-`2` differential `ρ.d2`. -/
@[simp, grind =]
theorem d2_apply (ρ : Bimodule R L V) (g : L →ₗ[R] L →ₗ[R] V) (x y z : L) :
    ρ.d2 g x y z =
      ρ.rhoL x (g y z) - ρ.rhoR z (g x y) + ρ.rhoR y (g x z) +
        g x ⁅y, z⁆ - g ⁅x, y⁆ z + g ⁅x, z⁆ y := by rfl

/-- Square-zero identity `d¹ ∘ d⁰ = 0` for right Leibniz cohomology. -/
@[simp]
theorem d1_d0 (ρ : Bimodule R L V) : ρ.d1.comp ρ.d0 = 0 := by
  ext v x y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d1_apply, d0_apply]
  rw [ρ.rhoL_lie_add x y v]
  abel

/-- Pointwise form of `d¹ ∘ d⁰ = 0`: `ρ.d1 (ρ.d0 v) = 0` for every `v : V`. -/
@[simp]
theorem d1_d0_apply (ρ : Bimodule R L V) (v : V) : ρ.d1 (ρ.d0 v) = 0 :=
  DFunLike.congr_fun ρ.d1_d0 v

/-- Square-zero identity `d² ∘ d¹ = 0` for right Leibniz cohomology. -/
@[simp]
theorem d2_d1 (ρ : Bimodule R L V) : ρ.d2.comp ρ.d1 = 0 := by
  ext f x y z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d2_apply, d1_apply, map_sub, map_add]
  have hf := congrArg f (RightLeibnizRing.lie_leibniz x y z)
  simp only [map_sub] at hf
  have h1 := ρ.rhoL_lie_comm x z (f y)
  have h2 := ρ.rhoL_lie_add x y (f z)
  have h3 := ρ.rhoR_lie y z (f x)
  rw [hf, h1, h2, h3]
  abel

/-- Pointwise form of `d² ∘ d¹ = 0`: `ρ.d2 (ρ.d1 f) = 0` for every `f : L →ₗ[R] V`. -/
@[simp]
theorem d2_d1_apply (ρ : Bimodule R L V) (f : L →ₗ[R] V) : ρ.d2 (ρ.d1 f) = 0 :=
  DFunLike.congr_fun ρ.d2_d1 f

/-- Space of `1`-cocycles `Z¹(L, V) = ker d¹`. -/
def cocycle1 (ρ : Bimodule R L V) : Submodule R (L →ₗ[R] V) :=
  LinearMap.ker ρ.d1

/-- Definitional equality `ρ.cocycle1 = LinearMap.ker ρ.d1`. -/
theorem cocycle1_def (ρ : Bimodule R L V) : ρ.cocycle1 = LinearMap.ker ρ.d1 := by rfl

@[simp, grind =]
theorem mem_cocycle1_iff (ρ : Bimodule R L V) {f : L →ₗ[R] V} :
    f ∈ ρ.cocycle1 ↔ ρ.d1 f = 0 := by rfl

/-- Every `1`-coboundary in `range ρ.d0` is a `1`-cocycle in `ρ.cocycle1`. -/
theorem range_d0_le_cocycle1 (ρ : Bimodule R L V) : LinearMap.range ρ.d0 ≤ ρ.cocycle1 := by
  rintro _ ⟨v, rfl⟩
  exact ρ.d1_d0_apply v

/-- Submodule of `1`-coboundaries `im d⁰` inside `Z¹(L, V)`. -/
def coboundary1Submodule (ρ : Bimodule R L V) : Submodule R ρ.cocycle1 :=
  (LinearMap.range ρ.d0).comap ρ.cocycle1.subtype

/-- Definitional equality for `ρ.coboundary1Submodule`. -/
theorem coboundary1Submodule_def (ρ : Bimodule R L V) :
    ρ.coboundary1Submodule = (LinearMap.range ρ.d0).comap ρ.cocycle1.subtype := by rfl

@[simp, grind =]
theorem mem_coboundary1Submodule_iff (ρ : Bimodule R L V) {φ : ρ.cocycle1} :
    φ ∈ ρ.coboundary1Submodule ↔ ∃ v : V, ρ.d0 v = φ.val := by
  simp [coboundary1Submodule_def, Submodule.mem_comap]

/-- Space of `2`-cocycles `Z²(L, V) = ker d²`. -/
def cocycle2 (ρ : Bimodule R L V) : Submodule R (L →ₗ[R] L →ₗ[R] V) :=
  LinearMap.ker ρ.d2

/-- Definitional equality `ρ.cocycle2 = LinearMap.ker ρ.d2`. -/
theorem cocycle2_def (ρ : Bimodule R L V) : ρ.cocycle2 = LinearMap.ker ρ.d2 := by rfl

@[simp, grind =]
theorem mem_cocycle2_iff (ρ : Bimodule R L V) {g : L →ₗ[R] L →ₗ[R] V} :
    g ∈ ρ.cocycle2 ↔ ρ.d2 g = 0 := by rfl

/-- Every `2`-coboundary in `range ρ.d1` is a `2`-cocycle in `ρ.cocycle2`. -/
theorem range_d1_le_cocycle2 (ρ : Bimodule R L V) : LinearMap.range ρ.d1 ≤ ρ.cocycle2 := by
  rintro _ ⟨f, rfl⟩
  exact ρ.d2_d1_apply f

/-- Submodule of `2`-coboundaries `im d¹` inside `Z²(L, V)`. -/
def coboundary2Submodule (ρ : Bimodule R L V) : Submodule R ρ.cocycle2 :=
  (LinearMap.range ρ.d1).comap ρ.cocycle2.subtype

/-- Definitional equality for `ρ.coboundary2Submodule`. -/
theorem coboundary2Submodule_def (ρ : Bimodule R L V) :
    ρ.coboundary2Submodule = (LinearMap.range ρ.d1).comap ρ.cocycle2.subtype := by rfl

@[simp, grind =]
theorem mem_coboundary2Submodule_iff (ρ : Bimodule R L V) {φ : ρ.cocycle2} :
    φ ∈ ρ.coboundary2Submodule ↔ ∃ α : L →ₗ[R] V, ρ.d1 α = φ.val := by
  simp [coboundary2Submodule_def, Submodule.mem_comap]

/-- Zeroth right Leibniz cohomology `R`-module `H⁰(L, V) = ker d⁰`. -/
@[expose] def Cohomology0 (ρ : Bimodule R L V) : Type w :=
  LinearMap.ker ρ.d0

/-- Additive commutative group structure on `H⁰(L, V)`. -/
instance instAddCommGroupCohomology0 (ρ : Bimodule R L V) :
    AddCommGroup ρ.Cohomology0 :=
  inferInstanceAs (AddCommGroup (LinearMap.ker ρ.d0))

/-- `R`-module structure on `H⁰(L, V)`. -/
instance instModuleCohomology0 (ρ : Bimodule R L V) : Module R ρ.Cohomology0 :=
  inferInstanceAs (Module R (LinearMap.ker ρ.d0))

/-- Canonical `R`-linear equivalence `ρ.Cohomology0 ≃ₗ[R] LinearMap.ker ρ.d0`. -/
def coh0EquivKer (ρ : Bimodule R L V) : ρ.Cohomology0 ≃ₗ[R] LinearMap.ker ρ.d0 :=
  LinearEquiv.refl R _

/-- Construct a degree-`0` cohomology class from `v : V` satisfying `ρ.d0 v = 0`. -/
def mkCohomology0 (ρ : Bimodule R L V) (v : V) (hv : ρ.d0 v = 0) : ρ.Cohomology0 :=
  (⟨v, hv⟩ : LinearMap.ker ρ.d0)

/-- Underlying invariant vector in `V` of a class in `ρ.Cohomology0`. -/
def valCohomology0 (ρ : Bimodule R L V) : ρ.Cohomology0 →ₗ[R] V :=
  (LinearMap.ker ρ.d0).subtype

@[simp]
theorem valCohomology0_mk (ρ : Bimodule R L V) (v : V) (hv : ρ.d0 v = 0) :
    ρ.valCohomology0 (ρ.mkCohomology0 v hv) = v := by rfl

/-- Every element of `ρ.Cohomology0` lies in `ker ρ.d0`. -/
theorem d0_valCohomology0 (ρ : Bimodule R L V) (c : ρ.Cohomology0) :
    ρ.d0 (ρ.valCohomology0 c) = 0 := c.property

/-- The inclusion `ρ.valCohomology0 : ρ.Cohomology0 →ₗ[R] V` is injective. -/
theorem valCohomology0_injective (ρ : Bimodule R L V) :
    Function.Injective ρ.valCohomology0 := Subtype.coe_injective

/-- First right Leibniz cohomology `R`-module `H¹(L, V) = Z¹(L, V) / B¹(L, V)`. -/
@[expose] def Cohomology1 (ρ : Bimodule R L V) : Type (max v w) :=
  ρ.cocycle1 ⧸ ρ.coboundary1Submodule

/-- Additive commutative group structure on `H¹(L, V)`. -/
instance instAddCommGroupCohomology1 (ρ : Bimodule R L V) :
    AddCommGroup ρ.Cohomology1 :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `H¹(L, V)`. -/
instance instModuleCohomology1 (ρ : Bimodule R L V) : Module R ρ.Cohomology1 :=
  Submodule.Quotient.module _

/-- Quotient map `Z¹(L, V) →ₗ[R] H¹(L, V)`. -/
def mkCohomology1 (ρ : Bimodule R L V) : ρ.cocycle1 →ₗ[R] ρ.Cohomology1 :=
  Submodule.mkQ ρ.coboundary1Submodule

@[simp]
theorem mkCohomology1_eq_zero_iff (ρ : Bimodule R L V) (φ : ρ.cocycle1) :
    ρ.mkCohomology1 φ = 0 ↔ ∃ v : V, ρ.d0 v = φ.val := by
  change Submodule.Quotient.mk (p := ρ.coboundary1Submodule) φ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_coboundary1Submodule_iff]

/-- Two `1`-cocycles have the same class in `H¹(L, V)` iff `φ₂.1 - φ₁.1` is a `1`-coboundary
`d⁰(v)`. -/
theorem mkCohomology1_eq_iff (ρ : Bimodule R L V) (φ₁ φ₂ : ρ.cocycle1) :
    ρ.mkCohomology1 φ₁ = ρ.mkCohomology1 φ₂ ↔ ∃ v : V, φ₂.val - φ₁.val = ρ.d0 v := by
  have hdiff : ρ.mkCohomology1 φ₁ = ρ.mkCohomology1 φ₂ ↔ ρ.mkCohomology1 (φ₂ - φ₁) = 0 := by
    rw [map_sub, sub_eq_zero, eq_comm]
  rw [hdiff, mkCohomology1_eq_zero_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

/-- Symmetric difference form of `mkCohomology1_eq_iff`: `φ₁.1 - φ₂.1 = ρ.d0 v`. -/
theorem mkCohomology1_eq_iff_sub_left (ρ : Bimodule R L V) (φ₁ φ₂ : ρ.cocycle1) :
    ρ.mkCohomology1 φ₁ = ρ.mkCohomology1 φ₂ ↔ ∃ v : V, φ₁.val - φ₂.val = ρ.d0 v := by
  have hdiff : ρ.mkCohomology1 φ₁ = ρ.mkCohomology1 φ₂ ↔ ρ.mkCohomology1 (φ₁ - φ₂) = 0 := by
    rw [map_sub, sub_eq_zero]
  rw [hdiff, mkCohomology1_eq_zero_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

/-- Every class in `H¹(L, V)` lifts to a `1`-cocycle in `Z¹(L, V)`. -/
theorem mkCohomology1_surjective (ρ : Bimodule R L V) : Function.Surjective ρ.mkCohomology1 :=
  Submodule.mkQ_surjective _

/-- Descend an `R`-linear map on `1`-cocycles vanishing on `im d⁰` to `H¹(L, V)`. -/
def liftCohomology1 {M : Type*} [AddCommGroup M] [Module R M] (ρ : Bimodule R L V)
    (f : ρ.cocycle1 →ₗ[R] M) (hf : ∀ v : V, f ⟨ρ.d0 v, ρ.range_d0_le_cocycle1 ⟨v, rfl⟩⟩ = 0) :
    ρ.Cohomology1 →ₗ[R] M :=
  Submodule.liftQ ρ.coboundary1Submodule f (by
    rintro φ hφ
    rw [mem_coboundary1Submodule_iff] at hφ
    rcases hφ with ⟨v, hv⟩
    have hsub : φ = ⟨ρ.d0 v, ρ.range_d0_le_cocycle1 ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
    rw [hsub]
    exact hf v)

@[simp]
theorem liftCohomology1_mk {M : Type*} [AddCommGroup M] [Module R M] (ρ : Bimodule R L V)
    (f : ρ.cocycle1 →ₗ[R] M) (hf : ∀ v : V, f ⟨ρ.d0 v, ρ.range_d0_le_cocycle1 ⟨v, rfl⟩⟩ = 0)
    (φ : ρ.cocycle1) :
    ρ.liftCohomology1 f hf (ρ.mkCohomology1 φ) = f φ := by rfl

/-- Second right Leibniz cohomology `R`-module `H²(L, V) = Z²(L, V) / B²(L, V)`. -/
@[expose] def Cohomology2 (ρ : Bimodule R L V) : Type (max v w) :=
  ρ.cocycle2 ⧸ ρ.coboundary2Submodule

/-- Additive commutative group structure on `H²(L, V)`. -/
instance instAddCommGroupCohomology2 (ρ : Bimodule R L V) :
    AddCommGroup ρ.Cohomology2 :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `H²(L, V)`. -/
instance instModuleCohomology2 (ρ : Bimodule R L V) : Module R ρ.Cohomology2 :=
  Submodule.Quotient.module _

/-- Quotient map `Z²(L, V) →ₗ[R] H²(L, V)`. -/
def mkCohomology2 (ρ : Bimodule R L V) : ρ.cocycle2 →ₗ[R] ρ.Cohomology2 :=
  Submodule.mkQ ρ.coboundary2Submodule

@[simp]
theorem mkCohomology2_eq_zero_iff (ρ : Bimodule R L V) (φ : ρ.cocycle2) :
    ρ.mkCohomology2 φ = 0 ↔ ∃ α : L →ₗ[R] V, ρ.d1 α = φ.val := by
  change Submodule.Quotient.mk (p := ρ.coboundary2Submodule) φ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_coboundary2Submodule_iff]

/-- Two `2`-cocycles have the same class in `H²(L, V)` iff `φ₂.1 - φ₁.1` is a `2`-coboundary
`d¹(α)`. -/
theorem mkCohomology2_eq_iff (ρ : Bimodule R L V) (φ₁ φ₂ : ρ.cocycle2) :
    ρ.mkCohomology2 φ₁ = ρ.mkCohomology2 φ₂ ↔ ∃ α : L →ₗ[R] V, φ₂.val - φ₁.val = ρ.d1 α := by
  have hdiff : ρ.mkCohomology2 φ₁ = ρ.mkCohomology2 φ₂ ↔ ρ.mkCohomology2 (φ₂ - φ₁) = 0 := by
    rw [map_sub, sub_eq_zero, eq_comm]
  rw [hdiff, mkCohomology2_eq_zero_iff]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- Symmetric difference form of `mkCohomology2_eq_iff`: `φ₁.1 - φ₂.1 = ρ.d1 α`. -/
theorem mkCohomology2_eq_iff_sub_left (ρ : Bimodule R L V) (φ₁ φ₂ : ρ.cocycle2) :
    ρ.mkCohomology2 φ₁ = ρ.mkCohomology2 φ₂ ↔ ∃ α : L →ₗ[R] V, φ₁.val - φ₂.val = ρ.d1 α := by
  have hdiff : ρ.mkCohomology2 φ₁ = ρ.mkCohomology2 φ₂ ↔ ρ.mkCohomology2 (φ₁ - φ₂) = 0 := by
    rw [map_sub, sub_eq_zero]
  rw [hdiff, mkCohomology2_eq_zero_iff]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- Every class in `H²(L, V)` lifts to a `2`-cocycle in `Z²(L, V)`. -/
theorem mkCohomology2_surjective (ρ : Bimodule R L V) : Function.Surjective ρ.mkCohomology2 :=
  Submodule.mkQ_surjective _

/-- Descend an `R`-linear map on `2`-cocycles vanishing on `im d¹` to `H²(L, V)`. -/
def liftCohomology2 {M : Type*} [AddCommGroup M] [Module R M] (ρ : Bimodule R L V)
    (f : ρ.cocycle2 →ₗ[R] M)
    (hf : ∀ α : L →ₗ[R] V, f ⟨ρ.d1 α, ρ.range_d1_le_cocycle2 ⟨α, rfl⟩⟩ = 0) :
    ρ.Cohomology2 →ₗ[R] M :=
  Submodule.liftQ ρ.coboundary2Submodule f (by
    rintro φ hφ
    rw [mem_coboundary2Submodule_iff] at hφ
    rcases hφ with ⟨α, hα⟩
    have hsub : φ = ⟨ρ.d1 α, ρ.range_d1_le_cocycle2 ⟨α, rfl⟩⟩ := Subtype.ext hα.symm
    rw [hsub]
    exact hf α)

@[simp]
theorem liftCohomology2_mk {M : Type*} [AddCommGroup M] [Module R M] (ρ : Bimodule R L V)
    (f : ρ.cocycle2 →ₗ[R] M)
    (hf : ∀ α : L →ₗ[R] V, f ⟨ρ.d1 α, ρ.range_d1_le_cocycle2 ⟨α, rfl⟩⟩ = 0)
    (φ : ρ.cocycle2) :
    ρ.liftCohomology2 f hf (ρ.mkCohomology2 φ) = f φ := by rfl

end Cohomology

/-! ### Non-Lie and non-alternating coboundary witness -/

section Witness

/-- Over any nontrivial commutative ring `R`, the `1`-coboundary operator `d¹` of the adjoint
bimodule on `RightLeibnizWitness R` does not vanish identically on the diagonal, even in
characteristic `2`. -/
theorem exists_d1_diag_ne_zero {R : Type u} [CommRing R] [Nontrivial R] :
    ∃ (f : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R) (x : RightLeibnizWitness R),
      (adjoint R (RightLeibnizWitness R)).d1 f x x ≠ 0 := by
  refine ⟨LinearMap.id, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hsnd := congrArg RightLeibnizWitness.snd h
  simp only [d1_apply, adjoint_rhoL, adjoint_rhoR, LinearMap.id_coe, id_eq,
    RightLeibnizWitness.bracket_snd, mul_one, RightLeibnizWitness.zero_snd,
    add_sub_cancel_right] at hsnd
  exact one_ne_zero hsnd

/-- Over any nontrivial commutative ring `R`, the adjoint semidirect product of
`RightLeibnizWitness R` is genuinely non-Lie (fails `⁅p, p⁆ = 0`). -/
theorem exists_semidirect_adjoint_lie_self_ne_zero {R : Type u} [CommRing R] [Nontrivial R] :
    ∃ p : (adjoint R (RightLeibnizWitness R)).Semidirect, ⁅p, p⁆ ≠ 0 := by
  refine ⟨⟨⟨1, 0⟩, 0⟩, fun h ↦ ?_⟩
  have hfst := congrArg (RightLeibnizWitness.snd ∘ Semidirect.fst) h
  simp at hfst

end Witness

end Bimodule

end RightLeibnizAlgebra
