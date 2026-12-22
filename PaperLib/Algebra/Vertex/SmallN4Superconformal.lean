module

public import PaperLib.Algebra.LieSuperalgebra.Basic

/-!
# The Small $N=4$ Superconformal Lie Superalgebra

Constructs the small $N=4$ superconformal Lie superalgebra `SmallN4SCA K σ` in both the
Neveu--Schwarz (`.NS`) and Ramond (`.R`) sectors over any field `K` of characteristic zero,
equips it with its canonical `ZMod 2`-parity grading `smallN4Grading K σ`, adjoint weights
`adWeight σ`, conformal and $J_0$-charge degrees `confDeg` and `jChargeDeg`, and explicit
generator superbrackets `smallN4GenBracket`, and proves graded skew-symmetry and the graded
Jacobi identity to establish `instLieSuperalgebraSmallN4`.

## Main definitions

- `PaperLib.Algebra.Vertex.SmallN4.SmallN4Sector`, `PaperLib.Algebra.Vertex.SmallN4.SmallN4Gen`,
  `PaperLib.Algebra.Vertex.SmallN4.halfShift`, `PaperLib.Algebra.Vertex.SmallN4.fermShift`,
  `PaperLib.Algebra.Vertex.SmallN4.SmallN4Gen.parity`, `PaperLib.Algebra.Vertex.SmallN4.adWeight`,
  `PaperLib.Algebra.Vertex.SmallN4.confDeg`, `PaperLib.Algebra.Vertex.SmallN4.jChargeDeg`:
  sector index, mode generators, half-integer shifts, parity, adjoint weights, and Cartan
  eigenvalues.
- `PaperLib.Algebra.Vertex.SmallN4.SmallN4SCA`,
  `PaperLib.Algebra.Vertex.SmallN4.SmallN4SCA.equivFinsupp`,
  `PaperLib.Algebra.Vertex.SmallN4.gen`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4Grading`,
  `PaperLib.Algebra.Vertex.SmallN4.smallN4GenBracket`:
  carrier space, generators, `ZMod 2`-superspace grading, and generator superbrackets.

## Main results

- `PaperLib.Algebra.Vertex.SmallN4.adWeight_eq_six_confDeg_add_jChargeDeg`:
  compatibility between `adWeight`, `confDeg`, and `jChargeDeg`.
- `PaperLib.Algebra.Vertex.SmallN4.SmallN4SCA.eq_sum_gen`,
  `PaperLib.Algebra.Vertex.SmallN4.SmallN4SCA.mem_span_gen`,
  `PaperLib.Algebra.Vertex.SmallN4.SmallN4SCA.hom_ext`,
  `PaperLib.Algebra.Vertex.SmallN4.instDecompositionSmallN4Grading`,
  `PaperLib.Algebra.Vertex.SmallN4.instLieSuperalgebraSmallN4`,
  `PaperLib.Algebra.Vertex.SmallN4.bracket_gen`:
  basis expansion, graded direct-sum decomposition, and the Lie superalgebra instance on
  `SmallN4SCA K σ`.

## References

- A. Schwimmer and N. Seiberg, *Comments on the $N=2, 3, 4$ superconformal algebras in two
  dimensions*, Phys. Lett. B **184** (1987), 191--196.
- A. Sevrin, W. Troost, and A. Van Proeyen, *Superconformal algebras in two dimensions with $N=4$*,
  Phys. Lett. B **208** (1988), 447--450.
- V. G. Kac and M. Wakimoto, *Quantum reduction and representation theory of superconformal
  algebras*, Adv. Math. **185** (2004), 400--458.
* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Algebra.Vertex.SmallN4

open Superalgebra LieSuperalgebra
open scoped DirectSum

/-! ### 1. Sectors, Mode Generators, Weights, and the Small $N=4$ Lie Superalgebra -/

/-- Sector index for the small $N=4$ superconformal algebra: Neveu--Schwarz (`NS`) or Ramond (`R`).
-/
inductive SmallN4Sector
  | NS
  | R
  deriving DecidableEq

/-- Countable mode generator index for the small $N=4$ superconformal algebra: central element `C`,
Virasoro modes `L n`, $\mathfrak{sl}_2$ current modes `J0 n, Jp n, Jm n`, and four fermionic
supercurrent families `Gp k, Gm k, Gbp k, Gbm k` (indexed by `k : ℤ`, representing `k + 1/2` in
`.NS` and `k` in `.R`). -/
inductive SmallN4Gen
  | C
  | L (n : ℤ)
  | J0 (n : ℤ)
  | Jp (n : ℤ)
  | Jm (n : ℤ)
  | Gp (k : ℤ)
  | Gm (k : ℤ)
  | Gbp (k : ℤ)
  | Gbm (k : ℤ)
  deriving DecidableEq

/-- Non-exposed builder for `LinearOrder SmallN4Gen`. -/
@[instance_reducible]
noncomputable def mkLinearOrderSmallN4Gen : LinearOrder SmallN4Gen :=
  let key : SmallN4Gen → Lex (Fin 9 × ℤ)
    | .C => toLex (0, 0)
    | .L n => toLex (1, n)
    | .J0 n => toLex (2, n)
    | .Jp n => toLex (3, n)
    | .Jm n => toLex (4, n)
    | .Gp k => toLex (5, k)
    | .Gm k => toLex (6, k)
    | .Gbp k => toLex (7, k)
    | .Gbm k => toLex (8, k)
  LinearOrder.lift' key fun x y h ↦ by
    cases x <;> cases y <;> simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      Fin.reduceEq, false_and, true_and] at h <;> first | rfl | exact congrArg _ h

noncomputable instance instLinearOrderSmallN4Gen : LinearOrder SmallN4Gen :=
  mkLinearOrderSmallN4Gen

/-- Fermionic half-integer shift (`1/2` in `.NS`, `0` in `.R`). -/
def halfShift (σ : SmallN4Sector) : ℚ :=
  match σ with
  | .NS => 1 / 2
  | .R => 0

theorem halfShift_def (σ : SmallN4Sector) :
    halfShift σ = match σ with | .NS => 1 / 2 | .R => 0 := (rfl)

@[simp, grind =] theorem halfShift_NS : halfShift .NS = 1 / 2 := (rfl)
@[simp, grind =] theorem halfShift_R : halfShift .R = 0 := (rfl)

/-- Integer fermionic mode shift (`1` in `.NS`, `0` in `.R`). -/
def fermShift (σ : SmallN4Sector) : ℤ :=
  match σ with
  | .NS => 1
  | .R => 0

theorem fermShift_def (σ : SmallN4Sector) :
    fermShift σ = match σ with | .NS => 1 | .R => 0 := (rfl)

@[simp, grind =] theorem fermShift_NS : fermShift .NS = 1 := (rfl)
@[simp, grind =] theorem fermShift_R : fermShift .R = 0 := (rfl)

/-- `ZMod 2` parity of a generator: `0` for bosonic modes (`C, L, J0, Jp, Jm`) and `1` for
fermionic modes (`Gp, Gm, Gbp, Gbm`). -/
def SmallN4Gen.parity : SmallN4Gen → ZMod 2
  | .Gp _ | .Gm _ | .Gbp _ | .Gbm _ => 1
  | _ => 0

theorem SmallN4Gen.parity_def (g : SmallN4Gen) :
    g.parity = match g with
      | .Gp _ | .Gm _ | .Gbp _ | .Gbm _ => 1
      | _ => 0 := by cases g <;> rfl

@[simp, grind =] theorem SmallN4Gen.parity_C : SmallN4Gen.C.parity = 0 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_L (n : ℤ) : (SmallN4Gen.L n).parity = 0 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_J0 (n : ℤ) : (SmallN4Gen.J0 n).parity = 0 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Jp (n : ℤ) : (SmallN4Gen.Jp n).parity = 0 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Jm (n : ℤ) : (SmallN4Gen.Jm n).parity = 0 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Gp (k : ℤ) : (SmallN4Gen.Gp k).parity = 1 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Gm (k : ℤ) : (SmallN4Gen.Gm k).parity = 1 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Gbp (k : ℤ) : (SmallN4Gen.Gbp k).parity = 1 := (rfl)
@[simp, grind =] theorem SmallN4Gen.parity_Gbm (k : ℤ) : (SmallN4Gen.Gbm k).parity = 1 := (rfl)

/-- Integer adjoint weight of a mode with respect to the regular Cartan element
`h₀ = -(6 : K) • L₀ + J⁰₀`. Positive weights (`0 < adWeight σ g`) are annihilation modes, zero
weights (`adWeight σ g = 0`) span the Cartan subalgebra `{C, L₀, J⁰₀}`, and negative weights
(`adWeight σ g < 0`) are creation modes. -/
def adWeight (σ : SmallN4Sector) (g : SmallN4Gen) : ℤ :=
  match g with
  | .C => 0
  | .L n => 6 * n
  | .J0 n => 6 * n
  | .Jp n => 6 * n + 2
  | .Jm n => 6 * n - 2
  | .Gp k => 6 * k + match σ with | .NS => 4 | .R => 1
  | .Gbp k => 6 * k + match σ with | .NS => 4 | .R => 1
  | .Gm k => 6 * k + match σ with | .NS => 2 | .R => -1
  | .Gbm k => 6 * k + match σ with | .NS => 2 | .R => -1

theorem adWeight_def (σ : SmallN4Sector) (g : SmallN4Gen) :
    adWeight σ g = match g with
      | .C => 0
      | .L n => 6 * n
      | .J0 n => 6 * n
      | .Jp n => 6 * n + 2
      | .Jm n => 6 * n - 2
      | .Gp k => 6 * k + match σ with | .NS => 4 | .R => 1
      | .Gbp k => 6 * k + match σ with | .NS => 4 | .R => 1
      | .Gm k => 6 * k + match σ with | .NS => 2 | .R => -1
      | .Gbm k => 6 * k + match σ with | .NS => 2 | .R => -1 := (rfl)

@[simp, grind =] theorem adWeight_C (σ : SmallN4Sector) : adWeight σ .C = 0 := (rfl)
@[simp, grind =] theorem adWeight_L (σ : SmallN4Sector) (n : ℤ) :
    adWeight σ (.L n) = 6 * n := (rfl)
@[simp, grind =] theorem adWeight_J0 (σ : SmallN4Sector) (n : ℤ) :
    adWeight σ (.J0 n) = 6 * n := (rfl)
@[simp, grind =] theorem adWeight_Jp (σ : SmallN4Sector) (n : ℤ) :
    adWeight σ (.Jp n) = 6 * n + 2 := (rfl)
@[simp, grind =] theorem adWeight_Jm (σ : SmallN4Sector) (n : ℤ) :
    adWeight σ (.Jm n) = 6 * n - 2 := (rfl)
@[simp, grind =] theorem adWeight_Gp_NS (k : ℤ) : adWeight .NS (.Gp k) = 6 * k + 4 := (rfl)
@[simp, grind =] theorem adWeight_Gp_R (k : ℤ) : adWeight .R (.Gp k) = 6 * k + 1 := (rfl)
@[simp, grind =] theorem adWeight_Gbp_NS (k : ℤ) : adWeight .NS (.Gbp k) = 6 * k + 4 := (rfl)
@[simp, grind =] theorem adWeight_Gbp_R (k : ℤ) : adWeight .R (.Gbp k) = 6 * k + 1 := (rfl)
@[simp, grind =] theorem adWeight_Gm_NS (k : ℤ) : adWeight .NS (.Gm k) = 6 * k + 2 := (rfl)
@[simp, grind =] theorem adWeight_Gm_R (k : ℤ) : adWeight .R (.Gm k) = 6 * k - 1 := (rfl)
@[simp, grind =] theorem adWeight_Gbm_NS (k : ℤ) : adWeight .NS (.Gbm k) = 6 * k + 2 := (rfl)
@[simp, grind =] theorem adWeight_Gbm_R (k : ℤ) : adWeight .R (.Gbm k) = 6 * k - 1 := (rfl)

/-- Rational `L₀`-eigenvalue (`[L₀, g]` factor) of a generator `g`. -/
def confDeg (σ : SmallN4Sector) (g : SmallN4Gen) : ℚ :=
  match g with
  | .C => 0
  | .L n | .J0 n | .Jp n | .Jm n => -n
  | .Gp k | .Gm k | .Gbp k | .Gbm k => -(k + halfShift σ)

theorem confDeg_def (σ : SmallN4Sector) (g : SmallN4Gen) :
    confDeg σ g = match g with
      | .C => 0
      | .L n | .J0 n | .Jp n | .Jm n => -n
      | .Gp k | .Gm k | .Gbp k | .Gbm k => -(k + halfShift σ) := by cases g <;> rfl

@[simp, grind =] theorem confDeg_C (σ : SmallN4Sector) : confDeg σ .C = 0 := (rfl)
@[simp, grind =] theorem confDeg_L (σ : SmallN4Sector) (n : ℤ) : confDeg σ (.L n) = -n := (rfl)
@[simp, grind =] theorem confDeg_J0 (σ : SmallN4Sector) (n : ℤ) : confDeg σ (.J0 n) = -n := (rfl)
@[simp, grind =] theorem confDeg_Jp (σ : SmallN4Sector) (n : ℤ) : confDeg σ (.Jp n) = -n := (rfl)
@[simp, grind =] theorem confDeg_Jm (σ : SmallN4Sector) (n : ℤ) : confDeg σ (.Jm n) = -n := (rfl)
@[simp, grind =] theorem confDeg_Gp (σ : SmallN4Sector) (k : ℤ) :
    confDeg σ (.Gp k) = -(k + halfShift σ) := (rfl)
@[simp, grind =] theorem confDeg_Gm (σ : SmallN4Sector) (k : ℤ) :
    confDeg σ (.Gm k) = -(k + halfShift σ) := (rfl)
@[simp, grind =] theorem confDeg_Gbp (σ : SmallN4Sector) (k : ℤ) :
    confDeg σ (.Gbp k) = -(k + halfShift σ) := (rfl)
@[simp, grind =] theorem confDeg_Gbm (σ : SmallN4Sector) (k : ℤ) :
    confDeg σ (.Gbm k) = -(k + halfShift σ) := (rfl)

/-- Integer `J⁰₀`-eigenvalue (`[J⁰₀, g]` factor) of a generator `g`. -/
def jChargeDeg (g : SmallN4Gen) : ℤ :=
  match g with
  | .C | .L _ | .J0 _ => 0
  | .Jp _ => 2
  | .Jm _ => -2
  | .Gp _ | .Gbp _ => 1
  | .Gm _ | .Gbm _ => -1

theorem jChargeDeg_def (g : SmallN4Gen) :
    jChargeDeg g = match g with
      | .C | .L _ | .J0 _ => 0
      | .Jp _ => 2
      | .Jm _ => -2
      | .Gp _ | .Gbp _ => 1
      | .Gm _ | .Gbm _ => -1 := by cases g <;> rfl

@[simp, grind =] theorem jChargeDeg_C : jChargeDeg .C = 0 := (rfl)
@[simp, grind =] theorem jChargeDeg_L (n : ℤ) : jChargeDeg (.L n) = 0 := (rfl)
@[simp, grind =] theorem jChargeDeg_J0 (n : ℤ) : jChargeDeg (.J0 n) = 0 := (rfl)
@[simp, grind =] theorem jChargeDeg_Jp (n : ℤ) : jChargeDeg (.Jp n) = 2 := (rfl)
@[simp, grind =] theorem jChargeDeg_Jm (n : ℤ) : jChargeDeg (.Jm n) = -2 := (rfl)
@[simp, grind =] theorem jChargeDeg_Gp (k : ℤ) : jChargeDeg (.Gp k) = 1 := (rfl)
@[simp, grind =] theorem jChargeDeg_Gbp (k : ℤ) : jChargeDeg (.Gbp k) = 1 := (rfl)
@[simp, grind =] theorem jChargeDeg_Gm (k : ℤ) : jChargeDeg (.Gm k) = -1 := (rfl)
@[simp, grind =] theorem jChargeDeg_Gbm (k : ℤ) : jChargeDeg (.Gbm k) = -1 := (rfl)

/-- Compatibility between the integer adjoint weight `adWeight σ g` and the Cartan eigenvalues
`confDeg σ g` (of `-L₀`) and `jChargeDeg g` (of `J⁰₀`). -/
theorem adWeight_eq_six_confDeg_add_jChargeDeg (σ : SmallN4Sector) (g : SmallN4Gen) :
    (adWeight σ g : ℚ) = -(6 : ℚ) * confDeg σ g + (jChargeDeg g : ℚ) := by
  cases σ <;> cases g <;> simp [adWeight, confDeg, jChargeDeg] <;> ring

/-- Carrier of the small $N=4$ superconformal Lie superalgebra in sector `σ` over `K`. -/
structure SmallN4SCA (K : Type*) (σ : SmallN4Sector) [Field K] where
  /-- Underlying finitely supported coefficient function on mode generators. -/
  toFinsupp : SmallN4Gen →₀ K

@[ext]
theorem SmallN4SCA.ext {K : Type*} {σ : SmallN4Sector} [Field K] {x y : SmallN4SCA K σ}
    (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

section SmallN4ModuleInstances

variable {K : Type*} {σ : SmallN4Sector} [Field K]

instance : Zero (SmallN4SCA K σ) := ⟨⟨0⟩⟩
noncomputable instance : Add (SmallN4SCA K σ) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : Neg (SmallN4SCA K σ) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance : Sub (SmallN4SCA K σ) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance : SMul ℕ (SmallN4SCA K σ) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℤ (SmallN4SCA K σ) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul K (SmallN4SCA K σ) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
instance : Inhabited (SmallN4SCA K σ) := ⟨0⟩

noncomputable instance : AddCommGroup (SmallN4SCA K σ) where
  add_assoc _ _ _ := SmallN4SCA.ext (add_assoc _ _ _)
  zero_add _ := SmallN4SCA.ext (zero_add _)
  add_zero _ := SmallN4SCA.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := SmallN4SCA.ext (zero_nsmul _)
  nsmul_succ _ _ := SmallN4SCA.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := SmallN4SCA.ext (zero_zsmul _)
  zsmul_succ' n x := SmallN4SCA.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := SmallN4SCA.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel _ := SmallN4SCA.ext (neg_add_cancel _)
  add_comm _ _ := SmallN4SCA.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SmallN4SCA.ext (sub_eq_add_neg _ _)

noncomputable instance : Module K (SmallN4SCA K σ) where
  one_smul _ := SmallN4SCA.ext (one_smul _ _)
  mul_smul _ _ _ := SmallN4SCA.ext (mul_smul _ _ _)
  smul_zero _ := SmallN4SCA.ext (smul_zero _)
  smul_add _ _ _ := SmallN4SCA.ext (smul_add _ _ _)
  add_smul _ _ _ := SmallN4SCA.ext (add_smul _ _ _)
  zero_smul _ := SmallN4SCA.ext (zero_smul _ _)

@[simp, grind =] theorem toFinsupp_zero : (0 : SmallN4SCA K σ).toFinsupp = 0 := (rfl)
@[simp, grind =] theorem toFinsupp_add (x y : SmallN4SCA K σ) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := (rfl)
@[simp, grind =] theorem toFinsupp_neg (x : SmallN4SCA K σ) :
    (-x).toFinsupp = -x.toFinsupp := (rfl)
@[simp, grind =] theorem toFinsupp_sub (x y : SmallN4SCA K σ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := (rfl)
@[simp, grind =] theorem toFinsupp_smul (c : K) (x : SmallN4SCA K σ) :
    (c • x).toFinsupp = c • x.toFinsupp := (rfl)

end SmallN4ModuleInstances

/-- Canonical `K`-linear equivalence `SmallN4SCA K σ ≃ₗ[K] (SmallN4Gen →₀ K)`. -/
noncomputable def SmallN4SCA.equivFinsupp (K : Type*) (σ : SmallN4Sector) [Field K] :
    SmallN4SCA K σ ≃ₗ[K] (SmallN4Gen →₀ K) where
  toFun := SmallN4SCA.toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem SmallN4SCA.equivFinsupp_apply (K : Type*) (σ : SmallN4Sector) [Field K]
    (x : SmallN4SCA K σ) : SmallN4SCA.equivFinsupp K σ x = x.toFinsupp := (rfl)

@[simp, grind =] theorem SmallN4SCA.equivFinsupp_symm_apply (K : Type*) (σ : SmallN4Sector)
    [Field K] (f : SmallN4Gen →₀ K) : (SmallN4SCA.equivFinsupp K σ).symm f = ⟨f⟩ := (rfl)

/-- Canonical generator embedding `gen g : SmallN4SCA K σ`. -/
noncomputable def gen {K : Type*} {σ : SmallN4Sector} [Field K] (g : SmallN4Gen) :
    SmallN4SCA K σ :=
  ⟨Finsupp.single g 1⟩

theorem gen_def {K : Type*} {σ : SmallN4Sector} [Field K] (g : SmallN4Gen) :
    (gen g : SmallN4SCA K σ) = ⟨Finsupp.single g 1⟩ := (rfl)

@[simp, grind =] theorem toFinsupp_gen {K : Type*} {σ : SmallN4Sector} [Field K]
    (g : SmallN4Gen) : (gen g : SmallN4SCA K σ).toFinsupp = Finsupp.single g 1 := (rfl)

/-- Every element of `SmallN4SCA K σ` expands as its finitely supported sum over generators
`gen g`. -/
theorem SmallN4SCA.eq_sum_gen {K : Type*} {σ : SmallN4Sector} [Field K] (u : SmallN4SCA K σ) :
    u = u.toFinsupp.sum fun g cg ↦ cg • gen g := by
  classical
  let toF : SmallN4SCA K σ →+ (SmallN4Gen →₀ K) :=
    { toFun := SmallN4SCA.toFinsupp, map_zero' := toFinsupp_zero, map_add' := toFinsupp_add }
  ext t
  change u.toFinsupp t = (toF (∑ x ∈ u.toFinsupp.support, u.toFinsupp x • gen x)) t
  rw [map_sum]
  simp [toF, Finsupp.single_apply]

/-- The mode generators `gen g` linearly span `SmallN4SCA K σ`. -/
theorem SmallN4SCA.mem_span_gen {K : Type*} {σ : SmallN4Sector} [Field K] (u : SmallN4SCA K σ) :
    u ∈ Submodule.span K (Set.range (gen : SmallN4Gen → SmallN4SCA K σ)) := by
  rw [u.eq_sum_gen, Finsupp.sum]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- Two `K`-linear maps out of `SmallN4SCA K σ` agree if they agree on all generators `gen g`. -/
theorem SmallN4SCA.hom_ext {K : Type*} {σ : SmallN4Sector} [Field K]
    {M : Type*} [AddCommMonoid M] [Module K M] {f g : SmallN4SCA K σ →ₗ[K] M}
    (h : ∀ x : SmallN4Gen, f (gen x) = g (gen x)) : f = g := by
  ext u
  rw [u.eq_sum_gen, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, h x]

/-- The canonical `ZMod 2`-grading on `SmallN4SCA K σ`. -/
def smallN4Grading (K : Type*) (σ : SmallN4Sector) [Field K] (i : ZMod 2) :
    Submodule K (SmallN4SCA K σ) where
  carrier := {x | ∀ g : SmallN4Gen, g.parity ≠ i → x.toFinsupp g = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy g hg := by simp [hx g hg, hy g hg]
  smul_mem' _ _ hx g hg := by simp [hx g hg]

theorem smallN4Grading_def (K : Type*) (σ : SmallN4Sector) [Field K] (i : ZMod 2) :
    smallN4Grading K σ i =
      { toAddSubmonoid :=
          { carrier := {x | ∀ g : SmallN4Gen, g.parity ≠ i → x.toFinsupp g = 0}
            zero_mem' := fun _ _ ↦ rfl
            add_mem' := fun hx hy g hg ↦ by simp [hx g hg, hy g hg] }
        smul_mem' := fun _ _ hx g hg ↦ by simp [hx g hg] } := (rfl)

theorem mem_smallN4Grading_iff {K : Type*} {σ : SmallN4Sector} [Field K]
    {i : ZMod 2} {x : SmallN4SCA K σ} :
    x ∈ smallN4Grading K σ i ↔ ∀ g : SmallN4Gen, g.parity ≠ i → x.toFinsupp g = 0 := (Iff.rfl)

theorem gen_mem_smallN4Grading {K : Type*} {σ : SmallN4Sector} [Field K] (g : SmallN4Gen) :
    (gen g : SmallN4SCA K σ) ∈ smallN4Grading K σ g.parity := fun h hh ↦ by
  classical
  rw [toFinsupp_gen, Finsupp.single_apply]
  split_ifs with hEq
  · exact False.elim (hh (hEq ▸ rfl))
  · rfl

private noncomputable def filterParity (K : Type*) (σ : SmallN4Sector) [Field K] (i : ZMod 2) :
    SmallN4SCA K σ →ₗ[K] SmallN4SCA K σ where
  toFun x := ⟨x.toFinsupp.filter fun g ↦ g.parity = i⟩
  map_add' x y := SmallN4SCA.ext <| by classical simp [Finsupp.filter_add]
  map_smul' c x := SmallN4SCA.ext <| by classical simp [Finsupp.filter_smul]

private lemma filterParity_mem (K : Type*) (σ : SmallN4Sector) [Field K] (i : ZMod 2)
    (x : SmallN4SCA K σ) : filterParity K σ i x ∈ smallN4Grading K σ i := fun g hg ↦ by
  classical simp [filterParity, hg]

private lemma filterParity_zero_add_one (K : Type*) (σ : SmallN4Sector) [Field K]
    (x : SmallN4SCA K σ) : filterParity K σ 0 x + filterParity K σ 1 x = x := by
  ext g
  rcases eq_zero_or_eq_one g.parity with hg | hg <;>
    classical simp [filterParity, hg]

/-- Non-exposed builder for `DirectSum.Decomposition (smallN4Grading K σ)`. -/
@[instance_reducible]
noncomputable def mkDecompositionSmallN4 (K : Type*) (σ : SmallN4Sector) [Field K] :
    DirectSum.Decomposition (smallN4Grading K σ) :=
  let mkP (i : ZMod 2) : SmallN4SCA K σ →ₗ[K] ↥(smallN4Grading K σ i) :=
    (filterParity K σ i).codRestrict (smallN4Grading K σ i) (filterParity_mem K σ i)
  DirectSum.Decomposition.ofLinearMap (smallN4Grading K σ)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(smallN4Grading K σ i)) 0).comp (mkP 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(smallN4Grading K σ i)) 1).comp (mkP 1))
    (LinearMap.ext fun x ↦ by
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      exact filterParity_zero_add_one K σ x)
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hsame : filterParity K σ i (y : SmallN4SCA K σ) = (y : SmallN4SCA K σ) := by
        ext g
        by_cases hg : g.parity = i
        · classical simp [filterParity, hg]
        · classical simp [filterParity, hg, y.property g hg]
      have hne : ∀ {q : ZMod 2}, q ≠ i →
          filterParity K σ q (y : SmallN4SCA K σ) = 0 := fun {q} hqi ↦ by
        ext g
        by_cases hg : g.parity = q
        · classical simp [filterParity, hg, y.property g (hg ▸ hqi)]
        · classical simp [filterParity, hg]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show mkP 0 (y : SmallN4SCA K σ) = y from Subtype.ext hsame,
          show mkP 1 (y : SmallN4SCA K σ) = 0 from Subtype.ext (hne (by decide)),
          map_zero, add_zero]
      · rw [show mkP 0 (y : SmallN4SCA K σ) = 0 from Subtype.ext (hne (by decide)),
          show mkP 1 (y : SmallN4SCA K σ) = y from Subtype.ext hsame,
          map_zero, zero_add])

noncomputable instance instDecompositionSmallN4Grading (K : Type*) (σ : SmallN4Sector) [Field K] :
    DirectSum.Decomposition (smallN4Grading K σ) :=
  mkDecompositionSmallN4 K σ

/-! ### 2. Structure Constants and Verification of Graded Skew and Jacobi -/

private noncomputable def centralTerm (k : ℤ) (c : ℚ) : SmallN4Gen →₀ ℚ :=
  if k = 0 then Finsupp.single SmallN4Gen.C c else 0

private noncomputable def genBracketRat (σ : SmallN4Sector) (x y : SmallN4Gen) :
    SmallN4Gen →₀ ℚ :=
  match x, y with
  | .L m, .L n =>
      Finsupp.single (SmallN4Gen.L (m + n)) ((m : ℚ) - n) +
        centralTerm (m + n) (((m : ℚ) ^ 3 - m) / 12)
  | .L m, .J0 n => Finsupp.single (SmallN4Gen.J0 (m + n)) (-n : ℚ)
  | .L m, .Jp n => Finsupp.single (SmallN4Gen.Jp (m + n)) (-n : ℚ)
  | .L m, .Jm n => Finsupp.single (SmallN4Gen.Jm (m + n)) (-n : ℚ)
  | .J0 m, .L n => Finsupp.single (SmallN4Gen.J0 (m + n)) (m : ℚ)
  | .Jp m, .L n => Finsupp.single (SmallN4Gen.Jp (m + n)) (m : ℚ)
  | .Jm m, .L n => Finsupp.single (SmallN4Gen.Jm (m + n)) (m : ℚ)
  | .L m, .Gp k => Finsupp.single (SmallN4Gen.Gp (m + k)) ((m : ℚ) / 2 - (k + halfShift σ))
  | .L m, .Gm k => Finsupp.single (SmallN4Gen.Gm (m + k)) ((m : ℚ) / 2 - (k + halfShift σ))
  | .L m, .Gbp k => Finsupp.single (SmallN4Gen.Gbp (m + k)) ((m : ℚ) / 2 - (k + halfShift σ))
  | .L m, .Gbm k => Finsupp.single (SmallN4Gen.Gbm (m + k)) ((m : ℚ) / 2 - (k + halfShift σ))
  | .Gp k, .L m => Finsupp.single (SmallN4Gen.Gp (k + m)) (-((m : ℚ) / 2 - (k + halfShift σ)))
  | .Gm k, .L m => Finsupp.single (SmallN4Gen.Gm (k + m)) (-((m : ℚ) / 2 - (k + halfShift σ)))
  | .Gbp k, .L m => Finsupp.single (SmallN4Gen.Gbp (k + m)) (-((m : ℚ) / 2 - (k + halfShift σ)))
  | .Gbm k, .L m => Finsupp.single (SmallN4Gen.Gbm (k + m)) (-((m : ℚ) / 2 - (k + halfShift σ)))
  | .J0 m, .J0 n => centralTerm (m + n) ((m : ℚ) / 3)
  | .J0 m, .Jp n => Finsupp.single (SmallN4Gen.Jp (m + n)) 2
  | .Jp m, .J0 n => Finsupp.single (SmallN4Gen.Jp (m + n)) (-2)
  | .J0 m, .Jm n => Finsupp.single (SmallN4Gen.Jm (m + n)) (-2)
  | .Jm m, .J0 n => Finsupp.single (SmallN4Gen.Jm (m + n)) 2
  | .Jp m, .Jm n => Finsupp.single (SmallN4Gen.J0 (m + n)) 1 + centralTerm (m + n) ((m : ℚ) / 6)
  | .Jm m, .Jp n => Finsupp.single (SmallN4Gen.J0 (m + n)) (-1) + centralTerm (m + n) ((m : ℚ) / 6)
  | .J0 m, .Gp k => Finsupp.single (SmallN4Gen.Gp (m + k)) 1
  | .Gp k, .J0 m => Finsupp.single (SmallN4Gen.Gp (k + m)) (-1)
  | .J0 m, .Gbp k => Finsupp.single (SmallN4Gen.Gbp (m + k)) 1
  | .Gbp k, .J0 m => Finsupp.single (SmallN4Gen.Gbp (k + m)) (-1)
  | .J0 m, .Gm k => Finsupp.single (SmallN4Gen.Gm (m + k)) (-1)
  | .Gm k, .J0 m => Finsupp.single (SmallN4Gen.Gm (k + m)) 1
  | .J0 m, .Gbm k => Finsupp.single (SmallN4Gen.Gbm (m + k)) (-1)
  | .Gbm k, .J0 m => Finsupp.single (SmallN4Gen.Gbm (k + m)) 1
  | .Jp m, .Gm k => Finsupp.single (SmallN4Gen.Gp (m + k)) 1
  | .Gm k, .Jp m => Finsupp.single (SmallN4Gen.Gp (k + m)) (-1)
  | .Jp m, .Gbm k => Finsupp.single (SmallN4Gen.Gbp (m + k)) (-1)
  | .Gbm k, .Jp m => Finsupp.single (SmallN4Gen.Gbp (k + m)) 1
  | .Jm m, .Gp k => Finsupp.single (SmallN4Gen.Gm (m + k)) 1
  | .Gp k, .Jm m => Finsupp.single (SmallN4Gen.Gm (k + m)) (-1)
  | .Jm m, .Gbp k => Finsupp.single (SmallN4Gen.Gbm (m + k)) (-1)
  | .Gbp k, .Jm m => Finsupp.single (SmallN4Gen.Gbm (k + m)) 1
  | .Gp k, .Gbm l =>
      let idx := k + l + fermShift σ
      Finsupp.single (SmallN4Gen.L idx) 1 +
        Finsupp.single (SmallN4Gen.J0 idx) (((k : ℚ) - l) / 2) +
        centralTerm idx ((((k : ℚ) + halfShift σ) ^ 2 - 1 / 4) / 6)
  | .Gbm l, .Gp k =>
      let idx := k + l + fermShift σ
      Finsupp.single (SmallN4Gen.L idx) 1 +
        Finsupp.single (SmallN4Gen.J0 idx) (((k : ℚ) - l) / 2) +
        centralTerm idx ((((k : ℚ) + halfShift σ) ^ 2 - 1 / 4) / 6)
  | .Gm k, .Gbp l =>
      let idx := k + l + fermShift σ
      Finsupp.single (SmallN4Gen.L idx) 1 +
        Finsupp.single (SmallN4Gen.J0 idx) (-(((k : ℚ) - l) / 2)) +
        centralTerm idx ((((k : ℚ) + halfShift σ) ^ 2 - 1 / 4) / 6)
  | .Gbp l, .Gm k =>
      let idx := k + l + fermShift σ
      Finsupp.single (SmallN4Gen.L idx) 1 +
        Finsupp.single (SmallN4Gen.J0 idx) (-(((k : ℚ) - l) / 2)) +
        centralTerm idx ((((k : ℚ) + halfShift σ) ^ 2 - 1 / 4) / 6)
  | .Gp k, .Gbp l => Finsupp.single (SmallN4Gen.Jp (k + l + fermShift σ)) ((k : ℚ) - l)
  | .Gbp l, .Gp k => Finsupp.single (SmallN4Gen.Jp (k + l + fermShift σ)) ((k : ℚ) - l)
  | .Gm k, .Gbm l => Finsupp.single (SmallN4Gen.Jm (k + l + fermShift σ)) ((k : ℚ) - l)
  | .Gbm l, .Gm k => Finsupp.single (SmallN4Gen.Jm (k + l + fermShift σ)) ((k : ℚ) - l)
  | _, _ => 0

private noncomputable def linBracketRat (σ : SmallN4Sector) :
    (SmallN4Gen →₀ ℚ) →ₗ[ℚ] (SmallN4Gen →₀ ℚ) →ₗ[ℚ] (SmallN4Gen →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun x ↦ Finsupp.linearCombination ℚ (genBracketRat σ x)

private lemma linBracketRat_single_single (σ : SmallN4Sector) (x y : SmallN4Gen) (c : ℚ) :
    linBracketRat σ (Finsupp.single x 1) (Finsupp.single y c) = c • genBracketRat σ x y := by
  simp [linBracketRat]

private lemma linBracketRat_single_centralTerm (σ : SmallN4Sector) (x : SmallN4Gen) (k : ℤ)
    (c : ℚ) :
    linBracketRat σ (Finsupp.single x 1) (centralTerm k c) = 0 := by
  dsimp [centralTerm]
  split_ifs
  · rw [linBracketRat_single_single]
    have hC : genBracketRat σ x SmallN4Gen.C = 0 := by cases x <;> rfl
    rw [hC, smul_zero]
  · simp

private lemma single_parity_eq {g z : SmallN4Gen} {c : ℚ} {p : ZMod 2}
    (hz : Finsupp.single g c z ≠ 0) (hp : g.parity = p) : z.parity = p := by
  classical
  by_contra hne
  exact hz (Finsupp.single_eq_of_ne fun heq ↦ hne (heq ▸ hp))

private lemma centralTerm_parity_eq {k : ℤ} {c : ℚ} {z : SmallN4Gen} {p : ZMod 2}
    (hz : centralTerm k c z ≠ 0) (hp : (0 : ZMod 2) = p) : z.parity = p := by
  dsimp [centralTerm] at hz
  split_ifs at hz with h0
  · exact single_parity_eq hz (SmallN4Gen.parity_C.trans hp)
  · exact absurd rfl hz

private lemma genBracketRat_parity (σ : SmallN4Sector) (x y z : SmallN4Gen)
    (hz : genBracketRat σ x y z ≠ 0) : z.parity = x.parity + y.parity := by
  have hstep : ∀ {a b : SmallN4Gen →₀ ℚ}, (a + b) z ≠ 0 → a z ≠ 0 ∨ b z ≠ 0 := by
    intro a b h; rw [FunLike.coe_add, Pi.add_apply] at h; by_cases ha : a z = 0
    · right; simpa [ha] using h
    · exact Or.inl ha
  cases x <;> cases y <;> simp only [genBracketRat, SmallN4Gen.parity] at hz ⊢
  all_goals repeat (first | exact absurd rfl hz | rcases hstep hz with hz | hz)
  all_goals
    first
    | exact single_parity_eq hz (by
        simp only [SmallN4Gen.parity_L, SmallN4Gen.parity_J0, SmallN4Gen.parity_Jp,
          SmallN4Gen.parity_Jm, SmallN4Gen.parity_Gp, SmallN4Gen.parity_Gm, SmallN4Gen.parity_Gbp,
          SmallN4Gen.parity_Gbm]; decide)
    | exact centralTerm_parity_eq hz (by decide)

private lemma single_neg_comm {f g : SmallN4Gen} (hfg : f = g) {a b : ℚ} (hab : a = -b) :
    Finsupp.single f a = -(Finsupp.single g b) := by
  subst hfg; subst hab; simp

private lemma centralTerm_neg_comm {k l : ℤ} (hkl : k = l) {a b : ℚ} (hab : k = 0 → a = -b) :
    centralTerm k a = -(centralTerm l b) := by
  subst hkl; dsimp [centralTerm]; split_ifs with h0
  · rw [hab h0, Finsupp.single_neg]
  · simp

private lemma genBracketRat_skew (σ : SmallN4Sector) (x y : SmallN4Gen) :
    genBracketRat σ x y = -(koszulSign x.parity y.parity • genBracketRat σ y x) := by
  cases x <;> cases y <;>
    simp only [genBracketRat, SmallN4Gen.parity, koszulSign_zero_left, koszulSign_zero_right,
      koszulSign_one_one, one_smul, Units.neg_smul, neg_neg, neg_zero]
  all_goals try exact single_neg_comm (congrArg _ (add_comm _ _)) (by ring)
  all_goals
    try exact centralTerm_neg_comm (add_comm _ _) (fun h ↦ by
      have : _ = -_ := eq_neg_of_add_eq_zero_left h; simp [this]; ring)
  all_goals
    rw [neg_add]
    refine congrArg₂ (· + ·) (single_neg_comm (congrArg _ (add_comm _ _)) (by ring))
      (centralTerm_neg_comm (add_comm _ _) fun h ↦ by
        have hm : _ = -_ := eq_neg_of_add_eq_zero_left h
        simp only [hm, Int.cast_neg]; ring)

private noncomputable def jacobiCyclicRat (σ : SmallN4Sector) (x y z : SmallN4Gen) :
    SmallN4Gen →₀ ℚ :=
  koszulSign x.parity z.parity •
      linBracketRat σ (Finsupp.single x 1) (genBracketRat σ y z) +
    koszulSign y.parity x.parity •
      linBracketRat σ (Finsupp.single y 1) (genBracketRat σ z x) +
    koszulSign z.parity y.parity •
      linBracketRat σ (Finsupp.single z 1) (genBracketRat σ x y)

private lemma jacobiCyclicRat_rotate (σ : SmallN4Sector) (x y z : SmallN4Gen)
    (h : jacobiCyclicRat σ x y z = 0) : jacobiCyclicRat σ y z x = 0 := by
  dsimp [jacobiCyclicRat] at h ⊢; rw [← h]; abel

private lemma units_smul_finsupp (u : ℤˣ) (f : SmallN4Gen →₀ ℚ) :
    u • f = (u : ℚ) • f := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma jacobiCyclicRat_swap23 (σ : SmallN4Sector) (x y z : SmallN4Gen)
    (h : jacobiCyclicRat σ x y z = 0) : jacobiCyclicRat σ x z y = 0 := by
  dsimp [jacobiCyclicRat] at h ⊢
  have hskew (a b c : SmallN4Gen) :
      linBracketRat σ (Finsupp.single a 1) (genBracketRat σ b c) =
        -(koszulSign b.parity c.parity •
          linBracketRat σ (Finsupp.single a 1) (genBracketRat σ c b)) := by
    rw [genBracketRat_skew σ b c, map_neg, units_smul_finsupp, map_smul, ← units_smul_finsupp]
  rw [hskew x z y, hskew z y x, hskew y x z]
  simp only [smul_neg, smul_smul]
  have hs : ∀ (a b c : ZMod 2),
      ∃ u : ℤˣ,
        (koszulSign a b * koszulSign c b = u * koszulSign a c) ∧
        (koszulSign c a * koszulSign b a = u * koszulSign c b) ∧
        (koszulSign b c * koszulSign a c = u * koszulSign b a) := fun a b c ↦ by
    refine ⟨koszulSign a b * koszulSign b c * koszulSign a c, ?_⟩
    rcases eq_zero_or_eq_one a with ha | ha <;> rcases eq_zero_or_eq_one b with hb | hb <;>
      rcases eq_zero_or_eq_one c with hc | hc <;>
      simp [ha, hb, hc, koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one]
  obtain ⟨u, s1, s2, s3⟩ := hs x.parity y.parity z.parity
  rw [s1, s2, s3]
  have hS := congrArg (fun f : SmallN4Gen →₀ ℚ ↦ -(u • f)) h
  simp only [smul_zero, neg_zero, smul_add, smul_smul, neg_add] at hS
  rw [← hS]; abel

private def genTag : SmallN4Gen → Fin 9
  | .C => 0 | .L _ => 1 | .J0 _ => 2 | .Jp _ => 3 | .Jm _ => 4
  | .Gp _ => 5 | .Gm _ => 6 | .Gbp _ => 7 | .Gbm _ => 8

private lemma jacobiCyclicRat_C (σ : SmallN4Sector) (y z : SmallN4Gen) :
    jacobiCyclicRat σ SmallN4Gen.C y z = 0 := by
  dsimp [jacobiCyclicRat]
  have hC1 : ∀ a : SmallN4Gen, genBracketRat σ SmallN4Gen.C a = 0 := fun a ↦ by cases a <;> rfl
  have hC2 : ∀ a : SmallN4Gen, genBracketRat σ a SmallN4Gen.C = 0 := fun a ↦ by cases a <;> rfl
  have hLC : ∀ f : SmallN4Gen →₀ ℚ,
      linBracketRat σ (Finsupp.single SmallN4Gen.C 1) f = 0 := fun f ↦ by
    simp [linBracketRat, Finsupp.linearCombination_apply, hC1]
  rw [hLC, hC2 z, hC1 y, map_zero, map_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

private lemma fermShift_cast_eq (σ : SmallN4Sector) : (fermShift σ : ℚ) = 2 * halfShift σ := by
  cases σ <;> simp
private lemma smul_single_rat (c : ℚ) (g : SmallN4Gen) (a : ℚ) :
    c • Finsupp.single g a = Finsupp.single g (c * a) := by simp
private lemma smul_centralTerm (a : ℚ) (k : ℤ) (c : ℚ) :
    a • centralTerm k c = centralTerm k (a * c) := by
  dsimp [centralTerm]; split_ifs <;> simp [Finsupp.smul_single]
private lemma neg_single (g : SmallN4Gen) (c : ℚ) :
    -(Finsupp.single g c) = Finsupp.single g (-c) := (Finsupp.single_neg g c).symm
private lemma neg_centralTerm (k : ℤ) (c : ℚ) :
    -(centralTerm k c) = centralTerm k (-c) := by
  dsimp [centralTerm]; split_ifs <;> simp [Finsupp.single_neg]

private lemma single_sum2_eq_zero {g₁ g₂ : SmallN4Gen} (h12 : g₁ = g₂) {a b : ℚ}
    (hs : a + b = 0) : Finsupp.single g₁ a + Finsupp.single g₂ b = 0 := by
  subst h12; rw [← Finsupp.single_add, hs, Finsupp.single_zero]

private lemma single_sum3_eq_zero {g₁ g₂ g₃ : SmallN4Gen} (h13 : g₁ = g₃) (h23 : g₂ = g₃)
    {a b c : ℚ} (hs : a + b + c = 0) :
    Finsupp.single g₁ a + Finsupp.single g₂ b + Finsupp.single g₃ c = 0 := by
  subst h13; subst h23; rw [← Finsupp.single_add, ← Finsupp.single_add, hs, Finsupp.single_zero]

private lemma single_sum3_right_eq_zero {g₁ g₂ g₃ : SmallN4Gen} (h13 : g₁ = g₃) (h23 : g₂ = g₃)
    {a b c : ℚ} (hs : a + b + c = 0) :
    Finsupp.single g₁ a + (Finsupp.single g₂ b + Finsupp.single g₃ c) = 0 := by
  rw [← add_assoc]; exact single_sum3_eq_zero h13 h23 hs

private lemma single_sum4_22_eq_zero {g₁ g₂ g₃ g₄ : SmallN4Gen}
    (h14 : g₁ = g₄) (h24 : g₂ = g₄) (h34 : g₃ = g₄) {a b c d : ℚ}
    (hs : a + b + c + d = 0) :
    (Finsupp.single g₁ a + Finsupp.single g₂ b) +
      (Finsupp.single g₃ c + Finsupp.single g₄ d) = 0 := by
  subst h14; subst h24; subst h34
  rw [← Finsupp.single_add, ← Finsupp.single_add, ← Finsupp.single_add, ← add_assoc, hs,
    Finsupp.single_zero]

private lemma centralTerm_sum2_eq_zero {k₁ k₂ : ℤ} (h12 : k₁ = k₂) {a b : ℚ}
    (hs : k₂ = 0 → a + b = 0) : centralTerm k₁ a + centralTerm k₂ b = 0 := by
  subst h12; dsimp [centralTerm]; split_ifs with h0
  · rw [← Finsupp.single_add, hs h0, Finsupp.single_zero]
  · simp

private lemma centralTerm_sum3_eq_zero {k₁ k₂ k₃ : ℤ} (h13 : k₁ = k₃) (h23 : k₂ = k₃)
    {a b c : ℚ} (hs : k₃ = 0 → a + b + c = 0) :
    centralTerm k₁ a + centralTerm k₂ b + centralTerm k₃ c = 0 := by
  subst h13; subst h23; dsimp [centralTerm]; split_ifs with h0
  · rw [← Finsupp.single_add, ← Finsupp.single_add, hs h0, Finsupp.single_zero]
  · simp

private lemma add2_eq_zero {a b : SmallN4Gen →₀ ℚ} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha, hb, add_zero]
private lemma add3_eq_zero {a b c : SmallN4Gen →₀ ℚ} (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    a + b + c = 0 := by rw [ha, hb, hc, add_zero, add_zero]

private lemma jacobi_322_reassoc (a1 b1 a2 b2 a3 b3 : SmallN4Gen →₀ ℚ) :
    (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) := by abel
private lemma jacobi_122_reassoc_l (a1 a2 b2 a3 b3 : SmallN4Gen →₀ ℚ) :
    a1 + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b2 + b3) := by abel
private lemma jacobi_122_reassoc_r (b1 a2 b2 a3 b3 : SmallN4Gen →₀ ℚ) :
    b1 + (a2 + b2) + (a3 + b3) = (a2 + a3) + (b1 + b2 + b3) := by abel
private lemma jacobi_333_reassoc_m (a1 b1 c1 a2 c2 b2 a3 c3 b3 : SmallN4Gen →₀ ℚ) :
    (a1 + b1 + c1) + (a2 + c2 + b2) + (a3 + c3 + b3) =
      (a1 + a2 + a3) + (c1 + c2 + c3) + (b1 + b2 + b3) := by abel
private lemma jacobi_233_reassoc_m (c1 b1 a2 c2 b2 a3 c3 b3 : SmallN4Gen →₀ ℚ) :
    (c1 + b1) + (a2 + c2 + b2) + (a3 + c3 + b3) =
      (a2 + a3) + (c1 + c2 + c3) + (b1 + b2 + b3) := by abel

private lemma centralTerm_ferm_cancel (σ : SmallN4Sector) (m k l : ℤ)
    (h : m + k + l + fermShift σ = 0) :
    (m : ℚ) = -((k : ℚ) + l + 2 * halfShift σ) := by
  have hm : (m : ℚ) = -((k : ℚ) + l + fermShift σ) := by
    exact_mod_cast (by omega : m = -(k + l + fermShift σ))
  rw [hm, fermShift_cast_eq]

private lemma jacobiCyclicRat_L_L_L (σ : SmallN4Sector) (m n p : ℤ) :
    jacobiCyclicRat σ (.L m) (.L n) (.L p) = 0 := by
  simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left, one_smul,
    map_add, linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add,
    smul_single_rat, smul_centralTerm, add_zero]
  rw [jacobi_322_reassoc]
  apply add2_eq_zero
  · apply single_sum3_eq_zero <;>
      first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring)
  · refine centralTerm_sum3_eq_zero (by omega) (by omega) fun h ↦ ?_
    have hp : (p : ℚ) = -((m : ℚ) + n) := by exact_mod_cast (by omega : p = -(m + n))
    rw [hp]; ring

private lemma jacobiCyclicRat_L_J0_J0 (σ : SmallN4Sector) (m n p : ℤ) :
    jacobiCyclicRat σ (.L m) (.J0 n) (.J0 p) = 0 := by
  simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left, one_smul,
    linBracketRat_single_single, linBracketRat_single_centralTerm, smul_centralTerm, zero_add]
  refine centralTerm_sum2_eq_zero (by omega) fun h ↦ ?_
  have hp : (p : ℚ) = -((m : ℚ) + n) := by exact_mod_cast (by omega : p = -(m + n))
  rw [hp]; ring

private lemma jacobiCyclicRat_L_Jp_Jm (σ : SmallN4Sector) (m n p : ℤ) :
    jacobiCyclicRat σ (.L m) (.Jp n) (.Jm p) = 0 := by
  simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left, one_smul,
    map_add, linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add,
    smul_single_rat, smul_centralTerm, add_zero]
  rw [jacobi_122_reassoc_l]
  apply add2_eq_zero
  · apply single_sum3_eq_zero <;>
      first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring)
  · exact centralTerm_sum2_eq_zero (by omega) fun _ ↦ by ring

private lemma jacobiCyclicRat_L_ferm_pair (σ : SmallN4Sector) (isPlus : Bool) (m k l : ℤ) :
    jacobiCyclicRat σ (.L m) (match isPlus with | true => .Gp k | false => .Gm k)
      (match isPlus with | true => .Gbm l | false => .Gbp l) = 0 := by
  cases isPlus <;>
    (simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
       koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, map_add,
       linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add,
       smul_single_rat, smul_centralTerm, neg_single, neg_centralTerm, add_zero]
     rw [jacobi_333_reassoc_m]
     apply add3_eq_zero
     · apply single_sum3_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) |
           (push_cast; rw [fermShift_cast_eq]; ring)
     · apply single_sum3_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) |
           (push_cast; rw [fermShift_cast_eq]; ring)
     · refine centralTerm_sum3_eq_zero (by omega) (by omega) fun h ↦ ?_
       have hm := centralTerm_ferm_cancel σ m k l (by omega)
       push_cast; rw [hm]; ring)

private lemma jacobiCyclicRat_J0_Jp_Jm (σ : SmallN4Sector) (m n p : ℤ) :
    jacobiCyclicRat σ (.J0 m) (.Jp n) (.Jm p) = 0 := by
  simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left, one_smul,
    map_add, linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add,
    smul_single_rat, smul_centralTerm, add_zero]
  rw [jacobi_122_reassoc_r]
  apply add2_eq_zero
  · apply single_sum2_eq_zero <;>
      first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | ring
  · refine centralTerm_sum3_eq_zero (by omega) (by omega) fun h ↦ ?_
    have hp : (p : ℚ) = -((m : ℚ) + n) := by exact_mod_cast (by omega : p = -(m + n))
    rw [hp]; ring

private lemma jacobiCyclicRat_J0_ferm_pair (σ : SmallN4Sector) (isPlus : Bool) (m k l : ℤ) :
    jacobiCyclicRat σ (.J0 m) (match isPlus with | true => .Gp k | false => .Gm k)
      (match isPlus with | true => .Gbm l | false => .Gbp l) = 0 := by
  cases isPlus <;>
    (simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
       koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, map_add,
       linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add,
       smul_single_rat, smul_centralTerm, neg_single, neg_centralTerm, add_zero]
     rw [jacobi_233_reassoc_m]
     apply add3_eq_zero
     · apply single_sum2_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | ring
     · apply single_sum3_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring)
     · refine centralTerm_sum3_eq_zero (by omega) (by omega) fun h ↦ ?_
       have hm := centralTerm_ferm_cancel σ m k l (by omega)
       push_cast; rw [hm]; ring)

private lemma jacobiCyclicRat_Jpm_ferm_pair (σ : SmallN4Sector) (isPlus : Bool) (m k l : ℤ) :
    jacobiCyclicRat σ (match isPlus with | true => .Jp m | false => .Jm m)
      (match isPlus with | true => .Gm k | false => .Gp k)
      (match isPlus with | true => .Gbm l | false => .Gbp l) = 0 := by
  cases isPlus <;>
    (simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
       koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul,
       linBracketRat_single_single, smul_add, smul_single_rat, smul_centralTerm,
       neg_single, neg_centralTerm]
     rw [jacobi_233_reassoc_m]
     apply add3_eq_zero
     · apply single_sum2_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | ring
     · apply single_sum3_eq_zero <;>
         first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring)
     · refine centralTerm_sum3_eq_zero (by omega) (by omega) fun h ↦ ?_
       have hm := centralTerm_ferm_cancel σ m k l (by omega)
       push_cast; rw [hm]; ring)

private lemma jacobiCyclicRat_L (σ : SmallN4Sector) (n : ℤ) (y z : SmallN4Gen)
    (hy : 1 ≤ genTag y) (hyz : genTag y ≤ genTag z) :
    jacobiCyclicRat σ (.L n) y z = 0 := by
  cases y <;> cases z <;> simp only [genTag] at hy hyz
  all_goals try omega
  case L.L => exact jacobiCyclicRat_L_L_L σ n _ _
  case J0.J0 => exact jacobiCyclicRat_L_J0_J0 σ n _ _
  case Jp.Jm => exact jacobiCyclicRat_L_Jp_Jm σ n _ _
  case Gp.Gbm => exact jacobiCyclicRat_L_ferm_pair σ true n _ _
  case Gm.Gbp => exact jacobiCyclicRat_L_ferm_pair σ false n _ _
  all_goals
    simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
      koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, map_zero, map_add,
      linBracketRat_single_single, linBracketRat_single_centralTerm, smul_zero,
      smul_single_rat, neg_single, add_zero]
  all_goals
    apply single_sum3_eq_zero <;>
      first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) |
        (push_cast; (try rw [fermShift_cast_eq]); ring)

private lemma jacobiCyclicRat_J0 (σ : SmallN4Sector) (n : ℤ) (y z : SmallN4Gen)
    (hy : 2 ≤ genTag y) (hyz : genTag y ≤ genTag z) :
    jacobiCyclicRat σ (.J0 n) y z = 0 := by
  cases y <;> cases z <;> simp only [genTag] at hy hyz
  all_goals try omega
  case Jp.Jm => exact jacobiCyclicRat_J0_Jp_Jm σ n _ _
  case Gp.Gbm => exact jacobiCyclicRat_J0_ferm_pair σ true n _ _
  case Gm.Gbp => exact jacobiCyclicRat_J0_ferm_pair σ false n _ _
  all_goals
    simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
      koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, map_zero,
      linBracketRat_single_single, linBracketRat_single_centralTerm, smul_zero,
      smul_single_rat, neg_single, add_zero]
  all_goals
    first
    | (apply single_sum2_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | ring)
    | (apply single_sum3_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring))

private lemma jacobiCyclicRat_Jpm (σ : SmallN4Sector) (isPlus : Bool) (n : ℤ) (y z : SmallN4Gen)
    (hx : genTag (match isPlus with | true => .Jp n | false => .Jm n) ≤ genTag y)
    (hyz : genTag y ≤ genTag z) :
    jacobiCyclicRat σ (match isPlus with | true => .Jp n | false => .Jm n) y z = 0 := by
  cases isPlus <;> cases y <;> cases z <;> simp only [genTag] at hx hyz
  all_goals try omega
  case false.Gp.Gbp => exact jacobiCyclicRat_Jpm_ferm_pair σ false n _ _
  case true.Gm.Gbm => exact jacobiCyclicRat_Jpm_ferm_pair σ true n _ _
  all_goals
    simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_zero_left,
      koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul, map_zero, map_add,
      linBracketRat_single_single, linBracketRat_single_centralTerm, smul_add, smul_zero,
      smul_single_rat, neg_single, add_zero, zero_add]
  all_goals
    first
    | (apply single_sum3_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | (push_cast; ring))
    | (apply single_sum2_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; omega) | ring)

private lemma jacobiCyclicRat_fff (σ : SmallN4Sector) (x y z : SmallN4Gen)
    (hx : 5 ≤ genTag x) (hxy : genTag x ≤ genTag y) (hyz : genTag y ≤ genTag z) :
    jacobiCyclicRat σ x y z = 0 := by
  cases x <;> cases y <;> cases z <;> simp only [genTag] at hx hxy hyz
  all_goals try omega
  all_goals
    simp only [jacobiCyclicRat, genBracketRat, SmallN4Gen.parity, koszulSign_one_one,
      Units.neg_smul, one_smul, map_zero, map_add, linBracketRat_single_single,
      linBracketRat_single_centralTerm, smul_add, smul_zero, smul_single_rat, neg_single,
      add_zero, zero_add]
  all_goals
    first
    | (apply single_sum3_right_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; first | done | omega) |
          (push_cast; rw [fermShift_cast_eq]; ring))
    | (apply single_sum3_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; first | done | omega) |
          (push_cast; rw [fermShift_cast_eq]; ring))
    | (apply single_sum4_22_eq_zero <;>
        first | (guard_target = (_ : SmallN4Gen) = _; congr 1; first | done | omega) |
          (push_cast; rw [fermShift_cast_eq]; ring))

private lemma jacobiCyclicRat_of_tag_le (σ : SmallN4Sector) (x y z : SmallN4Gen)
    (hxy : genTag x ≤ genTag y) (hyz : genTag y ≤ genTag z) :
    jacobiCyclicRat σ x y z = 0 := by
  cases x with
  | C => exact jacobiCyclicRat_C σ y z
  | L n => exact jacobiCyclicRat_L σ n y z hxy hyz
  | J0 n => exact jacobiCyclicRat_J0 σ n y z hxy hyz
  | Jp n => exact jacobiCyclicRat_Jpm σ true n y z hxy hyz
  | Jm n => exact jacobiCyclicRat_Jpm σ false n y z hxy hyz
  | Gp _ | Gm _ | Gbp _ | Gbm _ =>
    exact jacobiCyclicRat_fff σ _ y z (by simp [genTag]) hxy hyz

private lemma jacobiCyclicRat_eq_zero (σ : SmallN4Sector) (x y z : SmallN4Gen) :
    jacobiCyclicRat σ x y z = 0 := by
  rcases le_total (genTag x) (genTag y) with hxy | hyx <;>
    rcases le_total (genTag y) (genTag z) with hyz | hzy
  · exact jacobiCyclicRat_of_tag_le σ x y z hxy hyz
  · rcases le_total (genTag x) (genTag z) with hxz | hzx
    · exact jacobiCyclicRat_swap23 σ x z y (jacobiCyclicRat_of_tag_le σ x z y hxz hzy)
    · exact jacobiCyclicRat_rotate σ z x y (jacobiCyclicRat_of_tag_le σ z x y hzx hxy)
  · rcases le_total (genTag x) (genTag z) with hxz | hzx
    · exact jacobiCyclicRat_swap23 σ x z y
        (jacobiCyclicRat_rotate σ y x z (jacobiCyclicRat_of_tag_le σ y x z hyx hxz))
    · exact jacobiCyclicRat_rotate σ z x y
        (jacobiCyclicRat_rotate σ y z x (jacobiCyclicRat_of_tag_le σ y z x hyz hzx))
  · exact jacobiCyclicRat_rotate σ z x y
      (jacobiCyclicRat_swap23 σ z y x (jacobiCyclicRat_of_tag_le σ z y x hzy hyx))

private noncomputable def ratToK (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K] :
    (SmallN4Gen →₀ ℚ) →+ SmallN4SCA K σ where
  toFun f := ⟨f.mapRange (algebraMap ℚ K) (map_zero _)⟩
  map_zero' := SmallN4SCA.ext <| by simp
  map_add' _ _ := SmallN4SCA.ext <| by simp [Finsupp.mapRange_add]

private lemma ratToK_toFinsupp {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (f : SmallN4Gen →₀ ℚ) (g : SmallN4Gen) :
    (ratToK K σ f).toFinsupp g = algebraMap ℚ K (f g) := rfl
private lemma ratToK_units_smul {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K] (u : ℤˣ)
    (f : SmallN4Gen →₀ ℚ) : ratToK K σ (u • f) = u • ratToK K σ f := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private noncomputable def genBracket (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K]
    (x y : SmallN4Gen) : SmallN4SCA K σ := ratToK K σ (genBracketRat σ x y)

private lemma genBracket_mem {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    genBracket K σ x y ∈ smallN4Grading K σ (x.parity + y.parity) := fun z hz ↦ by
  rw [genBracket, ratToK_toFinsupp]
  have hf : genBracketRat σ x y z = 0 := by
    by_contra hne; exact hz (genBracketRat_parity σ x y z hne)
  rw [hf, map_zero]

private lemma genBracket_skew {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    genBracket K σ x y = -(koszulSign x.parity y.parity • genBracket K σ y x) := by
  rw [genBracket, genBracketRat_skew σ x y, map_neg, ratToK_units_smul]; rfl

private noncomputable def smallN4Bracket (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K] :
    SmallN4SCA K σ →ₗ[K] SmallN4SCA K σ →ₗ[K] SmallN4SCA K σ :=
  LinearMap.compl₂
    ((Finsupp.linearCombination K fun x ↦
      Finsupp.linearCombination K (genBracket K σ x)).comp
      (SmallN4SCA.equivFinsupp K σ).toLinearMap)
    (SmallN4SCA.equivFinsupp K σ).toLinearMap

private lemma smallN4Bracket_apply {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (a b : SmallN4SCA K σ) :
    smallN4Bracket K σ a b =
      a.toFinsupp.sum fun x cx ↦ b.toFinsupp.sum fun y cy ↦ (cx * cy) • genBracket K σ x y := by
  simp only [smallN4Bracket, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, SmallN4SCA.equivFinsupp_apply, Finsupp.linearCombination_apply,
    LinearMap.finsupp_sum_apply, LinearMap.smul_apply, Finsupp.smul_sum, smul_smul]

private lemma smallN4Bracket_gen {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    smallN4Bracket K σ (gen x : SmallN4SCA K σ) (gen y) = genBracket K σ x y := by
  simp [smallN4Bracket_apply]

private lemma smallN4Bracket_gen_ratToK {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x : SmallN4Gen) (f : SmallN4Gen →₀ ℚ) :
    smallN4Bracket K σ (gen x : SmallN4SCA K σ) (ratToK K σ f) =
      ratToK K σ (linBracketRat σ (Finsupp.single x 1) f) := by
  classical
  rw [smallN4Bracket_apply, toFinsupp_gen, Finsupp.sum_single_index (by simp),
    linBracketRat, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply,
    show (ratToK K σ f).toFinsupp = f.mapRange (algebraMap ℚ K) (map_zero _) from rfl,
    Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp only [one_mul, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ext g
  simp [genBracket, ratToK, Finsupp.mapRange_apply]

private lemma smallN4Bracket_mem_grading {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    {i j : ZMod 2} {a b : SmallN4SCA K σ} (ha : a ∈ smallN4Grading K σ i)
    (hb : b ∈ smallN4Grading K σ j) :
    smallN4Bracket K σ a b ∈ smallN4Grading K σ (i + j) := by
  rw [smallN4Bracket_apply]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ ?_
  have hpx : x.parity = i := by by_contra hne; exact Finsupp.mem_support_iff.mp hx (ha x hne)
  have hpy : y.parity = j := by by_contra hne; exact Finsupp.mem_support_iff.mp hy (hb y hne)
  simpa [hpx, hpy] using genBracket_mem (K := K) (σ := σ) x y

private lemma smallN4Bracket_skew {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    {i j : ZMod 2} {a b : SmallN4SCA K σ} (ha : a ∈ smallN4Grading K σ i)
    (hb : b ∈ smallN4Grading K σ j) :
    smallN4Bracket K σ a b = -(koszulSign i j • smallN4Bracket K σ b a) := by
  rw [smallN4Bracket_apply, smallN4Bracket_apply]
  simp only [Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := a.toFinsupp.support), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hpx : x.parity = i := by by_contra hne; exact Finsupp.mem_support_iff.mp hx (ha x hne)
  have hpy : y.parity = j := by by_contra hne; exact Finsupp.mem_support_iff.mp hy (hb y hne)
  rw [genBracket_skew (K := K) (σ := σ) x y, hpx, hpy, smul_neg, neg_inj,
    mul_comm (a.toFinsupp x), smul_comm (b.toFinsupp y * a.toFinsupp x) (koszulSign i j)]

private lemma smallN4Bracket_jacobi_cyclic_gen {K : Type*} {σ : SmallN4Sector} [Field K]
    [CharZero K] (x y z : SmallN4Gen) :
    koszulSign x.parity z.parity •
        smallN4Bracket K σ (gen x) (smallN4Bracket K σ (gen y) (gen z)) +
      koszulSign y.parity x.parity •
        smallN4Bracket K σ (gen y) (smallN4Bracket K σ (gen z) (gen x)) +
      koszulSign z.parity y.parity •
        smallN4Bracket K σ (gen z) (smallN4Bracket K σ (gen x) (gen y)) = 0 := by
  rw [smallN4Bracket_gen, smallN4Bracket_gen, smallN4Bracket_gen, genBracket, genBracket,
    genBracket, smallN4Bracket_gen_ratToK, smallN4Bracket_gen_ratToK, smallN4Bracket_gen_ratToK,
    ← ratToK_units_smul, ← ratToK_units_smul, ← ratToK_units_smul, ← map_add, ← map_add]
  change ratToK K σ (jacobiCyclicRat σ x y z) = 0
  rw [jacobiCyclicRat_eq_zero, map_zero]

private lemma grading_linear_eq_zero {K : Type*} {σ : SmallN4Sector} [Field K] {p : ZMod 2}
    {u : SmallN4SCA K σ} (hu : u ∈ smallN4Grading K σ p) (F : SmallN4SCA K σ →ₗ[K] SmallN4SCA K σ)
    (hgen : ∀ g : SmallN4Gen, g.parity = p → F (gen g) = 0) : F u = 0 := by
  rw [u.eq_sum_gen, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  rw [map_smul, hgen g (by by_contra hne; exact Finsupp.mem_support_iff.mp hg (hu g hne)),
    smul_zero]

private lemma smallN4Bracket_jacobi_cyclic {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    {i j k : ZMod 2} {a b c : SmallN4SCA K σ} (ha : a ∈ smallN4Grading K σ i)
    (hb : b ∈ smallN4Grading K σ j) (hc : c ∈ smallN4Grading K σ k) :
    koszulSign i k • smallN4Bracket K σ a (smallN4Bracket K σ b c) +
      koszulSign j i • smallN4Bracket K σ b (smallN4Bracket K σ c a) +
      koszulSign k j • smallN4Bracket K σ c (smallN4Bracket K σ a b) = 0 := by
  let jac (x y z : SmallN4SCA K σ) : SmallN4SCA K σ :=
    koszulSign i k • smallN4Bracket K σ x (smallN4Bracket K σ y z) +
      koszulSign j i • smallN4Bracket K σ y (smallN4Bracket K σ z x) +
      koszulSign k j • smallN4Bracket K σ z (smallN4Bracket K σ x y)
  refine grading_linear_eq_zero ha
    { toFun := fun x ↦ jac x b c
      map_add' := fun x₁ x₂ ↦ by simp only [jac, map_add, LinearMap.add_apply, smul_add]; abel
      map_smul' := fun r x ↦ by
        simp only [jac, map_smul, LinearMap.smul_apply, smul_add, smul_comm _ r]; rfl }
    fun x hx ↦ grading_linear_eq_zero hb
      { toFun := fun y ↦ jac (gen x) y c
        map_add' := fun y₁ y₂ ↦ by simp only [jac, map_add, LinearMap.add_apply, smul_add]; abel
        map_smul' := fun r y ↦ by
          simp only [jac, map_smul, LinearMap.smul_apply, smul_add, smul_comm _ r]; rfl }
      fun y hy ↦ grading_linear_eq_zero hc
        { toFun := fun z ↦ jac (gen x) (gen y) z
          map_add' := fun z₁ z₂ ↦ by simp only [jac, map_add, LinearMap.add_apply, smul_add]; abel
          map_smul' := fun r z ↦ by
            simp only [jac, map_smul, LinearMap.smul_apply, smul_add, smul_comm _ r]; rfl }
        fun z hz ↦ by
          simp only [jac, ← hx, ← hy, ← hz]
          exact smallN4Bracket_jacobi_cyclic_gen x y z

private lemma smallN4Bracket_jacobi {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    {i j : ZMod 2} {a b : SmallN4SCA K σ} (c : SmallN4SCA K σ)
    (ha : a ∈ smallN4Grading K σ i) (hb : b ∈ smallN4Grading K σ j) :
    smallN4Bracket K σ a (smallN4Bracket K σ b c) =
      smallN4Bracket K σ (smallN4Bracket K σ a b) c +
        koszulSign i j • smallN4Bracket K σ b (smallN4Bracket K σ a c) := by
  have hhom : ∀ {k : ZMod 2} {w : SmallN4SCA K σ}, w ∈ smallN4Grading K σ k →
      smallN4Bracket K σ a (smallN4Bracket K σ b w) =
        smallN4Bracket K σ (smallN4Bracket K σ a b) w +
          koszulSign i j • smallN4Bracket K σ b (smallN4Bracket K σ a w) := fun {k w} hw ↦ by
    have hcyc := congrArg (fun t ↦ koszulSign i k • t) (smallN4Bracket_jacobi_cyclic ha hb hw)
    simp only [smul_zero, smul_add, smul_smul, koszulSign_mul_self, one_smul] at hcyc
    have h2 : (koszulSign i k * koszulSign j i) • smallN4Bracket K σ b (smallN4Bracket K σ w a) =
        -(koszulSign i j • smallN4Bracket K σ b (smallN4Bracket K σ a w)) := by
      rw [smallN4Bracket_skew hw ha, map_neg,
        show ∀ (u : ℤˣ) (t : SmallN4SCA K σ),
            smallN4Bracket K σ b (u • t) = u • smallN4Bracket K σ b t
          from fun u t ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp,
        smul_neg]
      congr 1; simp only [smul_smul]; congr 1
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    have h3 : (koszulSign i k * koszulSign k j) • smallN4Bracket K σ w (smallN4Bracket K σ a b) =
        -smallN4Bracket K σ (smallN4Bracket K σ a b) w := by
      rw [smallN4Bracket_skew hw (smallN4Bracket_mem_grading ha hb), smul_neg]
      congr 1; simp only [smul_smul]
      rw [show koszulSign i k * koszulSign k j * koszulSign k (i + j) = 1 from by
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> decide,
        one_smul]
    rw [h2, h3] at hcyc
    have hsum : smallN4Bracket K σ a (smallN4Bracket K σ b w) +
        -(smallN4Bracket K σ (smallN4Bracket K σ a b) w +
          koszulSign i j • smallN4Bracket K σ b (smallN4Bracket K σ a w)) = 0 := by
      rw [neg_add, ← hcyc]; abel
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
  rw [← proj_zero_add_proj_one (smallN4Grading K σ) c, map_add, map_add]
  simp only [map_add, smul_add]
  rw [hhom (proj_mem (smallN4Grading K σ) 0 c), hhom (proj_mem (smallN4Grading K σ) 1 c)]
  abel

/-- Canonical Lie superalgebra builder on `SmallN4SCA K σ`. -/
@[instance_reducible]
noncomputable def mkLieSuperalgebraSmallN4 (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K] :
    LieSuperalgebra K (smallN4Grading K σ) where
  bracket := smallN4Bracket K σ
  bracket_mem_grading := @fun _ _ _ _ hx hy ↦ smallN4Bracket_mem_grading hx hy
  bracket_skew := @fun _ _ _ _ hx hy ↦ smallN4Bracket_skew hx hy
  bracket_jacobi := @fun _ _ _ _ z hx hy ↦ smallN4Bracket_jacobi z hx hy

/-- Canonical Lie superalgebra instance on `SmallN4SCA K σ` graded by `smallN4Grading K σ`. -/
noncomputable instance instLieSuperalgebraSmallN4 (K : Type*) (σ : SmallN4Sector) [Field K]
    [CharZero K] : LieSuperalgebra K (smallN4Grading K σ) :=
  mkLieSuperalgebraSmallN4 K σ

private lemma ratCast_pow {K : Type*} [Field K] [CharZero K] (q : ℚ) (n : ℕ) :
    ((q ^ n : ℚ) : K) = (q : K) ^ n :=
  map_pow (Rat.castHom K) q n

private lemma ratToK_single {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (g : SmallN4Gen) (c : ℚ) :
    ratToK K σ (Finsupp.single g c) = (c : K) • (gen g : SmallN4SCA K σ) := by
  classical
  ext t
  simp only [ratToK_toFinsupp, toFinsupp_smul, FunLike.coe_smul, Pi.smul_apply, toFinsupp_gen,
    Finsupp.single_apply, smul_eq_mul, eq_ratCast]
  split_ifs <;> simp

private lemma ratToK_single_one {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (g : SmallN4Gen) : ratToK K σ (Finsupp.single g 1) = (gen g : SmallN4SCA K σ) := by
  rw [ratToK_single, Rat.cast_one, one_smul]

private lemma ratToK_single_neg_one {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (g : SmallN4Gen) : ratToK K σ (Finsupp.single g (-1)) = -(gen g : SmallN4SCA K σ) := by
  rw [ratToK_single, Rat.cast_neg, Rat.cast_one, neg_one_smul]

private lemma ratToK_centralTerm {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (k : ℤ) (c : ℚ) :
    ratToK K σ (centralTerm k c) =
      if k = 0 then (c : K) • (gen .C : SmallN4SCA K σ) else 0 := by
  dsimp [centralTerm]; split_ifs <;> simp [ratToK_single]

/-- Explicit superbracket `[gen x, gen y]` of two mode generators in `SmallN4SCA K σ`. -/
noncomputable def smallN4GenBracket (K : Type*) (σ : SmallN4Sector) [Field K] [CharZero K]
    (x y : SmallN4Gen) : SmallN4SCA K σ :=
  genBracket K σ x y

/-- Superbracket evaluation on two mode generators `gen x` and `gen y`. -/
@[simp, grind =] theorem bracket_gen {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    bracket (smallN4Grading K σ) (gen x : SmallN4SCA K σ) (gen y) =
      smallN4GenBracket K σ x y :=
  smallN4Bracket_gen x y

/-- `smallN4GenBracket K σ x y` is homogeneous of parity `x.parity + y.parity`. -/
theorem smallN4GenBracket_mem_grading {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    smallN4GenBracket K σ x y ∈ smallN4Grading K σ (x.parity + y.parity) :=
  genBracket_mem x y

/-- Graded skew-symmetry of `smallN4GenBracket` on mode generators. -/
theorem smallN4GenBracket_skew {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]
    (x y : SmallN4Gen) :
    smallN4GenBracket K σ x y =
      -(koszulSign x.parity y.parity • smallN4GenBracket K σ y x) :=
  genBracket_skew x y

section SmallN4GenBracketAPI

variable {K : Type*} {σ : SmallN4Sector} [Field K] [CharZero K]

private lemma smallN4GenBracket_eval (x y : SmallN4Gen) :
    smallN4GenBracket K σ x y = ratToK K σ (genBracketRat σ x y) := rfl

private lemma ratToK_sub_half (g : SmallN4Gen) (m k : ℤ) :
    ratToK K σ (Finsupp.single g ((m : ℚ) / 2 - (k + halfShift σ))) =
      ((m : K) / 2 - ((k : K) + halfShift σ)) • (gen g : SmallN4SCA K σ) := by
  rw [ratToK_single]; push_cast; rfl

private lemma ratToK_neg_sub_half (g : SmallN4Gen) (k m : ℤ) :
    ratToK K σ (Finsupp.single g (-((m : ℚ) / 2 - (k + halfShift σ)))) =
      ((k : K) + halfShift σ - (m : K) / 2) • (gen g : SmallN4SCA K σ) := by
  rw [ratToK_single]; congr 1; push_cast; ring

@[simp, grind =] theorem smallN4GenBracket_C_left (y : SmallN4Gen) :
    smallN4GenBracket K σ .C y = 0 := by
  cases y <;> simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_C_right (x : SmallN4Gen) :
    smallN4GenBracket K σ x .C = 0 := by
  cases x <;> simp [smallN4GenBracket_eval, genBracketRat]

@[simp, grind =] theorem smallN4GenBracket_L_L (m n : ℤ) :
    smallN4GenBracket K σ (.L m) (.L n) = ((m : K) - n) • gen (.L (m + n)) +
      if m + n = 0 then (((m : K) ^ 3 - m) / 12) • gen .C else 0 := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single, ratToK_centralTerm, ratCast_pow,
    sub_smul]
@[simp, grind =] theorem smallN4GenBracket_L_J0 (m n : ℤ) :
    smallN4GenBracket K σ (.L m) (.J0 n) = -((n : K) • gen (.J0 (m + n))) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_L_Jp (m n : ℤ) :
    smallN4GenBracket K σ (.L m) (.Jp n) = -((n : K) • gen (.Jp (m + n))) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_L_Jm (m n : ℤ) :
    smallN4GenBracket K σ (.L m) (.Jm n) = -((n : K) • gen (.Jm (m + n))) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_L_Gp (m k : ℤ) :
    smallN4GenBracket K σ (.L m) (.Gp k) =
      ((m : K) / 2 - ((k : K) + halfShift σ)) • gen (.Gp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_sub_half]
@[simp, grind =] theorem smallN4GenBracket_L_Gm (m k : ℤ) :
    smallN4GenBracket K σ (.L m) (.Gm k) =
      ((m : K) / 2 - ((k : K) + halfShift σ)) • gen (.Gm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_sub_half]
@[simp, grind =] theorem smallN4GenBracket_L_Gbp (m k : ℤ) :
    smallN4GenBracket K σ (.L m) (.Gbp k) =
      ((m : K) / 2 - ((k : K) + halfShift σ)) • gen (.Gbp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_sub_half]
@[simp, grind =] theorem smallN4GenBracket_L_Gbm (m k : ℤ) :
    smallN4GenBracket K σ (.L m) (.Gbm k) =
      ((m : K) / 2 - ((k : K) + halfShift σ)) • gen (.Gbm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_sub_half]

@[simp, grind =] theorem smallN4GenBracket_J0_L (m n : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.L n) = (m : K) • gen (.J0 (m + n)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_J0_J0 (m n : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.J0 n) =
      if m + n = 0 then ((m : K) / 3) • gen .C else 0 := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_centralTerm]
@[simp, grind =] theorem smallN4GenBracket_J0_Jp (m n : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Jp n) = (2 : K) • gen (.Jp (m + n)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_J0_Jm (m n : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Jm n) = -((2 : K) • gen (.Jm (m + n))) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_J0_Gp (m k : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Gp k) = gen (.Gp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_J0_Gm (m k : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Gm k) = -gen (.Gm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_J0_Gbp (m k : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Gbp k) = gen (.Gbp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_J0_Gbm (m k : ℤ) :
    smallN4GenBracket K σ (.J0 m) (.Gbm k) = -gen (.Gbm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]

@[simp, grind =] theorem smallN4GenBracket_Jp_L (m n : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.L n) = (m : K) • gen (.Jp (m + n)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_Jp_J0 (m n : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.J0 n) = -((2 : K) • gen (.Jp (m + n))) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_Jp_Jp (m n : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Jp n) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Jp_Jm (m n : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Jm n) =
      gen (.J0 (m + n)) + if m + n = 0 then ((m : K) / 6) • gen .C else 0 := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single_one, ratToK_centralTerm]
@[simp, grind =] theorem smallN4GenBracket_Jp_Gp (m k : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Gp k) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Jp_Gm (m k : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Gm k) = gen (.Gp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Jp_Gbp (m k : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Gbp k) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Jp_Gbm (m k : ℤ) :
    smallN4GenBracket K σ (.Jp m) (.Gbm k) = -gen (.Gbp (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]

@[simp, grind =] theorem smallN4GenBracket_Jm_L (m n : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.L n) = (m : K) • gen (.Jm (m + n)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_Jm_J0 (m n : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.J0 n) = (2 : K) • gen (.Jm (m + n)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single]
@[simp, grind =] theorem smallN4GenBracket_Jm_Jp (m n : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Jp n) = -(gen (.J0 (m + n)) : SmallN4SCA K σ) +
      if m + n = 0 then ((m : K) / 6) • gen .C else 0 := by
  rw [smallN4GenBracket_eval, genBracketRat, map_add, ratToK_single_neg_one, ratToK_centralTerm]
  simp
@[simp, grind =] theorem smallN4GenBracket_Jm_Jm (m n : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Jm n) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Jm_Gp (m k : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Gp k) = gen (.Gm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Jm_Gm (m k : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Gm k) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Jm_Gbp (m k : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Gbp k) = -gen (.Gbm (m + k)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_Jm_Gbm (m k : ℤ) :
    smallN4GenBracket K σ (.Jm m) (.Gbm k) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]

@[simp, grind =] theorem smallN4GenBracket_Gp_L (k m : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.L m) =
      ((k : K) + halfShift σ - (m : K) / 2) • gen (.Gp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_neg_sub_half]
@[simp, grind =] theorem smallN4GenBracket_Gp_J0 (k m : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.J0 m) = -gen (.Gp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_Gp_Jp (k m : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Jp m) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gp_Jm (k m : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Jm m) = -gen (.Gm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_Gp_Gp (k l : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Gp l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gp_Gm (k l : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Gm l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gp_Gbp (k l : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Gbp l) =
      ((k : K) - l) • gen (.Jp (k + l + fermShift σ)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single, sub_smul]
@[simp, grind =] theorem smallN4GenBracket_Gp_Gbm (k l : ℤ) :
    smallN4GenBracket K σ (.Gp k) (.Gbm l) = gen (.L (k + l + fermShift σ)) +
      (((k : K) - l) / 2) • gen (.J0 (k + l + fermShift σ)) +
      if k + l + fermShift σ = 0 then
        ((((k : K) + halfShift σ) ^ 2 - (4 : K)⁻¹) / 6) • gen .C else 0 := by
  rw [smallN4GenBracket_eval, genBracketRat, map_add, map_add, ratToK_single_one, ratToK_single,
    ratToK_centralTerm]
  simp [ratCast_pow]

@[simp, grind =] theorem smallN4GenBracket_Gm_L (k m : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.L m) =
      ((k : K) + halfShift σ - (m : K) / 2) • gen (.Gm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_neg_sub_half]
@[simp, grind =] theorem smallN4GenBracket_Gm_J0 (k m : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.J0 m) = gen (.Gm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Gm_Jp (k m : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Jp m) = -gen (.Gp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_Gm_Jm (k m : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Jm m) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gm_Gp (k l : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Gp l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gm_Gm (k l : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Gm l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gm_Gbp (k l : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Gbp l) = gen (.L (k + l + fermShift σ)) +
      -((((k : K) - l) / 2) • gen (.J0 (k + l + fermShift σ))) +
      if k + l + fermShift σ = 0 then
        ((((k : K) + halfShift σ) ^ 2 - (4 : K)⁻¹) / 6) • gen .C else 0 := by
  rw [smallN4GenBracket_eval, genBracketRat, map_add, map_add, ratToK_single_one, ratToK_single,
    ratToK_centralTerm]
  simp [ratCast_pow]
@[simp, grind =] theorem smallN4GenBracket_Gm_Gbm (k l : ℤ) :
    smallN4GenBracket K σ (.Gm k) (.Gbm l) =
      ((k : K) - l) • gen (.Jm (k + l + fermShift σ)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single, sub_smul]

@[simp, grind =] theorem smallN4GenBracket_Gbp_L (k m : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.L m) =
      ((k : K) + halfShift σ - (m : K) / 2) • gen (.Gbp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_neg_sub_half]
@[simp, grind =] theorem smallN4GenBracket_Gbp_J0 (k m : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.J0 m) = -gen (.Gbp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_neg_one]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Jp (k m : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Jp m) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Jm (k m : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Jm m) = gen (.Gbm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Gp (k l : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Gp l) =
      ((l : K) - k) • gen (.Jp (k + l + fermShift σ)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single, sub_smul, add_comm l k]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Gm (k l : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Gm l) = gen (.L (k + l + fermShift σ)) +
      -((((l : K) - k) / 2) • gen (.J0 (k + l + fermShift σ))) +
      if k + l + fermShift σ = 0 then
        ((((l : K) + halfShift σ) ^ 2 - (4 : K)⁻¹) / 6) • gen .C
      else 0 := by
  rw [smallN4GenBracket_eval, genBracketRat, map_add, map_add, ratToK_single_one, ratToK_single,
    ratToK_centralTerm]
  simp [ratCast_pow, add_comm l k]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Gbp (k l : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Gbp l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gbp_Gbm (k l : ℤ) :
    smallN4GenBracket K σ (.Gbp k) (.Gbm l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]

@[simp, grind =] theorem smallN4GenBracket_Gbm_L (k m : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.L m) =
      ((k : K) + halfShift σ - (m : K) / 2) • gen (.Gbm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_neg_sub_half]
@[simp, grind =] theorem smallN4GenBracket_Gbm_J0 (k m : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.J0 m) = gen (.Gbm (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Jp (k m : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Jp m) = gen (.Gbp (k + m)) := by
  rw [smallN4GenBracket_eval, genBracketRat, ratToK_single_one]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Jm (k m : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Jm m) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Gp (k l : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Gp l) = gen (.L (k + l + fermShift σ)) +
      (((l : K) - k) / 2) • gen (.J0 (k + l + fermShift σ)) +
      if k + l + fermShift σ = 0 then
        ((((l : K) + halfShift σ) ^ 2 - (4 : K)⁻¹) / 6) • gen .C
      else 0 := by
  rw [smallN4GenBracket_eval, genBracketRat, map_add, map_add, ratToK_single_one, ratToK_single,
    ratToK_centralTerm]
  simp [ratCast_pow, add_comm l k]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Gm (k l : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Gm l) =
      ((l : K) - k) • gen (.Jm (k + l + fermShift σ)) := by
  simp [smallN4GenBracket_eval, genBracketRat, ratToK_single, sub_smul, add_comm l k]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Gbp (k l : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Gbp l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]
@[simp, grind =] theorem smallN4GenBracket_Gbm_Gbm (k l : ℤ) :
    smallN4GenBracket K σ (.Gbm k) (.Gbm l) = 0 := by
  simp [smallN4GenBracket_eval, genBracketRat]

end SmallN4GenBracketAPI

end PaperLib.Algebra.Vertex.SmallN4
