module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import TauCeti.GroupTheory.GroupAlgGeom.Linear
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Presentation.Tietze.Abelianization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic

/-!
# Matrix Heisenberg Groups and Linear Embeddings

For $n \in \mathbb{N}$ and a ring $R$, the $(2n + 1)$-dimensional **matrix Heisenberg group**
`Group.MatrixHeisenbergGroup n R` consists of triples `(a, b, c)` with
$a, b : \mathrm{Fin}\, n \to R$ and $c : R$, representing the block upper-unitriangular matrices
$$
  \begin{pmatrix} 1 & a^{\mathsf{T}} & c \\ 0 & I_n & b \\ 0 & 0 & 1 \end{pmatrix}
  \in \mathrm{GL}_{n+2}(R)
$$
under $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + \sum_i a_i b'_i)$. At $n = 0$ this
recovers `Multiplicative R`, while at $n = 1$ it is canonically isomorphic to
`TauCeti.HeisenbergGroup R`.

## Main declarations

- `Group.MatrixHeisenbergGroup`, `Group.MatrixHeisenbergGroup.equivProd`,
  `Group.MatrixHeisenbergGroup.card_eq`, `Group.MatrixHeisenbergGroup.pow_eq`,
  `Group.MatrixHeisenbergGroup.zpow_eq`: carrier, cardinality, group structure, and ring-general
  power formulas without inverting $2$.
- `Group.MatrixHeisenbergGroup.zAxis`, `Group.MatrixHeisenbergGroup.zAxis_le_center`,
  `Group.MatrixHeisenbergGroup.commutatorElement_eq`,
  `Group.MatrixHeisenbergGroup.center_eq_zAxis`,
  `Group.MatrixHeisenbergGroup.commutator_eq_zAxis`,
  `Group.MatrixHeisenbergGroup.center_eq_commutator`: center and derived subgroup.
- `Group.MatrixHeisenbergGroup.mulEquivMultiplicative`,
  `Group.MatrixHeisenbergGroup.isMulCommutative_zero`,
  `Group.MatrixHeisenbergGroup.commutator_zero_eq_bot`,
  `Group.MatrixHeisenbergGroup.mulEquivHeisenbergGroup`,
  `Group.MatrixHeisenbergGroup.toMatrixHom`,
  `Group.MatrixHeisenbergGroup.toMatrixHom_injective`,
  `Group.MatrixHeisenbergGroup.toMatrixGL`,
  `Group.MatrixHeisenbergGroup.toMatrixGL_injective`,
  `Group.MatrixHeisenbergGroup.isEquationallyNoetherian`: specializations, faithful linear
  embeddings, and equational Noetherianity over commutative Noetherian rings.
- `Group.MatrixHeisenbergGroup.scaleLeftHom`,
  `Group.MatrixHeisenbergGroup.surjective_zpow_of_isUnit`: left-scaling endomorphisms and root
  surjectivity for invertible integers.
- `Group.MatrixHeisenbergGroup.exists_nontrivial_zero_rat_isMulCommutative`,
  `Group.MatrixHeisenbergGroup.exists_nontrivial_one_rat_not_isMulCommutative`,
  `Group.MatrixHeisenbergGroup.exists_nontrivial_two_zmod_two`: concrete `[Nontrivial]` witnesses.

## References

* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Group

/-- The $(2n + 1)$-dimensional matrix Heisenberg group over a ring $R$, realized on triples
`(a, b, c)` with `a b : Fin n → R` and `c : R`, corresponding to block upper-unitriangular
$(n + 2) \times (n + 2)$ matrices. -/
@[ext]
structure MatrixHeisenbergGroup (n : ℕ) (R : Type*) where
  /-- The top row block `(0, 1..n)` of length `n`. -/
  a : Fin n → R
  /-- The right column block `(1..n, n+1)` of length `n`. -/
  b : Fin n → R
  /-- The top-right corner entry `(0, n+1)`. -/
  c : R

namespace MatrixHeisenbergGroup

section TypeEquiv

variable {n : ℕ} {R : Type*}

/-- Type equivalence between `MatrixHeisenbergGroup n R` and `(Fin n → R) × (Fin n → R) × R`. -/
def equivProd : MatrixHeisenbergGroup n R ≃ (Fin n → R) × (Fin n → R) × R where
  toFun g := (g.a, g.b, g.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

@[simp, grind =] theorem equivProd_apply (g : MatrixHeisenbergGroup n R) :
    equivProd g = (g.a, g.b, g.c) := rfl

@[simp, grind =] theorem equivProd_symm_apply (p : (Fin n → R) × (Fin n → R) × R) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

instance instFintype [Fintype R] : Fintype (MatrixHeisenbergGroup n R) :=
  Fintype.ofEquiv _ equivProd.symm

instance instFinite [Finite R] : Finite (MatrixHeisenbergGroup n R) :=
  Finite.of_equiv _ equivProd.symm

/-- The cardinality of `MatrixHeisenbergGroup n R` is `(Nat.card R) ^ (2 * n + 1)`. -/
theorem card_eq : Nat.card (MatrixHeisenbergGroup n R) = Nat.card R ^ (2 * n + 1) := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  ring

end TypeEquiv

section RingGroup

variable {n : ℕ} {R : Type*} [Ring R]

instance instMul : Mul (MatrixHeisenbergGroup n R) :=
  ⟨fun g h ↦ ⟨g.a + h.a, g.b + h.b, g.c + h.c + ∑ i, g.a i * h.b i⟩⟩

instance instOne : One (MatrixHeisenbergGroup n R) :=
  ⟨⟨0, 0, 0⟩⟩

instance instInv : Inv (MatrixHeisenbergGroup n R) :=
  ⟨fun g ↦ ⟨-g.a, -g.b, -g.c + ∑ i, g.a i * g.b i⟩⟩

/-- Definitional formula for multiplication in `MatrixHeisenbergGroup n R`. -/
theorem mul_def (g h : MatrixHeisenbergGroup n R) :
    g * h = ⟨g.a + h.a, g.b + h.b, g.c + h.c + ∑ i, g.a i * h.b i⟩ := rfl

/-- Definitional formula for the identity element of `MatrixHeisenbergGroup n R`. -/
theorem one_def : (1 : MatrixHeisenbergGroup n R) = ⟨0, 0, 0⟩ := rfl

/-- Definitional formula for inversion in `MatrixHeisenbergGroup n R`. -/
theorem inv_def (g : MatrixHeisenbergGroup n R) :
    g⁻¹ = ⟨-g.a, -g.b, -g.c + ∑ i, g.a i * g.b i⟩ := rfl

@[simp, grind =] theorem mul_a (g h : MatrixHeisenbergGroup n R) : (g * h).a = g.a + h.a := rfl

@[simp, grind =] theorem mul_b (g h : MatrixHeisenbergGroup n R) : (g * h).b = g.b + h.b := rfl

@[simp, grind =] theorem mul_c (g h : MatrixHeisenbergGroup n R) :
    (g * h).c = g.c + h.c + ∑ i, g.a i * h.b i := rfl

@[simp, grind =] theorem one_a : (1 : MatrixHeisenbergGroup n R).a = 0 := rfl

@[simp, grind =] theorem one_b : (1 : MatrixHeisenbergGroup n R).b = 0 := rfl

@[simp, grind =] theorem one_c : (1 : MatrixHeisenbergGroup n R).c = 0 := rfl

@[simp, grind =] theorem inv_a (g : MatrixHeisenbergGroup n R) : g⁻¹.a = -g.a := rfl

@[simp, grind =] theorem inv_b (g : MatrixHeisenbergGroup n R) : g⁻¹.b = -g.b := rfl

@[simp, grind =] theorem inv_c (g : MatrixHeisenbergGroup n R) :
    g⁻¹.c = -g.c + ∑ i, g.a i * g.b i := rfl

instance instGroup : Group (MatrixHeisenbergGroup n R) where
  mul_assoc x y z := by
    ext i <;> [simp [add_assoc]; simp [add_assoc];
      (simp only [mul_c, mul_a, mul_b, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib];
        abel)]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext i <;> [simp; simp; simp [Finset.sum_neg_distrib]]

/-- Explicit natural-power formula in `MatrixHeisenbergGroup n R`:
`g ^ k = ⟨k • g.a, k • g.b, k • g.c + (k.choose 2) • ∑ i, g.a i * g.b i⟩`. -/
theorem pow_eq (g : MatrixHeisenbergGroup n R) (k : ℕ) :
    g ^ k = ⟨k • g.a, k • g.b, k • g.c + k.choose 2 • ∑ i, g.a i * g.b i⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1
    ext i
    · simp [add_smul]
    · simp [add_smul]
    · rw [hch]
      simp only [mul_c, Pi.smul_apply]
      have hsum : ∑ j : Fin n, (k • g.a j) * g.b j = (k : R) * ∑ j : Fin n, g.a j * g.b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [nsmul_eq_mul, mul_assoc]
      rw [hsum]
      simp only [nsmul_eq_mul]
      push_cast
      simp only [add_mul, one_mul]
      abel

private lemma int_ediv_two_ofNat (k : ℕ) :
    ((k : ℤ) * ((k : ℤ) - 1) / 2) = (k.choose 2 : ℤ) := by
  rw [Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ m =>
    have hnum : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = (((m + 1) * m : ℕ) : ℤ) := by
      push_cast; ring
    have hnat : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
    rw [hnum, hnat, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]

private lemma choose_two_add_choose_two_succ (k : ℕ) :
    k * k = k.choose 2 + (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      _ = m.choose 2 + (m + 1).choose 2 + 2 * m + 1 := by rw [ih]
      _ = (m + 1).choose 2 + ((m + 1) + (m + 1).choose 2) := by rw [h1]; ring
      _ = (m + 1).choose 2 + (m + 2).choose 2 := by rw [← h2]

/-- Explicit integer-power formula in `MatrixHeisenbergGroup n R` valid over any ring $R$ without
inverting $2$: `g ^ m = ⟨m • g.a, m • g.b, m • g.c + (m * (m - 1) / 2) • ∑ i, g.a i * g.b i⟩`. -/
theorem zpow_eq (g : MatrixHeisenbergGroup n R) (m : ℤ) :
    g ^ m = ⟨m • g.a, m • g.b, m • g.c + (m * (m - 1) / 2) • ∑ i, g.a i * g.b i⟩ := by
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, pow_eq, int_ediv_two_ofNat]
    simp
  | negSucc k =>
    have hed : (Int.negSucc k) * (Int.negSucc k - 1) / 2 = ((k + 2).choose 2 : ℤ) := by
      have h : (Int.negSucc k) * (Int.negSucc k - 1) =
          ((k + 2 : ℕ) : ℤ) * (((k + 2 : ℕ) : ℤ) - 1) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [h, int_ediv_two_ofNat]
    rw [zpow_negSucc, pow_eq, hed, Int.negSucc_eq]
    ext i
    · simp only [inv_a, Pi.neg_apply, Pi.smul_apply, ← natCast_zsmul, ← neg_zsmul]; push_cast; rfl
    · simp only [inv_b, Pi.neg_apply, Pi.smul_apply, ← natCast_zsmul, ← neg_zsmul]; push_cast; rfl
    · simp only [inv_c, Pi.smul_apply]
      have hsum : ∑ j : Fin n, ((k + 1) • g.a j) * ((k + 1) • g.b j) =
          (((k + 1) * (k + 1) : ℕ) : R) * ∑ j : Fin n, g.a j * g.b j := by
        simp only [Finset.mul_sum, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ((k + 1 : ℕ) : R) * g.a j * (((k + 1 : ℕ) : R) * g.b j)
            = ((k + 1 : ℕ) : R) * (g.a j * ((k + 1 : ℕ) : R)) * g.b j := by simp only [mul_assoc]
          _ = ((k + 1 : ℕ) : R) * (((k + 1 : ℕ) : R) * g.a j) * g.b j := by
              rw [(Nat.cast_commute (k + 1) (g.a j)).eq]
          _ = (((k + 1) * (k + 1) : ℕ) : R) * (g.a j * g.b j) := by
              push_cast; simp only [mul_assoc]
      rw [hsum, choose_two_add_choose_two_succ (k + 1)]
      simp only [nsmul_eq_mul, zsmul_eq_mul]
      push_cast
      simp only [add_mul, neg_mul]
      abel

/-- The central $z$-axis subgroup `{(0, 0, c)}` of `MatrixHeisenbergGroup n R`. -/
def zAxis : Subgroup (MatrixHeisenbergGroup n R) where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  mul_mem' := by rintro x y ⟨hxa, hxb⟩ ⟨hya, hyb⟩; simp [hxa, hxb, hya, hyb]
  one_mem' := by simp
  inv_mem' := by rintro x ⟨hxa, hxb⟩; simp [hxa, hxb]

/-- Definitional characterization of `MatrixHeisenbergGroup.zAxis`. -/
theorem zAxis_def : (zAxis (n := n) (R := R) : Set (MatrixHeisenbergGroup n R)) =
    {g | g.a = 0 ∧ g.b = 0} := rfl

@[simp, grind =]
theorem mem_zAxis_iff {g : MatrixHeisenbergGroup n R} :
    g ∈ (zAxis (n := n) (R := R)) ↔ g.a = 0 ∧ g.b = 0 := Iff.rfl

/-- The $z$-axis is contained in the center of `MatrixHeisenbergGroup n R`. -/
theorem zAxis_le_center :
    (zAxis (n := n) (R := R)) ≤ Subgroup.center (MatrixHeisenbergGroup n R) := by
  rintro g ⟨hga, hgb⟩
  rw [Subgroup.mem_center_iff]
  intro h; ext <;> simp [hga, hgb, add_comm]

/-- Explicit commutator formula in `MatrixHeisenbergGroup n R`:
`⁅x, y⁆ = ⟨0, 0, ∑ i, (x.a i * y.b i - y.a i * x.b i)⟩`. -/
theorem commutatorElement_eq (x y : MatrixHeisenbergGroup n R) :
    ⁅x, y⁆ = ⟨0, 0, ∑ i, (x.a i * y.b i - y.a i * x.b i)⟩ := by
  ext i <;> [simp [commutatorElement_def]; simp [commutatorElement_def];
    (simp only [commutatorElement_def, mul_c, mul_a, inv_c, inv_a, inv_b, Pi.add_apply,
      Pi.neg_apply, add_mul, neg_mul, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]; abel)]

/-- For every $n \in \mathbb{N}$ and every ring $R$, the center of `MatrixHeisenbergGroup n R`
equals `zAxis`. -/
theorem center_eq_zAxis : Subgroup.center (MatrixHeisenbergGroup n R) = zAxis := by
  refine le_antisymm (fun g hg ↦ ?_) zAxis_le_center
  rw [Subgroup.mem_center_iff] at hg
  rw [mem_zAxis_iff]
  classical
  constructor <;> ext i
  · simpa [Pi.single_apply] using congrArg MatrixHeisenbergGroup.c (hg ⟨0, Pi.single i 1, 0⟩)
  · simpa [Pi.single_apply] using
      (congrArg MatrixHeisenbergGroup.c (hg ⟨Pi.single i 1, 0, 0⟩)).symm

/-- For $n \ge 1$ and any ring $R$, the commutator subgroup of `MatrixHeisenbergGroup n R` equals
`zAxis`. -/
theorem commutator_eq_zAxis (hn : 1 ≤ n) :
    _root_.commutator (MatrixHeisenbergGroup n R) = zAxis := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_eq, mem_zAxis_iff]
    exact ⟨rfl, rfl⟩
  · classical
    obtain ⟨hga, hgb⟩ := mem_zAxis_iff.mp hg
    let i₀ : Fin n := ⟨0, hn⟩
    have heq : ⁅(⟨Pi.single i₀ g.c, 0, 0⟩ : MatrixHeisenbergGroup n R),
        ⟨0, Pi.single i₀ 1, 0⟩⁆ = g := by
      rw [commutatorElement_eq]
      ext i <;> [exact hga.symm ▸ rfl; exact hgb.symm ▸ rfl; simp [Pi.single_apply, i₀]]
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For $n \ge 1$ and any ring $R$, the center of `MatrixHeisenbergGroup n R` equals its commutator
subgroup. -/
theorem center_eq_commutator (hn : 1 ≤ n) :
    Subgroup.center (MatrixHeisenbergGroup n R) =
      _root_.commutator (MatrixHeisenbergGroup n R) :=
  center_eq_zAxis.trans (commutator_eq_zAxis hn).symm

/-- At $n = 0$, `MatrixHeisenbergGroup 0 R` is canonically isomorphic to `Multiplicative R`. -/
def mulEquivMultiplicative : MatrixHeisenbergGroup 0 R ≃* Multiplicative R where
  toFun g := Multiplicative.ofAdd g.c
  invFun x := ⟨0, 0, Multiplicative.toAdd x⟩
  left_inv g := by ext i <;> [exact i.elim0; exact i.elim0; rfl]
  right_inv _ := rfl
  map_mul' _ _ := by simp [ofAdd_add]

@[simp, grind =] theorem mulEquivMultiplicative_apply (g : MatrixHeisenbergGroup 0 R) :
    mulEquivMultiplicative g = Multiplicative.ofAdd g.c := rfl

@[simp, grind =] theorem mulEquivMultiplicative_symm_apply (x : Multiplicative R) :
    mulEquivMultiplicative.symm x = ⟨0, 0, Multiplicative.toAdd x⟩ := rfl

/-- At $n = 0$, `MatrixHeisenbergGroup 0 R` is commutative. -/
theorem isMulCommutative_zero : IsMulCommutative (MatrixHeisenbergGroup 0 R) :=
  mulEquivMultiplicative.symm.surjective.isMulCommutative

/-- At $n = 0$, the commutator subgroup of `MatrixHeisenbergGroup 0 R` is trivial. -/
theorem commutator_zero_eq_bot : _root_.commutator (MatrixHeisenbergGroup 0 R) = ⊥ :=
  (_root_.commutator_eq_bot_iff (MatrixHeisenbergGroup 0 R)).mpr isMulCommutative_zero

/-- At $n = 1$, `MatrixHeisenbergGroup 1 R` is canonically isomorphic to
`TauCeti.HeisenbergGroup R`. -/
def mulEquivHeisenbergGroup : MatrixHeisenbergGroup 1 R ≃* TauCeti.HeisenbergGroup R where
  toFun g := ⟨g.a 0, g.b 0, g.c⟩
  invFun h := ⟨fun _ ↦ h.x, fun _ ↦ h.y, h.z⟩
  left_inv g := by ext i <;> [rw [Fin.eq_zero i]; rw [Fin.eq_zero i]; rfl]
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp

@[simp, grind =] theorem mulEquivHeisenbergGroup_apply (g : MatrixHeisenbergGroup 1 R) :
    mulEquivHeisenbergGroup g = ⟨g.a 0, g.b 0, g.c⟩ := rfl

@[simp, grind =] theorem mulEquivHeisenbergGroup_symm_apply (h : TauCeti.HeisenbergGroup R) :
    mulEquivHeisenbergGroup.symm h = ⟨fun _ ↦ h.x, fun _ ↦ h.y, h.z⟩ := rfl

/-- Block upper-unitriangular `(n + 2) × (n + 2)` matrix `[[1, a, c], [0, I_n, b], [0, 0, 1]]`
associated to an element of `MatrixHeisenbergGroup n R`. -/
def toMatrix (g : MatrixHeisenbergGroup n R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of <| Fin.cases
    (Fin.cases 1 (Fin.lastCases g.c g.a))
    (Fin.lastCases
      (Fin.cases 0 (Fin.lastCases 1 fun _ ↦ 0))
      (fun i ↦ Fin.cases 0 (Fin.lastCases (g.b i) fun j ↦ if i = j then 1 else 0)))

/-- Definitional formula for `MatrixHeisenbergGroup.toMatrix`. -/
theorem toMatrix_def (g : MatrixHeisenbergGroup n R) :
    toMatrix g = Matrix.of (Fin.cases
      (Fin.cases 1 (Fin.lastCases g.c g.a))
      (Fin.lastCases
        (Fin.cases 0 (Fin.lastCases 1 fun _ ↦ 0))
        (fun i ↦ Fin.cases 0 (Fin.lastCases (g.b i) fun j ↦ if i = j then 1 else 0)))) := rfl

@[simp] theorem toMatrix_apply_zero_zero (g : MatrixHeisenbergGroup n R) :
    toMatrix g 0 0 = 1 := rfl

@[simp] theorem toMatrix_apply_zero_mid (g : MatrixHeisenbergGroup n R) (j : Fin n) :
    toMatrix g 0 j.castSucc.succ = g.a j := by
  simp [toMatrix]

@[simp] theorem toMatrix_apply_zero_last (g : MatrixHeisenbergGroup n R) :
    toMatrix g 0 (Fin.last (n + 1)) = g.c := by
  rw [← Fin.succ_last]
  simp only [toMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem toMatrix_apply_mid_zero (g : MatrixHeisenbergGroup n R) (i : Fin n) :
    toMatrix g i.castSucc.succ 0 = 0 := by
  simp [toMatrix]

@[simp] theorem toMatrix_apply_mid_mid (g : MatrixHeisenbergGroup n R) (i j : Fin n) :
    toMatrix g i.castSucc.succ j.castSucc.succ = if i = j then 1 else 0 := by
  simp [toMatrix]

@[simp] theorem toMatrix_apply_mid_last (g : MatrixHeisenbergGroup n R) (i : Fin n) :
    toMatrix g i.castSucc.succ (Fin.last (n + 1)) = g.b i := by
  rw [← Fin.succ_last]
  simp only [toMatrix, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc,
    Fin.lastCases_last]

@[simp] theorem toMatrix_apply_last_zero (g : MatrixHeisenbergGroup n R) :
    toMatrix g (Fin.last (n + 1)) 0 = 0 := by
  rw [← Fin.succ_last]
  simp only [toMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem toMatrix_apply_last_mid (g : MatrixHeisenbergGroup n R) (j : Fin n) :
    toMatrix g (Fin.last (n + 1)) j.castSucc.succ = 0 := by
  rw [← Fin.succ_last]
  simp only [toMatrix, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_last,
    Fin.lastCases_castSucc]

@[simp] theorem toMatrix_apply_last_last (g : MatrixHeisenbergGroup n R) :
    toMatrix g (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
  rw [← Fin.succ_last]
  simp only [toMatrix, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_last]

/-- `toMatrix` sends `1` to the identity matrix `1`. -/
@[simp] theorem toMatrix_one : toMatrix (1 : MatrixHeisenbergGroup n R) = 1 := by
  ext p q
  refine Fin.cases ?_ (Fin.lastCases ?_ fun i ↦ ?_) p <;>
    refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) q <;>
    simp only [Fin.succ_last, toMatrix_apply_zero_zero, toMatrix_apply_zero_mid,
      toMatrix_apply_zero_last, toMatrix_apply_mid_zero, toMatrix_apply_mid_mid,
      toMatrix_apply_mid_last, toMatrix_apply_last_zero, toMatrix_apply_last_mid,
      toMatrix_apply_last_last, one_a, one_b, one_c, Pi.zero_apply, Matrix.one_apply]
  · simp
  · simp [(Fin.last_pos.ne').symm]
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [Fin.last_pos.ne']
  · simp
  · simp [Fin.ext_iff, (Nat.ne_of_lt j.isLt).symm]
  · simp [Fin.succ_ne_zero]
  · simp [Fin.ext_iff, Nat.ne_of_lt i.isLt]
  · simp [Fin.succ_inj, Fin.castSucc_inj]

/-- `toMatrix` preserves multiplication. -/
@[simp] theorem toMatrix_mul (g h : MatrixHeisenbergGroup n R) :
    toMatrix (g * h) = toMatrix g * toMatrix h := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  refine Fin.cases ?_ (Fin.lastCases ?_ fun i ↦ ?_) p <;>
    refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) q <;>
    simp [Fin.succ_last, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;>
    abel

/-- Faithful matrix homomorphism `MatrixHeisenbergGroup n R →* Matrix (Fin (n + 2)) (Fin (n + 2)) R`
realizing `(a, b, c)` as `[[1, a, c], [0, I_n, b], [0, 0, 1]]`. -/
def toMatrixHom : MatrixHeisenbergGroup n R →* Matrix (Fin (n + 2)) (Fin (n + 2)) R where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- Definitional formula for `MatrixHeisenbergGroup.toMatrixHom`. -/
theorem toMatrixHom_def (g : MatrixHeisenbergGroup n R) : toMatrixHom g = toMatrix g := rfl

@[simp] theorem toMatrixHom_apply_zero_zero (g : MatrixHeisenbergGroup n R) :
    toMatrixHom g 0 0 = 1 := toMatrix_apply_zero_zero g

@[simp] theorem toMatrixHom_apply_zero_mid (g : MatrixHeisenbergGroup n R) (j : Fin n) :
    toMatrixHom g 0 j.castSucc.succ = g.a j := toMatrix_apply_zero_mid g j

@[simp] theorem toMatrixHom_apply_zero_last (g : MatrixHeisenbergGroup n R) :
    toMatrixHom g 0 (Fin.last (n + 1)) = g.c := toMatrix_apply_zero_last g

@[simp] theorem toMatrixHom_apply_mid_zero (g : MatrixHeisenbergGroup n R) (i : Fin n) :
    toMatrixHom g i.castSucc.succ 0 = 0 := toMatrix_apply_mid_zero g i

@[simp] theorem toMatrixHom_apply_mid_mid (g : MatrixHeisenbergGroup n R) (i j : Fin n) :
    toMatrixHom g i.castSucc.succ j.castSucc.succ = if i = j then 1 else 0 :=
  toMatrix_apply_mid_mid g i j

@[simp] theorem toMatrixHom_apply_mid_last (g : MatrixHeisenbergGroup n R) (i : Fin n) :
    toMatrixHom g i.castSucc.succ (Fin.last (n + 1)) = g.b i := toMatrix_apply_mid_last g i

@[simp] theorem toMatrixHom_apply_last_zero (g : MatrixHeisenbergGroup n R) :
    toMatrixHom g (Fin.last (n + 1)) 0 = 0 := toMatrix_apply_last_zero g

@[simp] theorem toMatrixHom_apply_last_mid (g : MatrixHeisenbergGroup n R) (j : Fin n) :
    toMatrixHom g (Fin.last (n + 1)) j.castSucc.succ = 0 := toMatrix_apply_last_mid g j

@[simp] theorem toMatrixHom_apply_last_last (g : MatrixHeisenbergGroup n R) :
    toMatrixHom g (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := toMatrix_apply_last_last g

/-- `MatrixHeisenbergGroup.toMatrixHom` is injective over any ring $R$. -/
theorem toMatrixHom_injective : Function.Injective (toMatrixHom (n := n) (R := R)) := by
  intro g h hgh
  ext i
  · simpa using congrFun (congrFun hgh 0) i.castSucc.succ
  · simpa using congrFun (congrFun hgh i.castSucc.succ) (Fin.last (n + 1))
  · simpa using congrFun (congrFun hgh 0) (Fin.last (n + 1))

/-- Faithful general-linear representation `MatrixHeisenbergGroup n R →* GL (Fin (n + 2)) R`. -/
def toMatrixGL : MatrixHeisenbergGroup n R →* GL (Fin (n + 2)) R :=
  toMatrixHom.toHomUnits

/-- Definitional formula for `MatrixHeisenbergGroup.toMatrixGL`. -/
theorem toMatrixGL_def : (toMatrixGL (n := n) (R := R)) = toMatrixHom.toHomUnits := rfl

@[simp, grind =] theorem coe_toMatrixGL (g : MatrixHeisenbergGroup n R) :
    ((toMatrixGL g : GL (Fin (n + 2)) R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
      toMatrixHom g := rfl

/-- `MatrixHeisenbergGroup.toMatrixGL` is injective over any ring $R$. -/
theorem toMatrixGL_injective : Function.Injective (toMatrixGL (n := n) (R := R)) :=
  fun _ _ h ↦ toMatrixHom_injective (congrArg Units.val h)

/-- Left-scaling endomorphism `⟨a, b, c⟩ ↦ ⟨r • a, b, r * c⟩` on `MatrixHeisenbergGroup n R`. -/
def scaleLeftHom (r : R) : MatrixHeisenbergGroup n R →* MatrixHeisenbergGroup n R where
  toFun g := ⟨r • g.a, g.b, r * g.c⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext i <;> [simp [mul_add]; simp; simp [mul_add, Finset.mul_sum, mul_assoc]]

/-- Definitional formula for `MatrixHeisenbergGroup.scaleLeftHom`. -/
theorem scaleLeftHom_def (r : R) (g : MatrixHeisenbergGroup n R) :
    scaleLeftHom r g = ⟨r • g.a, g.b, r * g.c⟩ := rfl

@[simp, grind =] theorem scaleLeftHom_apply (r : R) (g : MatrixHeisenbergGroup n R) :
    scaleLeftHom r g = ⟨r • g.a, g.b, r * g.c⟩ := rfl

/-- If `(m : R)` is a unit in $R$, then `g ↦ g ^ m` is surjective on `MatrixHeisenbergGroup n R`. -/
theorem surjective_zpow_of_isUnit {m : ℤ} (hm : IsUnit (m : R)) :
    Function.Surjective (fun g : MatrixHeisenbergGroup n R ↦ g ^ m) := by
  intro h
  let uinv : R := (hm.unit⁻¹ : Rˣ)
  have hmul : (m : R) * uinv = 1 := Units.mul_inv hm.unit
  let a' : Fin n → R := fun i ↦ uinv * h.a i
  let b' : Fin n → R := fun i ↦ uinv * h.b i
  let c' : R := uinv * (h.c - ((m * (m - 1) / 2 : ℤ) : R) * ∑ i, a' i * b' i)
  refine ⟨⟨a', b', c'⟩, ?_⟩
  dsimp only
  rw [zpow_eq]
  ext i
  · simp [zsmul_eq_mul, a', ← mul_assoc, hmul]
  · simp [zsmul_eq_mul, b', ← mul_assoc, hmul]
  · simp only [zsmul_eq_mul, c', ← mul_assoc, hmul, one_mul, sub_add_cancel]

end RingGroup

section EquationalNoetherian

/-- Over any commutative Noetherian ring $R$, `MatrixHeisenbergGroup n R` is equationally
Noetherian over any coefficient group homomorphism `ι : G →* MatrixHeisenbergGroup n R`. -/
theorem isEquationallyNoetherian {G : Type*} [Group G] {n : ℕ} {R : Type*}
    [CommRing R] [IsNoetherianRing R] (ι : G →* MatrixHeisenbergGroup n R) :
    TauCeti.GroupAlgGeom.IsEquationallyNoetherian ι :=
  TauCeti.GroupAlgGeom.isEquationallyNoetherian_of_injective_generalLinearGroup
    ι toMatrixGL toMatrixGL_injective

end EquationalNoetherian

section Witnesses

/-- Concrete `[Nontrivial]` witness at $n = 0$ over $\mathbb{Q}$: `MatrixHeisenbergGroup 0 ℚ` is
nontrivial and commutative. -/
theorem exists_nontrivial_zero_rat_isMulCommutative :
    Nontrivial (MatrixHeisenbergGroup 0 ℚ) ∧ IsMulCommutative (MatrixHeisenbergGroup 0 ℚ) :=
  ⟨⟨⟨0, 0, 1⟩, 1, fun h ↦ one_ne_zero (congrArg MatrixHeisenbergGroup.c h)⟩,
    isMulCommutative_zero⟩

/-- Concrete `[Nontrivial]` witness at $n = 1$ over $\mathbb{Q}$: `MatrixHeisenbergGroup 1 ℚ` is
nontrivial and non-abelian, with explicit nontrivial commutator. -/
theorem exists_nontrivial_one_rat_not_isMulCommutative :
    Nontrivial (MatrixHeisenbergGroup 1 ℚ) ∧ ¬ IsMulCommutative (MatrixHeisenbergGroup 1 ℚ) ∧
      ⁅(⟨fun _ ↦ 1, 0, 0⟩ : MatrixHeisenbergGroup 1 ℚ),
        (⟨0, fun _ ↦ 1, 0⟩ : MatrixHeisenbergGroup 1 ℚ)⁆ ≠ 1 := by
  have hcomm_ne :
      ⁅(⟨fun _ ↦ 1, 0, 0⟩ : MatrixHeisenbergGroup 1 ℚ),
        (⟨0, fun _ ↦ 1, 0⟩ : MatrixHeisenbergGroup 1 ℚ)⁆ ≠ 1 := by
    intro h
    have hc := congrArg MatrixHeisenbergGroup.c h
    rw [commutatorElement_eq] at hc
    simp at hc
  refine ⟨⟨(1 : MatrixHeisenbergGroup 1 ℚ), _, hcomm_ne.symm⟩, fun hcomm ↦ hcomm_ne ?_, hcomm_ne⟩
  exact commutatorElement_eq_one_iff_mul_comm.mpr (isMulCommutative_iff.mp hcomm _ _)

/-- Concrete `[Nontrivial]` witness at $n = 2$ over $\mathbb{Z}/2\mathbb{Z}$:
`MatrixHeisenbergGroup 2 (ZMod 2)` is finite of cardinality $32$, nontrivial, and non-abelian. -/
theorem exists_nontrivial_two_zmod_two :
    Nontrivial (MatrixHeisenbergGroup 2 (ZMod 2)) ∧
      Nat.card (MatrixHeisenbergGroup 2 (ZMod 2)) = 32 ∧
      ¬ IsMulCommutative (MatrixHeisenbergGroup 2 (ZMod 2)) := by
  have hcard : Nat.card (MatrixHeisenbergGroup 2 (ZMod 2)) = 32 := by
    rw [card_eq, Nat.card_zmod]; norm_num
  have hcomm_ne :
      ⁅(⟨![1, 0], 0, 0⟩ : MatrixHeisenbergGroup 2 (ZMod 2)),
        (⟨0, ![1, 0], 0⟩ : MatrixHeisenbergGroup 2 (ZMod 2))⁆ ≠ 1 := by
    intro h
    have hc := congrArg MatrixHeisenbergGroup.c h
    rw [commutatorElement_eq] at hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      mul_one, mul_zero, sub_zero, add_zero, one_c] at hc
    exact one_ne_zero hc
  refine ⟨⟨(1 : MatrixHeisenbergGroup 2 (ZMod 2)), _, hcomm_ne.symm⟩, hcard,
    fun hcomm ↦ hcomm_ne ?_⟩
  exact commutatorElement_eq_one_iff_mul_comm.mpr (isMulCommutative_iff.mp hcomm _ _)

end Witnesses

end MatrixHeisenbergGroup

end Group
