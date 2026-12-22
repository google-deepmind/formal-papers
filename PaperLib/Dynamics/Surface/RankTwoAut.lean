module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.ProperPower

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic
import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
import TauCeti.GroupTheory.FreeGroup.Nielsen.Generators
import TauCeti.GroupTheory.FreeGroup.Nielsen.RankOne
import TauCeti.GroupTheory.FreeGroup.Nielsen.Reduction
import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem
import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple
import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Special Automorphisms of the Rank-Two Free Group and Crisp--Paoluzzi Generation

Orientation-preserving automorphisms `FreeGroup.specialAutTwo` ($\mathrm{SAut}(F_2)$) of
`FreeGroup (Fin 2)`, abelianization to $\mathrm{GL}_2(\mathbb{Z})$ and $\mathrm{SL}_2(\mathbb{Z})$,
Crisp--Paoluzzi generation, $\ker(\mathrm{ab}) = \mathrm{Inn}(F_2)$, injectivity of `MulAut.conj`,
and commutator conjugacy and centralizer of $c_0 = x_0^{-1} x_1^{-1} x_0 x_1$.

## Main declarations

- `FreeGroup.cornerWordTwo`, `FreeGroup.cornerWordTwo_ne_one`,
  `FreeGroup.not_isProperPower_cornerWordTwo`: corner commutator word $x_0^{-1} x_1^{-1} x_0 x_1$.
- `FreeGroup.expVecTwo`, `FreeGroup.abMatrixTwo`, `FreeGroup.abGLTwoHom`, `FreeGroup.specialAutTwo`,
  `FreeGroup.specialAutTwoToSL`: exponent vector, abelianization homomorphisms, and
  $\mathrm{SAut}(F_2)$.
- `FreeGroup.cpAutA`, `FreeGroup.cpAutB`, `FreeGroup.cpAutC`, `FreeGroup.cpGenA`,
  `FreeGroup.cpGenB`, `FreeGroup.cpGenC`, `FreeGroup.closure_cpGen_eq_top`,
  `FreeGroup.nielsenSwap`: Crisp--Paoluzzi generators and orientation-reversing swap witness.
- `FreeGroup.ker_abGLTwoHom_eq_range_conj`, `FreeGroup.abMatrixTwo_eq_one_iff`,
  `FreeGroup.conj_injective_two`, `FreeGroup.specialAutTwoToSL_surjective`,
  `FreeGroup.exists_conj_cornerWordTwo`, `FreeGroup.centralizer_cornerWordTwo`,
  `FreeGroup.commute_cornerWordTwo_iff`: the five rank-two free-group theorems.
-/

@[expose] public section

namespace FreeGroup

/-! ### 1. Corner Commutator Word and Centralizer -/

section CornerWord

/-- Corner commutator word $c_0 = x_0^{-1} x_1^{-1} x_0 x_1$ in `FreeGroup (Fin 2)`. -/
def cornerWordTwo : FreeGroup (Fin 2) := (of 0)⁻¹ * (of 1)⁻¹ * of 0 * of 1

/-- Definitional expansion of `FreeGroup.cornerWordTwo`. -/
theorem cornerWordTwo_def : cornerWordTwo = (of 0)⁻¹ * (of 1)⁻¹ * of 0 * of 1 := rfl

/-- `FreeGroup.cornerWordTwo` is not a proper power in `FreeGroup (Fin 2)`. -/
theorem not_isProperPower_cornerWordTwo : ¬ TauCeti.IsProperPower cornerWordTwo := by
  rw [TauCeti.isProperPower_iff]
  rintro ⟨y, n, hn, hyn⟩
  have hcw : cornerWordTwo = FreeGroup.mk [(0, false), (1, false), (0, true), (1, true)] := by
    simp [cornerWordTwo_def, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]
  have hcw_word :
      FreeGroup.toWord cornerWordTwo = [(0, false), (1, false), (0, true), (1, true)] := by
    rw [hcw, FreeGroup.toWord_mk]; rfl
  have hcw_norm : FreeGroup.norm cornerWordTwo = 4 := by
    change (FreeGroup.toWord cornerWordTwo).length = 4
    rw [hcw_word]; rfl
  have hy1 : y ≠ 1 := by
    rintro rfl
    have h1 : FreeGroup.toWord cornerWordTwo = [] := by rw [hyn, one_pow]; rfl
    rw [hcw_word] at h1
    simp at h1
  have hrpos : 0 < (FreeGroup.reduceCyclically (FreeGroup.toWord y)).length :=
    FreeGroup.length_reduceCyclically_toWord_pos_iff.mpr hy1
  have hpow : 4 = 2 * (FreeGroup.reduceCyclically.conjugator (FreeGroup.toWord y)).length +
      n * (FreeGroup.reduceCyclically (FreeGroup.toWord y)).length := by
    rw [← hcw_norm, hyn, FreeGroup.norm_pow_eq y (by omega)]
  have hylen : (FreeGroup.toWord y).length ≤ 3 := by
    have h2 := FreeGroup.two_mul_length_conjugator_add_length_reduceCyclically (FreeGroup.toWord y)
    have : 2 * (FreeGroup.reduceCyclically (FreeGroup.toWord y)).length ≤
        n * (FreeGroup.reduceCyclically (FreeGroup.toWord y)).length :=
      Nat.mul_le_mul_right _ hn
    omega
  have hhom : ∀ (f : FreeGroup (Fin 2) →* Multiplicative ℤ),
      f cornerWordTwo = 1 → Multiplicative.toAdd (f y) = 0 := by
    intro f hfc
    have hfn : f (y ^ n) = 1 := hyn ▸ hfc
    rw [map_pow] at hfn
    have hmul : (n : ℤ) * Multiplicative.toAdd (f y) = 0 := by
      have := congrArg Multiplicative.toAdd hfn
      simpa [toAdd_pow] using this
    exact (mul_eq_zero.mp hmul).resolve_left (by omega)
  have htot : Multiplicative.toAdd
      (lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) y) = 0 :=
    hhom _ (by simp [cornerWordTwo_def])
  have hexp0 : Multiplicative.toAdd
      (lift (fun j : Fin 2 ↦ if j = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) y) = 0 :=
    hhom _ (by simp [cornerWordTwo_def])
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ ↦ by
    cases x with
    | zero => exact Or.inl rfl
    | succ x =>
      cases x with
      | zero => exact Or.inr rfl
      | succ _ => omega
  have hmk : FreeGroup.mk (FreeGroup.toWord y) = y := FreeGroup.mk_toWord
  rcases hword : FreeGroup.toWord y with _ | ⟨⟨a, sa⟩, _ | ⟨⟨b, sb⟩, _ | ⟨⟨c, sc⟩, _ | _⟩⟩⟩
  · exact hy1 (by rw [← hmk, hword]; rfl)
  · rw [← hmk, hword] at htot
    cases sa <;> simp [FreeGroup.lift_mk] at htot
  · have hyeq : y = FreeGroup.mk [(a, sa), (b, sb)] := by rw [← hmk, hword]
    rw [hyeq] at htot hexp0
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;>
      cases sa <;> cases sb <;>
      simp [FreeGroup.lift_mk] at htot hexp0 <;>
      exact hy1 (by rw [hyeq, ← FreeGroup.toWord_inj, FreeGroup.toWord_mk]; rfl)
  · rw [← hmk, hword] at htot
    cases sa <;> cases sb <;> cases sc <;> simp [FreeGroup.lift_mk] at htot
  · simp [hword] at hylen; omega

/-- The corner commutator word $c_0$ in `FreeGroup (Fin 2)` is nontrivial. -/
theorem cornerWordTwo_ne_one : cornerWordTwo ≠ 1 :=
  TauCeti.ne_one_of_not_isProperPower not_isProperPower_cornerWordTwo

/-- The centralizer of `FreeGroup.cornerWordTwo` in `FreeGroup (Fin 2)` is generated by $c_0$. -/
theorem centralizer_cornerWordTwo : Subgroup.centralizer ({cornerWordTwo} : Set (FreeGroup (Fin 2)))
    = Subgroup.zpowers cornerWordTwo :=
  IsFreeGroup.centralizer_singleton_eq_zpowers_self not_isProperPower_cornerWordTwo

/-- $g \in F_2$ commutes with `FreeGroup.cornerWordTwo` iff $g \in \langle c_0 \rangle$. -/
theorem commute_cornerWordTwo_iff {g : FreeGroup (Fin 2)} :
    Commute g cornerWordTwo ↔ g ∈ Subgroup.zpowers cornerWordTwo := by
  rw [← centralizer_cornerWordTwo, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]

/-- Inner conjugation `MulAut.conj : FreeGroup (Fin 2) →* MulAut (FreeGroup (Fin 2))` is
injective. -/
theorem conj_injective_two :
    Function.Injective (MulAut.conj : FreeGroup (Fin 2) →* MulAut (FreeGroup (Fin 2))) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hker : (MulAut.conj : FreeGroup (Fin 2) →* MulAut (FreeGroup (Fin 2))).ker =
      Subgroup.center (FreeGroup (Fin 2)) := by
    ext g; rw [MonoidHom.mem_ker, MulEquiv.ext_iff, Subgroup.mem_center_iff]
    exact forall_congr' fun x ↦ by
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]
  exact hker ▸ FreeGroup.center_eq_bot_of_nontrivial

end CornerWord

/-! ### 2. Exponent Vector, Abelianization Matrix, and Special Automorphisms -/

section Abelianization

/-- Signed exponent sum $e_i(w) \in \mathbb{Z}$ of generator $i$ in $w \in F_2$. -/
def expVecTwo (w : FreeGroup (Fin 2)) (i : Fin 2) : ℤ :=
  Multiplicative.toAdd (lift (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w)

/-- Definitional formula for `FreeGroup.expVecTwo`. -/
theorem expVecTwo_def (w : FreeGroup (Fin 2)) (i : Fin 2) : expVecTwo w i =
    Multiplicative.toAdd (lift (fun j ↦ if j = i then .ofAdd 1 else 1) w) := rfl

/-- Coordinate evaluation of `FreeGroup.expVecTwo` on the identity word $1 \in F_2$. -/
@[simp, grind =] theorem expVecTwo_one_apply (i : Fin 2) : expVecTwo 1 i = 0 := by simp [expVecTwo]

/-- The exponent vector of the identity word $1 \in F_2$ is zero. -/
@[simp, grind =] theorem expVecTwo_one : expVecTwo 1 = 0 := funext expVecTwo_one_apply

/-- Coordinate additivity of `FreeGroup.expVecTwo` on products in $F_2$. -/
@[simp, grind =] theorem expVecTwo_mul_apply (u v : FreeGroup (Fin 2)) (i : Fin 2) :
    expVecTwo (u * v) i = expVecTwo u i + expVecTwo v i := by simp [expVecTwo, toAdd_mul]

/-- Additivity of `FreeGroup.expVecTwo` on products in $F_2$. -/
@[simp, grind =] theorem expVecTwo_mul (u v : FreeGroup (Fin 2)) :
    expVecTwo (u * v) = expVecTwo u + expVecTwo v := funext (expVecTwo_mul_apply u v)

/-- Coordinate negation of `FreeGroup.expVecTwo` on inverses in $F_2$. -/
@[simp, grind =] theorem expVecTwo_inv_apply (w : FreeGroup (Fin 2)) (i : Fin 2) :
    expVecTwo w⁻¹ i = -expVecTwo w i := by simp [expVecTwo, toAdd_inv]

/-- Negation of `FreeGroup.expVecTwo` on inverses in $F_2$. -/
@[simp, grind =] theorem expVecTwo_inv (w : FreeGroup (Fin 2)) :
    expVecTwo w⁻¹ = -expVecTwo w := funext (expVecTwo_inv_apply w)

/-- Coordinate scaling of `FreeGroup.expVecTwo` on natural powers in $F_2$. -/
@[simp, grind =] theorem expVecTwo_pow_apply (w : FreeGroup (Fin 2)) (n : ℕ) (i : Fin 2) :
    expVecTwo (w ^ n) i = n * expVecTwo w i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, expVecTwo_mul_apply, ih]; push_cast; ring

/-- Coordinate scaling of `FreeGroup.expVecTwo` on integer powers in $F_2$. -/
@[simp, grind =] theorem expVecTwo_zpow_apply (w : FreeGroup (Fin 2)) (n : ℤ) (i : Fin 2) :
    expVecTwo (w ^ n) i = n * expVecTwo w i := by
  cases n with
  | ofNat _ => simp
  | negSucc _ =>
    rw [zpow_negSucc, expVecTwo_inv_apply, expVecTwo_pow_apply, Int.negSucc_eq]; push_cast; ring

/-- Scalar multiplication of `FreeGroup.expVecTwo` on integer powers in $F_2$. -/
@[simp, grind =] theorem expVecTwo_zpow (w : FreeGroup (Fin 2)) (n : ℤ) :
    expVecTwo (w ^ n) = n • expVecTwo w := funext fun i ↦ expVecTwo_zpow_apply w n i

/-- Coordinate evaluation of `FreeGroup.expVecTwo` on a free generator `FreeGroup.of j`. -/
@[simp, grind =] theorem expVecTwo_of_apply (j i : Fin 2) :
    expVecTwo (of j) i = if j = i then 1 else 0 := by by_cases h : j = i <;> simp [expVecTwo, h]

/-- The exponent vector of a free generator `FreeGroup.of j` is the standard basis vector. -/
@[simp, grind =] theorem expVecTwo_of (j : Fin 2) : expVecTwo (of j) = Pi.single j 1 := by
  ext i; fin_cases j <;> fin_cases i <;> simp

/-- Every coordinate of `FreeGroup.expVecTwo cornerWordTwo` vanishes. -/
@[simp, grind =] theorem expVecTwo_cornerWordTwo_apply (i : Fin 2) :
    expVecTwo cornerWordTwo i = 0 := by rw [cornerWordTwo_def]; simp

/-- The exponent vector of `FreeGroup.cornerWordTwo` is zero. -/
@[simp, grind =] theorem expVecTwo_cornerWordTwo :
    expVecTwo cornerWordTwo = 0 := funext expVecTwo_cornerWordTwo_apply

/-- Coordinate conjugation invariance of `FreeGroup.expVecTwo`. -/
@[grind =] theorem expVecTwo_conj_apply (u w : FreeGroup (Fin 2)) (i : Fin 2) :
    expVecTwo (u * w * u⁻¹) i = expVecTwo w i := by simp

/-- Conjugation invariance of `FreeGroup.expVecTwo`. -/
@[grind =] theorem expVecTwo_conj (u w : FreeGroup (Fin 2)) :
    expVecTwo (u * w * u⁻¹) = expVecTwo w := funext (expVecTwo_conj_apply u w)

/-- Abelianization matrix $\mathrm{ab}(\psi) \in \mathrm{Mat}_2(\mathbb{Z})$ of $\psi \in
\mathrm{Aut}(F_2)$, with $(i, j)$-entry $e_i(\psi(x_j))$. -/
def abMatrixTwo (ψ : MulAut (FreeGroup (Fin 2))) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j ↦ expVecTwo (ψ (of j)) i

/-- Definitional formula for `FreeGroup.abMatrixTwo`. -/
theorem abMatrixTwo_def (ψ : MulAut (FreeGroup (Fin 2))) :
    abMatrixTwo ψ = fun i j ↦ expVecTwo (ψ (of j)) i := rfl

/-- Entry evaluation of `FreeGroup.abMatrixTwo`. -/
@[simp, grind =] theorem abMatrixTwo_apply (ψ : MulAut (FreeGroup (Fin 2))) (i j : Fin 2) :
    abMatrixTwo ψ i j = expVecTwo (ψ (of j)) i := rfl

/-- Equivariance $\mathbf{e}(\psi(w)) = \mathrm{ab}(\psi)\, \mathbf{e}(w)$ of `expVecTwo`. -/
theorem expVecTwo_aut_apply (ψ : MulAut (FreeGroup (Fin 2))) (w : FreeGroup (Fin 2)) :
    expVecTwo (ψ w) = (abMatrixTwo ψ).mulVec (expVecTwo w) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, abMatrixTwo_apply]
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => fin_cases j <;> simp
  | inv_of j ih => rw [_root_.map_inv, expVecTwo_inv_apply, ih]; simp; ring
  | mul u v ihu ihv => rw [_root_.map_mul, expVecTwo_mul_apply, ihu, ihv]; simp; ring

/-- The abelianization matrix of the identity automorphism is the identity matrix. -/
@[simp, grind =] theorem abMatrixTwo_one : abMatrixTwo 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity of `FreeGroup.abMatrixTwo` on compositions of automorphisms. -/
@[simp, grind =] theorem abMatrixTwo_mul (φ ψ : MulAut (FreeGroup (Fin 2))) :
    abMatrixTwo (φ * ψ) = abMatrixTwo φ * abMatrixTwo ψ := by
  ext i j; rw [abMatrixTwo_apply, MulAut.mul_apply, congrFun (expVecTwo_aut_apply φ (ψ (of j))) i]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every inner automorphism `MulAut.conj u` has trivial abelianization matrix. -/
@[simp, grind =] theorem abMatrixTwo_conj (u : FreeGroup (Fin 2)) :
    abMatrixTwo (MulAut.conj u) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MulAut.conj_apply]

/-- Abelianization homomorphism $\mathrm{ab} : \mathrm{Aut}(F_2) \to \mathrm{GL}_2(\mathbb{Z})$. -/
def abGLTwoHom : MulAut (FreeGroup (Fin 2)) →* Matrix.GeneralLinearGroup (Fin 2) ℤ where
  toFun ψ := ⟨abMatrixTwo ψ, abMatrixTwo ψ⁻¹,
    by rw [← abMatrixTwo_mul, mul_inv_cancel, abMatrixTwo_one],
    by rw [← abMatrixTwo_mul, inv_mul_cancel, abMatrixTwo_one]⟩
  map_one' := Units.ext abMatrixTwo_one
  map_mul' φ ψ := Units.ext (abMatrixTwo_mul φ ψ)

/-- Underlying $2 \times 2$ integer matrix of `FreeGroup.abGLTwoHom ψ`. -/
@[simp, grind =] theorem coe_abGLTwoHom (ψ : MulAut (FreeGroup (Fin 2))) :
    (abGLTwoHom ψ : Matrix (Fin 2) (Fin 2) ℤ) = abMatrixTwo ψ := rfl

/-- Subgroup $\mathrm{SAut}(F_2) = \{\varphi \in \mathrm{Aut}(F_2) \mid \det(\mathrm{ab}(\varphi))
= 1\}$ of orientation-preserving automorphisms of `FreeGroup (Fin 2)`. -/
def specialAutTwo : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  (Matrix.GeneralLinearGroup.det.comp abGLTwoHom).ker

/-- Definitional carrier formula for `FreeGroup.specialAutTwo`. -/
theorem specialAutTwo_def : (specialAutTwo : Set (MulAut (FreeGroup (Fin 2)))) =
    ((Matrix.GeneralLinearGroup.det.comp abGLTwoHom).ker : Set (MulAut (FreeGroup (Fin 2)))) := rfl

/-- Membership criterion in `FreeGroup.specialAutTwo`: $\det(\mathrm{ab}(\varphi)) = 1$. -/
@[simp, grind =] theorem mem_specialAutTwo_iff {φ : MulAut (FreeGroup (Fin 2))} :
    φ ∈ specialAutTwo ↔ (abMatrixTwo φ).det = 1 := by
  rw [specialAutTwo, MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff]; rfl

/-- Every inner automorphism `MulAut.conj u` belongs to `FreeGroup.specialAutTwo`. -/
theorem conj_mem_specialAutTwo (u : FreeGroup (Fin 2)) : MulAut.conj u ∈ specialAutTwo := by simp

/-- Restricted abelianization homomorphism $\mathrm{ab}_+ : \mathrm{SAut}(F_2) \to
\mathrm{SL}_2(\mathbb{Z})$. -/
def specialAutTwoToSL : specialAutTwo →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun φ := ⟨abMatrixTwo φ.val, mem_specialAutTwo_iff.mp φ.property⟩
  map_one' := Subtype.ext abMatrixTwo_one
  map_mul' φ ψ := Subtype.ext (abMatrixTwo_mul φ.val ψ.val)

/-- Definitional formula for `FreeGroup.specialAutTwoToSL`. -/
theorem specialAutTwoToSL_def (φ : specialAutTwo) :
    specialAutTwoToSL φ = ⟨abMatrixTwo φ.val, mem_specialAutTwo_iff.mp φ.property⟩ := rfl

/-- Underlying $2 \times 2$ integer matrix of `FreeGroup.specialAutTwoToSL φ`. -/
@[simp, grind =] theorem coe_specialAutTwoToSL (φ : specialAutTwo) :
    (specialAutTwoToSL φ : Matrix (Fin 2) (Fin 2) ℤ) = abMatrixTwo φ.val := rfl

end Abelianization

/-! ### 3. Crisp--Paoluzzi Generators and Orientation-Reversing Swap Witness -/

section CrispPaoluzziDefs

private lemma mulAut_ext_of {Φ Ψ : MulAut (FreeGroup (Fin 2))}
    (h0 : Φ (of 0) = Ψ (of 0)) (h1 : Φ (of 1) = Ψ (of 1)) : Φ = Ψ := by
  refine MulEquiv.toMonoidHom_injective (ext_hom _ _ fun i ↦ ?_); fin_cases i; exacts [h0, h1]

/-- Crisp--Paoluzzi automorphism $a : (x_0, x_1) \mapsto (x_0 x_1, x_1)$ on `FreeGroup (Fin 2)`. -/
def cpAutA : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0 * of 1, of 1]) (lift ![of 0 * (of 1)⁻¹, of 1])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp [mul_assoc])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp [mul_assoc])

/-- Crisp--Paoluzzi automorphism $b : (x_0, x_1) \mapsto (x_0, x_1 x_0^{-1})$ on $F_2$. -/
def cpAutB : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0, of 1 * (of 0)⁻¹]) (lift ![of 0, of 1 * of 0])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp [mul_assoc])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp [mul_assoc])

/-- Crisp--Paoluzzi automorphism $c : (x_0, x_1) \mapsto (x_1 x_0, x_1)$ on `FreeGroup (Fin 2)`. -/
def cpAutC : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 1 * of 0, of 1]) (lift ![(of 1)⁻¹ * of 0, of 1])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp) (ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

/-- Orientation-reversing Nielsen swap $(x_0, x_1) \mapsto (x_1, x_0)$ on `FreeGroup (Fin 2)`. -/
def nielsenSwap : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 1, of 0]) (lift ![of 1, of 0])
    (ext_hom _ _ fun i ↦ by fin_cases i <;> simp) (ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutA`. -/
@[simp, grind =] theorem cpAutA_of_zero : cpAutA (of 0) = of 0 * of 1 := by simp [cpAutA]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutA`. -/
@[simp, grind =] theorem cpAutA_of_one : cpAutA (of 1) = of 1 := by simp [cpAutA]

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutA.symm`. -/
@[simp, grind =] theorem cpAutA_symm_of_zero :
    cpAutA.symm (of 0) = of 0 * (of 1)⁻¹ := by simp [cpAutA]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutA.symm`. -/
@[simp, grind =] theorem cpAutA_symm_of_one : cpAutA.symm (of 1) = of 1 := by simp [cpAutA]

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutB`. -/
@[simp, grind =] theorem cpAutB_of_zero : cpAutB (of 0) = of 0 := by simp [cpAutB]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutB`. -/
@[simp, grind =] theorem cpAutB_of_one : cpAutB (of 1) = of 1 * (of 0)⁻¹ := by simp [cpAutB]

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutB.symm`. -/
@[simp, grind =] theorem cpAutB_symm_of_zero : cpAutB.symm (of 0) = of 0 := by simp [cpAutB]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutB.symm`. -/
@[simp, grind =] theorem cpAutB_symm_of_one : cpAutB.symm (of 1) = of 1 * of 0 := by simp [cpAutB]

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutC`. -/
@[simp, grind =] theorem cpAutC_of_zero : cpAutC (of 0) = of 1 * of 0 := by simp [cpAutC]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutC`. -/
@[simp, grind =] theorem cpAutC_of_one : cpAutC (of 1) = of 1 := by simp [cpAutC]

/-- Image of `FreeGroup.of 0` under `FreeGroup.cpAutC.symm`. -/
@[simp, grind =] theorem cpAutC_symm_of_zero :
    cpAutC.symm (of 0) = (of 1)⁻¹ * of 0 := by simp [cpAutC]

/-- Image of `FreeGroup.of 1` under `FreeGroup.cpAutC.symm`. -/
@[simp, grind =] theorem cpAutC_symm_of_one : cpAutC.symm (of 1) = of 1 := by simp [cpAutC]

/-- Image of `FreeGroup.of 0` under `FreeGroup.nielsenSwap`. -/
@[simp, grind =] theorem nielsenSwap_of_zero : nielsenSwap (of 0) = of 1 := by simp [nielsenSwap]

/-- Image of `FreeGroup.of 1` under `FreeGroup.nielsenSwap`. -/
@[simp, grind =] theorem nielsenSwap_of_one : nielsenSwap (of 1) = of 0 := by simp [nielsenSwap]

/-- `FreeGroup.nielsenSwap` is its own inverse. -/
@[simp, grind =] theorem nielsenSwap_symm : nielsenSwap.symm = nielsenSwap := rfl

/-- Abelianization matrix of `FreeGroup.cpAutA`. -/
@[simp, grind =] theorem abMatrixTwo_cpAutA : abMatrixTwo cpAutA = Matrix.of ![![1, 0], ![1, 1]] :=
  by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Abelianization matrix of `FreeGroup.cpAutB`. -/
@[simp, grind =] theorem abMatrixTwo_cpAutB : abMatrixTwo cpAutB = Matrix.of ![![1, -1], ![0, 1]] :=
  by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Abelianization matrix of `FreeGroup.cpAutC`. -/
@[simp, grind =] theorem abMatrixTwo_cpAutC : abMatrixTwo cpAutC = Matrix.of ![![1, 0], ![1, 1]] :=
  by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Abelianization matrix of `FreeGroup.nielsenSwap`. -/
@[simp, grind =] theorem abMatrixTwo_nielsenSwap :
    abMatrixTwo nielsenSwap = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `FreeGroup.cpAutA` belongs to `FreeGroup.specialAutTwo`. -/
theorem cpAutA_mem_specialAutTwo : cpAutA ∈ specialAutTwo := by simp [Matrix.det_fin_two_of]

/-- `FreeGroup.cpAutB` belongs to `FreeGroup.specialAutTwo`. -/
theorem cpAutB_mem_specialAutTwo : cpAutB ∈ specialAutTwo := by simp [Matrix.det_fin_two_of]

/-- `FreeGroup.cpAutC` belongs to `FreeGroup.specialAutTwo`. -/
theorem cpAutC_mem_specialAutTwo : cpAutC ∈ specialAutTwo := by simp [Matrix.det_fin_two_of]

/-- Crisp--Paoluzzi generator $a$ as an element of `FreeGroup.specialAutTwo`. -/
def cpGenA : specialAutTwo := ⟨cpAutA, cpAutA_mem_specialAutTwo⟩

/-- Crisp--Paoluzzi generator $b$ as an element of `FreeGroup.specialAutTwo`. -/
def cpGenB : specialAutTwo := ⟨cpAutB, cpAutB_mem_specialAutTwo⟩

/-- Crisp--Paoluzzi generator $c$ as an element of `FreeGroup.specialAutTwo`. -/
def cpGenC : specialAutTwo := ⟨cpAutC, cpAutC_mem_specialAutTwo⟩

/-- Underlying automorphism of `FreeGroup.cpGenA`. -/
@[simp, grind =] theorem coe_cpGenA : (cpGenA : MulAut (FreeGroup (Fin 2))) = cpAutA := rfl

/-- Underlying automorphism of `FreeGroup.cpGenB`. -/
@[simp, grind =] theorem coe_cpGenB : (cpGenB : MulAut (FreeGroup (Fin 2))) = cpAutB := rfl

/-- Underlying automorphism of `FreeGroup.cpGenC`. -/
@[simp, grind =] theorem coe_cpGenC : (cpGenC : MulAut (FreeGroup (Fin 2))) = cpAutC := rfl

/-- The generator swap `FreeGroup.nielsenSwap` has abelianization determinant $-1$. -/
@[grind =] theorem det_abMatrixTwo_nielsenSwap : (abMatrixTwo nielsenSwap).det = -1 := by
  simp [Matrix.det_fin_two_of]

/-- Non-vacuity witness: `FreeGroup.nielsenSwap` does not belong to `FreeGroup.specialAutTwo`. -/
theorem nielsenSwap_notMem_specialAutTwo : nielsenSwap ∉ specialAutTwo := by
  rw [mem_specialAutTwo_iff, det_abMatrixTwo_nielsenSwap]; decide

/-- `FreeGroup.nielsenSwap` inverts `FreeGroup.cornerWordTwo`. -/
@[simp, grind =] theorem nielsenSwap_cornerWordTwo : nielsenSwap cornerWordTwo = cornerWordTwo⁻¹ :=
  by rw [cornerWordTwo_def]; simp; group

/-- Surjectivity of `FreeGroup.specialAutTwoToSL : specialAutTwo →* SL(2, ℤ)`. -/
theorem specialAutTwoToSL_surjective : Function.Surjective specialAutTwoToSL := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro M (rfl | hT)
  · refine ⟨cpGenB * cpGenA * cpGenB, Subtype.ext ?_⟩
    change abMatrixTwo (cpAutB * cpAutA * cpAutB) = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)
    rw [abMatrixTwo_mul, abMatrixTwo_mul, abMatrixTwo_cpAutB, abMatrixTwo_cpAutA,
      ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Set.mem_singleton_iff] at hT; subst hT
    refine ⟨cpGenB⁻¹, (_root_.map_inv specialAutTwoToSL cpGenB).trans
      (inv_eq_of_mul_eq_one_right (Subtype.ext ?_))⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, coe_specialAutTwoToSL,
      coe_cpGenB, abMatrixTwo_cpAutB, ModularGroup.coe_T]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end CrispPaoluzziDefs

/-! ### 4. Crisp--Paoluzzi Generation of `specialAutTwo` and Commutator Conjugacy -/

section CrispPaoluzziGeneration

private lemma mk_singleton_eq (s : Fin 2 × Bool) :
    mk [s] = if s.2 then of s.1 else (of s.1)⁻¹ := by rcases s with ⟨_, _ | _⟩ <;> rfl

private lemma fst_eq_iff_eq_or_eq_bar (u v : Fin 2 × Bool) :
    u.1 = v.1 ↔ u = v ∨ u = (v.1, !v.2) := by
  rcases u with ⟨ui, ub⟩; rcases v with ⟨vi, vb⟩
  exact ⟨fun h ↦ by dsimp only at h; subst h; cases ub <;> cases vb <;> simp,
    fun h ↦ by rcases h with h | h <;> exact (congrArg Prod.fst h : ui = vi)⟩

private abbrev cancelLen (u v : FreeGroup (Fin 2)) : ℕ :=
  List.commonPrefixLength (invRev u.toWord) v.toWord

private abbrev cancelPrefix (u v : FreeGroup (Fin 2)) : List (Fin 2 × Bool) :=
  v.toWord.take (cancelLen u v)

private lemma two_mul_cancelLen_add_norm_mul (u v : FreeGroup (Fin 2)) :
    2 * cancelLen u v + (u * v).norm = u.norm + v.norm := by
  have h := norm_inv_mul_add_two_mul_commonPrefixLength u⁻¹ v
  rw [inv_inv, toWord_inv, norm_inv_eq] at h; dsimp only [cancelLen]; omega

private lemma cancelLen_le_left (u v : FreeGroup (Fin 2)) : cancelLen u v ≤ u.norm := by
  simpa [norm] using List.commonPrefixLength_le_length_left (invRev u.toWord) v.toWord

private lemma cancelLen_le_right (u v : FreeGroup (Fin 2)) : cancelLen u v ≤ v.norm :=
  List.commonPrefixLength_le_length_right (invRev u.toWord) v.toWord

private lemma two_mul_cancelLen_lt_self {u : FreeGroup (Fin 2)} (hu : u ≠ 1) :
    2 * cancelLen u u < u.norm := by
  have hsum := two_mul_cancelLen_add_norm_mul u u; rw [← pow_two] at hsum
  have h1 := norm_pow_eq u (by decide : 0 < 1); rw [pow_one] at h1
  have := norm_pow_eq u (by decide : 0 < 2)
  have := length_reduceCyclically_toWord_pos_iff.mpr hu; omega

private lemma toWord_eq_cancelPrefix_append_drop (u v : FreeGroup (Fin 2)) :
    v.toWord = cancelPrefix u v ++ v.toWord.drop (cancelLen u v) := (List.take_append_drop _ _).symm

private lemma toWord_eq_take_append_invRev_cancelPrefix (u v : FreeGroup (Fin 2)) :
    u.toWord = u.toWord.take (u.norm - cancelLen u v) ++ invRev (cancelPrefix u v) := by
  set c := cancelLen u v; have hc_le := cancelLen_le_left u v
  have hsplit := (List.take_append_drop (u.norm - c) u.toWord).symm
  have hir_len : (invRev (u.toWord.drop (u.norm - c))).length = c := by
    rw [invRev_length, List.length_drop, show u.toWord.length = u.norm from rfl]; omega
  have htake_ir : (invRev u.toWord).take c = invRev (u.toWord.drop (u.norm - c)) := by
    conv_lhs => rw [hsplit, invRev_append]
    exact List.take_left' hir_len
  rwa [invRev_invRev.symm.trans (congrArg invRev (htake_ir.symm.trans
    (List.take_commonPrefixLength_eq (invRev u.toWord) v.toWord)))] at hsplit

private lemma toWord_mul_eq_take_append_drop (u v : FreeGroup (Fin 2)) :
    (u * v).toWord = u.toWord.take (u.norm - cancelLen u v) ++ v.toWord.drop (cancelLen u v) := by
  set c := cancelLen u v; set C := cancelPrefix u v
  set P := u.toWord.take (u.norm - c); set Q := v.toWord.drop c
  have hu : mk P * (mk C)⁻¹ = u := by
    rw [inv_mk, mul_mk, ← toWord_eq_take_append_invRev_cancelPrefix u v, mk_toWord]
  have hv : mk C * mk Q = v := by rw [mul_mk, ← toWord_eq_cancelPrefix_append_drop u v, mk_toWord]
  have hred_eq : reduce (P ++ Q) = (u * v).toWord := by
    rw [← toWord_mk, show mk (P ++ Q) = (mk P * (mk C)⁻¹) * (mk C * mk Q) by rw [← mul_mk]; group,
      hu, hv]
  have hlen : (reduce (P ++ Q)).length = (P ++ Q).length := by
    have := two_mul_cancelLen_add_norm_mul u v
    have := cancelLen_le_left u v; have := cancelLen_le_right u v
    rw [hred_eq, show (u * v).toWord.length = (u * v).norm from rfl, List.length_append]
    simp only [P, Q, List.length_take, List.length_drop, show u.toWord.length = u.norm from rfl,
      show v.toWord.length = v.norm from rfl]; omega
  exact hred_eq.symm.trans (reduce.red.sublist.eq_of_length hlen)

private lemma cancelPrefix_eq_invRev_drop {w₁ w₂ w₃ : FreeGroup (Fin 2)} {k : ℕ}
    (hk₁ : cancelLen w₁ w₂ = k) (hrem : w₂.norm - cancelLen w₂ w₃ = k) :
    cancelPrefix w₂ w₃ = invRev (w₂.toWord.drop k) := by
  have hw₂_split : w₂.toWord = cancelPrefix w₁ w₂ ++ w₂.toWord.drop k := by
    have hs := toWord_eq_cancelPrefix_append_drop w₁ w₂; rwa [hk₁] at hs
  have hs := toWord_eq_take_append_invRev_cancelPrefix w₂ w₃
  rw [hrem, hw₂_split,
    List.take_left' (hk₁ ▸ List.length_take_of_le (cancelLen_le_right w₁ w₂))] at hs
  exact invRev_invRev.symm.trans (congrArg invRev (List.append_cancel_left hs).symm)

private lemma sq_norm_lt_of_half_cancel {w₁ w₂ : FreeGroup (Fin 2)} {k : ℕ}
    (hw₂ : w₂ ≠ 1) (hk₁ : cancelLen w₁ w₂ = k) (hk₂ : cancelLen w₂ w₁ = k)
    (hw₂_norm : 2 * k = w₂.norm) (hw₁_ge : 2 * k ≤ w₁.norm) :
    (w₁ * w₂).norm = w₁.norm ∧ ((w₁ * w₂) * (w₁ * w₂)).norm < (w₁ * w₁).norm := by
  set U := cancelPrefix w₁ w₂; set V := w₂.toWord.drop k
  have hU_len : U.length = k := hk₁ ▸ List.length_take_of_le (cancelLen_le_right w₁ w₂)
  have hirV_len : (invRev V).length = k := by
    rw [invRev_length, List.length_drop, show w₂.toWord.length = w₂.norm from rfl]; omega
  have hw₂_split : w₂.toWord = U ++ V := by
    have hs := toWord_eq_cancelPrefix_append_drop w₁ w₂; rwa [hk₁] at hs
  have hU_ne_irV : U ≠ invRev V := fun heq ↦ hw₂ (by
    rw [← mk_toWord (x := w₂), hw₂_split, heq, ← mul_mk, ← inv_mk]; group)
  have hnorm_prod : (w₁ * w₂).norm = w₁.norm := by
    have := two_mul_cancelLen_add_norm_mul w₁ w₂; omega
  have hw₁_take : w₁.toWord.take k = invRev V := by
    have hs := toWord_eq_cancelPrefix_append_drop w₂ w₁
    rw [cancelPrefix_eq_invRev_drop hk₁ (by omega), hk₂] at hs; rw [hs, List.take_left' hirV_len]
  have hir_w₁_take : (invRev w₁.toWord).take k = U := by
    conv_lhs => rw [toWord_eq_take_append_invRev_cancelPrefix w₁ w₂, invRev_append, invRev_invRev]
    exact List.take_left' hU_len
  have hc_w₁_lt : cancelLen w₁ w₁ < k := by
    by_contra hge; push Not at hge; obtain ⟨_, _, htk⟩ := List.le_commonPrefixLength_iff.mp hge
    exact hU_ne_irV ((hir_w₁_take.symm.trans htk).trans hw₁_take)
  have hprod_tw : (w₁ * w₂).toWord = w₁.toWord.take (w₁.norm - k) ++ V := by
    have hm := toWord_mul_eq_take_append_drop w₁ w₂; rwa [hk₁] at hm
  have hc_prod_ge : k ≤ cancelLen (w₁ * w₂) (w₁ * w₂) := List.le_commonPrefixLength_iff.mpr
    ⟨by rw [invRev_length, show (w₁ * w₂).toWord.length = (w₁ * w₂).norm from rfl]; omega,
     by rw [show (w₁ * w₂).toWord.length = (w₁ * w₂).norm from rfl]; omega,
     by rw [hprod_tw, invRev_append, List.take_left' hirV_len, List.take_append_of_le_length
          (by rw [List.length_take, show w₁.toWord.length = w₁.norm from rfl]; omega),
          List.take_take, Nat.min_eq_left (by omega), hw₁_take]⟩
  have := two_mul_cancelLen_add_norm_mul w₁ w₁
  have := two_mul_cancelLen_add_norm_mul (w₁ * w₂) (w₁ * w₂)
  exact ⟨hnorm_prod, by omega⟩

private def stepElem (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  if s.2 then φ (of s.1) else (φ (of s.1))⁻¹

private lemma norm_stepElem (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) :
    (stepElem φ s).norm = (φ (of s.1)).norm := by dsimp only [stepElem]; cases s.2 <;> simp

private lemma norm_sq_stepElem (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) :
    (stepElem φ s * stepElem φ s).norm = (φ (of s.1) * φ (of s.1)).norm := by
  rcases s with ⟨i, _ | _⟩
  · change ((φ (of i))⁻¹ * (φ (of i))⁻¹).norm = _; rw [← mul_inv_rev, norm_inv_eq]
  · rfl

private lemma stepElem_ne_one (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) :
    stepElem φ s ≠ 1 := fun h ↦ one_ne_of s.1 (φ.injective ((_root_.map_one φ).trans
      (norm_eq_zero.mp ((norm_stepElem φ s).symm.trans (congrArg norm h))).symm))

private lemma norm_stepElem_pos (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) :
    1 ≤ (stepElem φ s).norm := Nat.pos_of_ne_zero fun h ↦ stepElem_ne_one φ s (norm_eq_zero.mp h)

private def autTotalNorm (φ : MulAut (FreeGroup (Fin 2))) : ℕ :=
  (φ (of 0)).norm + (φ (of 1)).norm

private def autSqNorm (φ : MulAut (FreeGroup (Fin 2))) : ℕ :=
  (φ (of 0) * φ (of 0)).norm + (φ (of 1) * φ (of 1)).norm

private abbrev cpSub : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure {cpAutA, cpAutB, cpAutC}

private lemma cpAutA_mem_cpSub : cpAutA ∈ cpSub := Subgroup.subset_closure (by simp)

private lemma cpAutB_mem_cpSub : cpAutB ∈ cpSub := Subgroup.subset_closure (by simp)

private lemma cpAutC_mem_cpSub : cpAutC ∈ cpSub := Subgroup.subset_closure (by simp)

private def cpRot : MulAut (FreeGroup (Fin 2)) := cpAutA * cpAutB * cpAutC

private lemma cpRot_mem_cpSub : cpRot ∈ cpSub :=
  mul_mem (mul_mem cpAutA_mem_cpSub cpAutB_mem_cpSub) cpAutC_mem_cpSub

private lemma cpRot_of_zero : cpRot (of 0) = of 1 := by
  change cpAutA (cpAutB (cpAutC (of 0))) = of 1; simp

private lemma cpRot_of_one : cpRot (of 1) = (of 0)⁻¹ := by
  change cpAutA (cpAutB (cpAutC (of 1))) = (of 0)⁻¹; simp

private lemma cpRot_symm_of_zero : cpRot.symm (of 0) = (of 1)⁻¹ :=
  cpRot.injective (by simp [cpRot_of_one])

private lemma cpRot_symm_of_one : cpRot.symm (of 1) = of 0 :=
  cpRot.injective (by simp [cpRot_of_zero])

private lemma exists_cpSub_replace_zero_aux (φ : MulAut (FreeGroup (Fin 2))) (b₁ b₂ : Bool) :
    ∃ (η : MulAut (FreeGroup (Fin 2))) (sgn : Bool), η ∈ cpSub ∧
      (φ * η) (of 0) = stepElem φ (0, b₁) * stepElem φ (1, b₂) ∧
      (φ * η) (of 1) = if sgn then φ (of 1) else (φ (of 1))⁻¹ := by
  have hrot2 : cpRot * cpRot ∈ cpSub := mul_mem cpRot_mem_cpSub cpRot_mem_cpSub
  cases b₁ <;> cases b₂
  · exact ⟨cpAutC * (cpRot * cpRot), false, mul_mem cpAutC_mem_cpSub hrot2,
      by simp [MulAut.mul_apply, stepElem, cpRot_of_zero, cpRot_of_one],
      by simp [MulAut.mul_apply, cpRot_of_zero, cpRot_of_one]⟩
  · exact ⟨cpAutC⁻¹ * (cpRot * cpRot), false, mul_mem (inv_mem cpAutC_mem_cpSub) hrot2,
      by simp [MulAut.mul_apply, MulAut.inv_apply, stepElem, cpRot_of_zero, cpRot_of_one],
      by simp [MulAut.mul_apply, MulAut.inv_apply, cpRot_of_zero, cpRot_of_one]⟩
  · exact ⟨cpAutA⁻¹, true, inv_mem cpAutA_mem_cpSub,
      by simp [MulAut.mul_apply, MulAut.inv_apply, stepElem],
      by simp [MulAut.mul_apply, MulAut.inv_apply]⟩
  · exact ⟨cpAutA, true, cpAutA_mem_cpSub,
      by simp [MulAut.mul_apply, stepElem], by simp [MulAut.mul_apply]⟩

private lemma exists_cpSub_replace_first (φ : MulAut (FreeGroup (Fin 2)))
    {i j : Fin 2} (hne : i ≠ j) (b₁ b₂ : Bool) :
    ∃ (η : MulAut (FreeGroup (Fin 2))) (sgn : Bool), η ∈ cpSub ∧
      (φ * η) (of i) = stepElem φ (i, b₁) * stepElem φ (j, b₂) ∧
      (φ * η) (of j) = if sgn then φ (of j) else (φ (of j))⁻¹ := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact (hne rfl).elim
  · exact exists_cpSub_replace_zero_aux φ b₁ b₂
  · obtain ⟨η₀, sgn₀, hη₀, h0, h1⟩ := exists_cpSub_replace_zero_aux (φ * cpRot) b₁ (!b₂)
    refine ⟨cpRot * η₀ * cpRot⁻¹, sgn₀,
      mul_mem (mul_mem cpRot_mem_cpSub hη₀) (inv_mem cpRot_mem_cpSub), ?_, ?_⟩
    · change (φ * cpRot * η₀) (cpRot.symm (of 1)) = _; rw [cpRot_symm_of_one, h0]; congr 1
      · dsimp only [stepElem]; cases b₁ <;> simp [MulAut.mul_apply, cpRot_of_zero]
      · dsimp only [stepElem]; cases b₂ <;> simp [MulAut.mul_apply, cpRot_of_one]
    · change (φ * cpRot * η₀) (cpRot.symm (of 0)) = _; rw [cpRot_symm_of_zero, _root_.map_inv, h1]
      cases sgn₀ <;> simp [MulAut.mul_apply, cpRot_of_one]
  · exact (hne rfl).elim

private lemma norm_le_of_min_cpSub {φ η : MulAut (FreeGroup (Fin 2))} (hη : η ∈ cpSub)
    (hmin : ∀ η ∈ cpSub, autTotalNorm φ ≤ autTotalNorm (φ * η))
    {idx other : Fin 2} (hne : idx ≠ other) {w_new : FreeGroup (Fin 2)} {sgn : Bool}
    (h_idx : (φ * η) (of idx) = w_new)
    (h_other : (φ * η) (of other) = if sgn then φ (of other) else (φ (of other))⁻¹) :
    (φ (of idx)).norm ≤ w_new.norm := by
  have hm := hmin η hη; dsimp only [autTotalNorm] at hm
  have hno : ((φ * η) (of other)).norm = (φ (of other)).norm := by rw [h_other]; cases sgn <;> simp
  rcases Fin.exists_fin_two.mp ⟨idx, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨other, rfl⟩ with rfl | rfl <;>
    first | exact (hne rfl).elim | (rw [h_idx, hno] at hm; omega)

private lemma gen_min_n1 {φ : MulAut (FreeGroup (Fin 2))}
    (hmin : ∀ η ∈ cpSub, autTotalNorm φ ≤ autTotalNorm (φ * η))
    {s₁ s₂ : Fin 2 × Bool} (hne : s₂ ≠ (s₁.1, !s₁.2)) :
    2 * cancelLen (stepElem φ s₁) (stepElem φ s₂) ≤
      min (stepElem φ s₁).norm (stepElem φ s₂).norm := by
  by_cases hfst : s₁.1 = s₂.1
  · rcases (fst_eq_iff_eq_or_eq_bar s₂ s₁).mp hfst.symm with heq | hbar
    · subst s₂; have := two_mul_cancelLen_lt_self (stepElem_ne_one φ s₁); omega
    · exact (hne hbar).elim
  · have hc_eq := two_mul_cancelLen_add_norm_mul (stepElem φ s₁) (stepElem φ s₂)
    obtain ⟨η₁, sgn₁, hη₁, hi₁, hr₁⟩ := exists_cpSub_replace_first φ hfst s₁.2 s₂.2
    obtain ⟨η₂, sgn₂, hη₂, hj₂, hr₂⟩ := exists_cpSub_replace_first φ (Ne.symm hfst) (!s₂.2) (!s₁.2)
    have h1 : (φ (of s₁.1)).norm ≤ (stepElem φ s₁ * stepElem φ s₂).norm :=
      norm_le_of_min_cpSub hη₁ hmin hfst hi₁ hr₁
    have h2 : (φ (of s₂.1)).norm ≤ (stepElem φ (s₂.1, !s₂.2) * stepElem φ (s₁.1, !s₁.2)).norm :=
      norm_le_of_min_cpSub hη₂ hmin (Ne.symm hfst) hj₂ hr₂
    have heq : stepElem φ (s₂.1, !s₂.2) * stepElem φ (s₁.1, !s₁.2) =
        (stepElem φ s₁ * stepElem φ s₂)⁻¹ := by
      rcases s₁ with ⟨i₁, _ | _⟩ <;> rcases s₂ with ⟨i₂, _ | _⟩ <;> simp [stepElem]
    rw [heq, norm_inv_eq] at h2; rw [norm_stepElem, norm_stepElem] at hc_eq ⊢; omega

private lemma gen_min_n2 {φ : MulAut (FreeGroup (Fin 2))}
    (hmin_norm : ∀ η ∈ cpSub, autTotalNorm φ ≤ autTotalNorm (φ * η))
    (hmin_sq : ∀ η ∈ cpSub,
      autTotalNorm (φ * η) = autTotalNorm φ → autSqNorm φ ≤ autSqNorm (φ * η))
    {s₁ s₂ s₃ : Fin 2 × Bool} (hne₁₂ : s₂ ≠ (s₁.1, !s₁.2)) (hne₂₃ : s₃ ≠ (s₂.1, !s₂.2)) :
    cancelLen (stepElem φ s₁) (stepElem φ s₂) +
      cancelLen (stepElem φ s₂) (stepElem φ s₃) < (stepElem φ s₂).norm := by
  by_contra hnot; push Not at hnot
  have hn1_left := gen_min_n1 hmin_norm hne₁₂; have hn1_right := gen_min_n1 hmin_norm hne₂₃
  set w₁ := stepElem φ s₁; set w₂ := stepElem φ s₂; set w₃ := stepElem φ s₃
  set c₁ := cancelLen w₁ w₂; set c₂ := cancelLen w₂ w₃
  have hs₁₂_fst : s₁.1 ≠ s₂.1 := fun h ↦ ((fst_eq_iff_eq_or_eq_bar s₂ s₁).mp h.symm).elim
    (fun heq ↦ by
      subst s₂; have := two_mul_cancelLen_lt_self (stepElem_ne_one φ s₁)
      change 2 * c₁ < w₂.norm at this; omega) hne₁₂
  have hs₂₃_fst : s₂.1 ≠ s₃.1 := fun h ↦ ((fst_eq_iff_eq_or_eq_bar s₃ s₂).mp h.symm).elim
    (fun heq ↦ by
      subst s₃; have := two_mul_cancelLen_lt_self (stepElem_ne_one φ s₂)
      change 2 * c₂ < w₂.norm at this; omega) hne₂₃
  have hs₃₁_fst : s₃.1 = s₁.1 := by
    rcases s₁ with ⟨i₁, _⟩; rcases s₂ with ⟨i₂, _⟩; rcases s₃ with ⟨i₃, _⟩
    dsimp only at hs₁₂_fst hs₂₃_fst ⊢
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> first | rfl | contradiction
  have hc₁_le : 2 * c₁ ≤ w₁.norm ∧ 2 * c₁ ≤ w₂.norm :=
    ⟨le_trans hn1_left (min_le_left _ _), le_trans hn1_left (min_le_right _ _)⟩
  have hc₂_le : 2 * c₂ ≤ w₂.norm := le_trans hn1_right (min_le_left _ _)
  rcases (fst_eq_iff_eq_or_eq_bar s₃ s₁).mp hs₃₁_fst with heq₃₁ | hbar
  · have hw₃_eq : w₃ = w₁ := congrArg (stepElem φ) heq₃₁
    have hc₂_eq : cancelLen w₂ w₁ = c₁ := by
      have hc₂_def : cancelLen w₂ w₃ = c₂ := rfl; rw [← hw₃_eq, hc₂_def]; omega
    obtain ⟨hnorm_prod, hsq_lt⟩ := sq_norm_lt_of_half_cancel (stepElem_ne_one φ s₂) rfl hc₂_eq
      (by change 2 * c₁ = w₂.norm; omega) hc₁_le.1
    obtain ⟨η, sgn, hη, h_i, h_other⟩ := exists_cpSub_replace_first φ hs₁₂_fst s₁.2 s₂.2
    have hno : ((φ * η) (of s₂.1)).norm = (φ (of s₂.1)).norm := by rw [h_other]; cases sgn <;> simp
    have hsqo : ((φ * η) (of s₂.1) * (φ * η) (of s₂.1)).norm =
        (φ (of s₂.1) * φ (of s₂.1)).norm := by rw [h_other]; cases sgn <;> simp [← mul_inv_rev]
    have hni : ((φ * η) (of s₁.1)).norm = (φ (of s₁.1)).norm := by
      rw [h_i, hnorm_prod, norm_stepElem]
    have hsqi : ((φ * η) (of s₁.1) * (φ * η) (of s₁.1)).norm <
        (φ (of s₁.1) * φ (of s₁.1)).norm := by rw [h_i, ← norm_sq_stepElem φ s₁]; exact hsq_lt
    rcases Fin.exists_fin_two.mp ⟨s₁.1, rfl⟩ with hi | hi <;>
      rcases Fin.exists_fin_two.mp ⟨s₂.1, rfl⟩ with hj | hj <;>
      first | exact hs₁₂_fst (hi.trans hj.symm) |
        (rw [hi] at hni hsqi; rw [hj] at hno hsqo
         have hsq_ge := hmin_sq η hη (by dsimp only [autTotalNorm]; omega)
         dsimp only [autSqNorm] at hsq_ge; omega)
  · set k := c₁; set U := cancelPrefix w₁ w₂; set V := w₂.toWord.drop k
    have hU_len : U.length = k := List.length_take_of_le (cancelLen_le_right w₁ w₂)
    have hw₂_split : w₂.toWord = U ++ V := toWord_eq_cancelPrefix_append_drop w₁ w₂
    have hw₃_eq : w₃ = w₁⁻¹ := by
      dsimp only [w₃, w₁, stepElem]; rw [hbar]; rcases s₁ with ⟨_, _ | _⟩ <;> simp
    have hw₃_tw : w₃.toWord = U ++ invRev (w₁.toWord.take (w₁.norm - k)) := by
      rw [hw₃_eq, toWord_inv]
      conv_lhs => rw [toWord_eq_take_append_invRev_cancelPrefix w₁ w₂]
      rw [invRev_append, invRev_invRev]
    have hU_eq : U = invRev V := (show cancelPrefix w₂ w₃ = U by
      change w₃.toWord.take c₂ = U; rw [show c₂ = k by omega, hw₃_tw, List.take_left' hU_len]
      ).symm.trans (cancelPrefix_eq_invRev_drop rfl (by omega))
    exact stepElem_ne_one φ s₂ (by
      change w₂ = 1; rw [← mk_toWord (x := w₂), hw₂_split, hU_eq, ← mul_mk, ← inv_mk]; group)

private def nextCancelLen (φ : MulAut (FreeGroup (Fin 2))) (s : Fin 2 × Bool) :
    List (Fin 2 × Bool) → ℕ | [] => 0 | s₂ :: _ => cancelLen (stepElem φ s) (stepElem φ s₂)

private lemma length_le_norm_map_mk_aux {φ : MulAut (FreeGroup (Fin 2))}
    (hmin_norm : ∀ η ∈ cpSub, autTotalNorm φ ≤ autTotalNorm (φ * η))
    (hmin_sq : ∀ η ∈ cpSub,
      autTotalNorm (φ * η) = autTotalNorm φ → autSqNorm φ ≤ autSqNorm (φ * η)) :
    ∀ (s : Fin 2 × Bool) (rest : List (Fin 2 × Bool)) (c₀ : ℕ), IsReduced (s :: rest) →
      c₀ + nextCancelLen φ s rest < (stepElem φ s).norm →
      (s :: rest).length + c₀ ≤ (φ (mk (s :: rest))).norm ∧
        (stepElem φ s).toWord.take (c₀ + 1) <+: (φ (mk (s :: rest))).toWord
  | s, [], c₀, _, hc₀ => by
      simp only [nextCancelLen, add_zero] at hc₀
      have hs : φ (mk [s]) = stepElem φ s := by
        rw [mk_singleton_eq]; rcases s with ⟨i, _ | _⟩ <;> simp [stepElem]
      rw [hs, List.length_singleton]; exact ⟨by omega, List.take_prefix _ _⟩
  | s₁, s₂ :: rest, c₀, hred, hc₀ => by
      have hne₁₂ : s₂ ≠ (s₁.1, !s₁.2) := ne_inv_of_isReduced_cons_cons hred
      have hred_tail : IsReduced (s₂ :: rest) := (isReduced_cons_cons.mp hred).2
      set w₁ := stepElem φ s₁; set w₂ := stepElem φ s₂; set c₁ := cancelLen w₁ w₂
      have hc₀' : c₀ + c₁ < w₁.norm := hc₀
      have hc₁_next : c₁ + nextCancelLen φ s₂ rest < w₂.norm := by
        cases rest with
        | nil =>
          simp only [nextCancelLen, add_zero]; have hn1 := gen_min_n1 hmin_norm hne₁₂
          have hw₂_pos : 1 ≤ w₂.norm := norm_stepElem_pos φ s₂
          change 2 * c₁ ≤ min w₁.norm w₂.norm at hn1; omega
        | cons _ _ =>
          exact gen_min_n2 hmin_norm hmin_sq hne₁₂ (ne_inv_of_isReduced_cons_cons hred_tail)
      obtain ⟨ih_len, _, htl⟩ := length_le_norm_map_mk_aux hmin_norm hmin_sq s₂ rest c₁
        hred_tail hc₁_next
      set y := φ (mk (s₂ :: rest))
      have hmul_eq : φ (mk (s₁ :: s₂ :: rest)) = w₁ * y := by
        have hs₁ : φ (mk [s₁]) = w₁ := by
          rw [mk_singleton_eq]; rcases s₁ with ⟨i, _ | _⟩ <;> simp [w₁, stepElem]
        rw [← List.singleton_append, ← mul_mk, _root_.map_mul, hs₁]
      have htk_y : y.toWord.take (c₁ + 1) = w₂.toWord.take (c₁ + 1) := by
        rw [← htl, List.take_left' (List.length_take_of_le (by change c₁ + 1 ≤ w₂.norm; omega))]
      have hc_le : cancelLen w₁ y ≤ c₁ := by
        by_contra hgt; push Not at hgt
        obtain ⟨h1, _, htk1⟩ := List.le_commonPrefixLength_iff.mp (Nat.succ_le_of_lt hgt)
        have hc1_le : c₁ + 1 ≤ c₁ := List.le_commonPrefixLength_iff.mpr
          ⟨h1, by change c₁ + 1 ≤ w₂.norm; omega, htk1.trans htk_y⟩; omega
      rw [hmul_eq]; have := two_mul_cancelLen_add_norm_mul w₁ y
      refine ⟨by simp only [List.length_cons] at ih_len ⊢; omega, ?_⟩
      rw [toWord_mul_eq_take_append_drop w₁ y]
      have h := List.take_prefix (c₀ + 1) (w₁.toWord.take (w₁.norm - cancelLen w₁ y))
      rw [List.take_take, Nat.min_eq_left (by omega)] at h; exact h.trans (List.prefix_append _ _)

private lemma mem_cpSub_of_mem_specialAutTwo {φ : MulAut (FreeGroup (Fin 2))}
    (hφ : φ ∈ specialAutTwo) : φ ∈ cpSub := by
  suffices hmain : ∀ (n m : ℕ) (ψ : MulAut (FreeGroup (Fin 2))),
      ψ ∈ specialAutTwo → autTotalNorm ψ = n → autSqNorm ψ = m → ψ ∈ cpSub by
    exact hmain (autTotalNorm φ) (autSqNorm φ) φ hφ rfl rfl
  have hcp_le : cpSub ≤ specialAutTwo := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl | rfl)
    exacts [cpAutA_mem_specialAutTwo, cpAutB_mem_specialAutTwo, cpAutC_mem_specialAutTwo]
  intro n; induction n using Nat.strongRecOn with | ind n ihn =>
  intro m; induction m using Nat.strongRecOn with | ind m ihm =>
  intro ψ hψ hn hm
  by_cases hex_norm : ∃ η ∈ cpSub, autTotalNorm (ψ * η) < n
  · obtain ⟨η, hη, hlt⟩ := hex_norm; rw [show ψ = (ψ * η) * η⁻¹ by group]
    exact mul_mem (ihn _ hlt _ (ψ * η) (mul_mem hψ (hcp_le hη)) rfl rfl) (inv_mem hη)
  · push Not at hex_norm; have hmin_norm := fun η hη ↦ hn ▸ hex_norm η hη
    by_cases hex_sq : ∃ η ∈ cpSub,
        autTotalNorm (ψ * η) = autTotalNorm ψ ∧ autSqNorm (ψ * η) < m
    · obtain ⟨η, hη, heq_n, hlt_m⟩ := hex_sq; rw [show ψ = (ψ * η) * η⁻¹ by group]
      exact mul_mem (ihm _ hlt_m (ψ * η) (mul_mem hψ (hcp_le hη)) (heq_n.trans hn) rfl) (inv_mem hη)
    · push Not at hex_sq; have hmin_sq := fun η hη heq_n ↦ hm ▸ hex_sq η hη heq_n
      have hgen_len : ∀ j : Fin 2, ∃ s : Fin 2 × Bool, ψ⁻¹ (of j) = mk [s] := fun j ↦ by
        set p := (ψ.symm (of j)).toWord; have hp_red : IsReduced p := isReduced_toWord
        have hp_mk : ψ (mk p) = of j := by rw [mk_toWord, MulEquiv.apply_symm_apply]
        cases hp : p with
        | nil => rw [hp, ← one_eq_mk, _root_.map_one] at hp_mk; exact (one_ne_of j hp_mk).elim
        | cons s rest =>
          rw [hp] at hp_red hp_mk
          have hc₀ : 0 + nextCancelLen ψ s rest < (stepElem ψ s).norm := by
            cases rest with
            | nil => simp only [nextCancelLen, add_zero]; exact norm_stepElem_pos ψ s
            | cons _ _ =>
              simp only [nextCancelLen, zero_add]
              have := gen_min_n1 hmin_norm (ne_inv_of_isReduced_cons_cons hp_red)
              have := norm_stepElem_pos ψ s; omega
          have ht := (length_le_norm_map_mk_aux hmin_norm hmin_sq s rest 0 hp_red hc₀).1
          rw [hp_mk, norm_of, add_zero] at ht
          cases rest with
          | nil => exact ⟨s, by change ψ.symm (of j) = mk [s]; rw [← hp, mk_toWord]⟩
          | cons _ _ => simp at ht
      obtain ⟨⟨i₀, b₀⟩, hsym₀⟩ := hgen_len 0; obtain ⟨⟨i₁, b₁⟩, hsym₁⟩ := hgen_len 1
      have hdet_inv : (abMatrixTwo ψ⁻¹).det = 1 := mem_specialAutTwo_iff.mp (inv_mem hψ)
      rw [Matrix.det_fin_two, abMatrixTwo_apply, abMatrixTwo_apply, abMatrixTwo_apply,
        abMatrixTwo_apply, hsym₀, hsym₁, mk_singleton_eq, mk_singleton_eq] at hdet_inv
      have hinv_mem : ψ⁻¹ ∈ cpSub := by
        fin_cases i₀ <;> fin_cases i₁ <;> cases b₀ <;> cases b₁ <;>
          norm_num [expVecTwo_of_apply] at hdet_inv
        · exact mulAut_ext_of (Φ := ψ⁻¹) (Ψ := cpRot * cpRot)
            (by rw [hsym₀, mk_singleton_eq, MulAut.mul_apply]; simp [cpRot_of_zero, cpRot_of_one])
            (by rw [hsym₁, mk_singleton_eq, MulAut.mul_apply]; simp [cpRot_of_zero, cpRot_of_one]) ▸
            mul_mem cpRot_mem_cpSub cpRot_mem_cpSub
        · exact mulAut_ext_of (Φ := ψ⁻¹) (Ψ := 1) (by rw [hsym₀, mk_singleton_eq]; rfl)
            (by rw [hsym₁, mk_singleton_eq]; rfl) ▸ one_mem cpSub
        · exact mulAut_ext_of (Φ := ψ⁻¹) (Ψ := cpRot⁻¹)
            (by rw [hsym₀, mk_singleton_eq]; exact cpRot_symm_of_zero.symm)
            (by rw [hsym₁, mk_singleton_eq]; exact cpRot_symm_of_one.symm) ▸ inv_mem cpRot_mem_cpSub
        · exact mulAut_ext_of (Φ := ψ⁻¹) (Ψ := cpRot)
            (by rw [hsym₀, mk_singleton_eq]; exact cpRot_of_zero.symm)
            (by rw [hsym₁, mk_singleton_eq]; exact cpRot_of_one.symm) ▸ cpRot_mem_cpSub
      simpa using inv_mem hinv_mem

/-- **Crisp--Paoluzzi generation of $\mathrm{SAut}(F_2)$**: the three Crisp--Paoluzzi generators
`cpGenA`, `cpGenB`, `cpGenC` generate `FreeGroup.specialAutTwo`. -/
theorem closure_cpGen_eq_top :
    Subgroup.closure ({cpGenA, cpGenB, cpGenC} : Set specialAutTwo) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨φ, hφ⟩ _
  have hmem : φ ∈ cpSub := mem_cpSub_of_mem_specialAutTwo hφ
  have hmap : Subgroup.map specialAutTwo.subtype
      (Subgroup.closure ({cpGenA, cpGenB, cpGenC} : Set specialAutTwo)) = cpSub := by
    rw [MonoidHom.map_closure]; congr 1; ext x
    simp only [Set.mem_image, Subgroup.coe_subtype, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp, fun h ↦ by
      rcases h with rfl | rfl | rfl
      exacts [⟨cpGenA, Or.inl rfl, rfl⟩, ⟨cpGenB, Or.inr (Or.inl rfl), rfl⟩,
        ⟨cpGenC, Or.inr (Or.inr rfl), rfl⟩]⟩
  rw [← hmap] at hmem; obtain ⟨ψ, hψ, hval⟩ := hmem; exact (Subtype.ext hval : ψ = ⟨φ, hφ⟩) ▸ hψ

/-- **Nielsen commutator conjugacy in $\mathrm{SAut}(F_2)$**: every $\varphi \in \mathrm{SAut}(F_2)$
maps `FreeGroup.cornerWordTwo` to a conjugate $\gamma c_0 \gamma^{-1}$. -/
theorem exists_conj_cornerWordTwo {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ specialAutTwo) :
    ∃ γ : FreeGroup (Fin 2), φ cornerWordTwo = γ * cornerWordTwo * γ⁻¹ := by
  refine Subgroup.closure_induction (p := fun ψ _ ↦ ∃ γ, ψ cornerWordTwo = γ * cornerWordTwo * γ⁻¹)
    ?_ ⟨1, by simp⟩ ?_ ?_ (mem_cpSub_of_mem_specialAutTwo hφ)
  · rintro ψ (rfl | rfl | rfl)
    · exact ⟨(of 1)⁻¹, by simp only [cornerWordTwo_def, _root_.map_mul, _root_.map_inv,
        cpAutA_of_zero, cpAutA_of_one]; group⟩
    · exact ⟨of 0, by simp only [cornerWordTwo_def, _root_.map_mul, _root_.map_inv,
        cpAutB_of_zero, cpAutB_of_one]; group⟩
    · exact ⟨1, by simp only [cornerWordTwo_def, _root_.map_mul, _root_.map_inv,
        cpAutC_of_zero, cpAutC_of_one]; group⟩
  · rintro ψ₁ ψ₂ _ _ ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩; refine ⟨ψ₁ γ₂ * γ₁, ?_⟩
    rw [MulAut.mul_apply, hγ₂, _root_.map_mul, _root_.map_mul, _root_.map_inv, hγ₁]; group
  · rintro ψ _ ⟨γ, hγ⟩; refine ⟨(ψ.symm γ)⁻¹, ?_⟩
    have hsymm := congrArg ψ.symm hγ
    rw [MulEquiv.symm_apply_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv] at hsymm
    change ψ.symm cornerWordTwo = _
    calc ψ.symm cornerWordTwo
        = (ψ.symm γ)⁻¹ * (ψ.symm γ * ψ.symm cornerWordTwo * (ψ.symm γ)⁻¹) *
            ((ψ.symm γ)⁻¹)⁻¹ := by group
      _ = (ψ.symm γ)⁻¹ * cornerWordTwo * ((ψ.symm γ)⁻¹)⁻¹ := by rw [← hsymm]

/-! ### 5. Nielsen's Abelianization Kernel Theorem ($\ker(\mathrm{ab}) = \mathrm{Inn}(F_2)$) -/

private def cpNeg : MulAut (FreeGroup (Fin 2)) := cpRot * cpRot

private def cpOrd : MulAut (FreeGroup (Fin 2)) := cpAutB * cpAutC

private lemma cpNeg_of (j : Fin 2) : cpNeg (of j) = (of j)⁻¹ := by
  fin_cases j <;> (rw [cpNeg, MulAut.mul_apply]; simp [cpRot_of_zero, cpRot_of_one])

private lemma cpNeg_sq : cpNeg * cpNeg = 1 := mulAut_ext_of
  (by rw [MulAut.mul_apply, MulAut.one_apply, cpNeg_of, _root_.map_inv, cpNeg_of, inv_inv])
  (by rw [MulAut.mul_apply, MulAut.one_apply, cpNeg_of, _root_.map_inv, cpNeg_of, inv_inv])

private lemma cpOrd_of_zero : cpOrd (of 0) = of 1 := by
  rw [cpOrd, MulAut.mul_apply, cpAutC_of_zero, _root_.map_mul, cpAutB_of_one, cpAutB_of_zero]; group

private lemma cpOrd_of_one : cpOrd (of 1) = of 1 * (of 0)⁻¹ := by
  rw [cpOrd, MulAut.mul_apply, cpAutC_of_one, cpAutB_of_one]

private lemma cpOrd_cpNeg_cpOrd_inv : cpOrd * cpNeg * cpOrd⁻¹ = MulAut.conj (of 1) * cpNeg := by
  rw [mul_inv_eq_iff_eq_mul]; exact mulAut_ext_of
    (by simp only [MulAut.mul_apply, MulAut.conj_apply, cpNeg_of, _root_.map_inv, cpOrd_of_zero]
        group)
    (by simp only [MulAut.mul_apply, MulAut.conj_apply, cpNeg_of, cpOrd_of_one,
          _root_.map_mul, _root_.map_inv]; group)

private lemma cpOrd_cubed : cpOrd * cpOrd * cpOrd = MulAut.conj (of 1 * (of 0)⁻¹) * cpNeg :=
  mulAut_ext_of
    (by simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply,
          cpOrd_of_zero, cpOrd_of_one, _root_.map_mul, _root_.map_inv, cpNeg_of]; group)
    (by simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply,
          cpOrd_of_zero, cpOrd_of_one, _root_.map_mul, _root_.map_inv, cpNeg_of]; group)

private lemma cpAutA_decomp :
    cpAutA = (MulAut.conj ((of 1)⁻¹ * (of 0)⁻¹) * cpNeg) * (cpRot * cpOrd * cpOrd) :=
  mulAut_ext_of
    (by simp only [MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_symm_apply, cpNeg_of,
          cpOrd_of_zero, cpOrd_of_one, _root_.map_mul, _root_.map_inv, cpRot_of_zero,
          cpRot_of_one, cpAutA_of_zero]; group)
    (by simp only [MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_symm_apply, cpNeg_of,
          cpOrd_of_zero, cpOrd_of_one, _root_.map_mul, _root_.map_inv, cpRot_of_zero,
          cpRot_of_one, cpAutA_of_one]; group)

private lemma cpAutC_decomp : cpAutC = MulAut.conj (of 1) * cpAutA :=
  mulAut_ext_of (by simp [MulAut.mul_apply, MulAut.conj_apply, mul_assoc])
    (by simp [MulAut.mul_apply, MulAut.conj_apply])

private def signedInnSub : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure (Set.range MulAut.conj ∪ {cpNeg})

private lemma conj_mem_signedInn (u : FreeGroup (Fin 2)) : MulAut.conj u ∈ signedInnSub :=
  Subgroup.subset_closure (Or.inl ⟨u, rfl⟩)

private lemma cpNeg_mem_signedInn : cpNeg ∈ signedInnSub := Subgroup.subset_closure (Or.inr rfl)

private lemma mem_signedInn_conj_left {κ : MulAut (FreeGroup (Fin 2))} (hκ : κ ∈ signedInnSub)
    (ψ : MulAut (FreeGroup (Fin 2))) (hneg : ψ * cpNeg * ψ⁻¹ ∈ signedInnSub) :
    ψ * κ * ψ⁻¹ ∈ signedInnSub := by
  refine Subgroup.closure_induction (p := fun γ _ ↦ ψ * γ * ψ⁻¹ ∈ signedInnSub)
    ?_ (by simp)
    (fun a b _ _ ha hb ↦ by
      rw [show ψ * (a * b) * ψ⁻¹ = (ψ * a * ψ⁻¹) * (ψ * b * ψ⁻¹) by group]; exact mul_mem ha hb)
    (fun a _ ha ↦ by rw [show ψ * a⁻¹ * ψ⁻¹ = (ψ * a * ψ⁻¹)⁻¹ by group]; exact inv_mem ha) hκ
  rintro γ (⟨u, rfl⟩ | rfl)
  · rw [show ψ * MulAut.conj u * ψ⁻¹ = MulAut.conj (ψ u) by
      rw [mul_inv_eq_iff_eq_mul]
      exact mulAut_ext_of (by simp [MulAut.mul_apply, MulAut.conj_apply])
        (by simp [MulAut.mul_apply, MulAut.conj_apply])]
    exact conj_mem_signedInn (ψ u)
  · exact hneg

private lemma mem_signedInn_elim {κ : MulAut (FreeGroup (Fin 2))} (hκ : κ ∈ signedInnSub) :
    ∃ u : FreeGroup (Fin 2), κ = MulAut.conj u ∨ κ = MulAut.conj u * cpNeg := by
  have hcomm : ∀ u, cpNeg * MulAut.conj u = MulAut.conj (cpNeg u) * cpNeg := fun u ↦
    mulAut_ext_of (by simp [MulAut.mul_apply, MulAut.conj_apply])
      (by simp [MulAut.mul_apply, MulAut.conj_apply])
  refine Subgroup.closure_induction_left
    (p := fun γ _ ↦ ∃ u, γ = MulAut.conj u ∨ γ = MulAut.conj u * cpNeg)
    ⟨1, Or.inl (_root_.map_one MulAut.conj).symm⟩ ?_ ?_ hκ
  · rintro x (⟨v, rfl⟩ | rfl) y _ ⟨u, rfl | rfl⟩
    · exact ⟨v * u, Or.inl (_root_.map_mul MulAut.conj v u).symm⟩
    · exact ⟨v * u, Or.inr (by rw [← mul_assoc, ← _root_.map_mul MulAut.conj])⟩
    · exact ⟨cpNeg u, Or.inr (hcomm u)⟩
    · exact ⟨cpNeg u, Or.inl (by rw [← mul_assoc, hcomm, mul_assoc, cpNeg_sq, mul_one])⟩
  · rintro x (⟨v, rfl⟩ | rfl) y _ ⟨u, rfl | rfl⟩
    · exact ⟨v⁻¹ * u, Or.inl (by rw [_root_.map_mul, _root_.map_inv])⟩
    · exact ⟨v⁻¹ * u, Or.inr (by rw [← mul_assoc, ← _root_.map_inv, ← _root_.map_mul])⟩
    · exact ⟨cpNeg u, Or.inr (by rw [inv_eq_of_mul_eq_one_right cpNeg_sq, hcomm])⟩
    · exact ⟨cpNeg u, Or.inl (by
        rw [inv_eq_of_mul_eq_one_right cpNeg_sq, ← mul_assoc, hcomm, mul_assoc, cpNeg_sq, mul_one])⟩

private def pslWordSub : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure (Set.range MulAut.conj ∪ {cpNeg, cpRot, cpOrd})

private lemma specialAutTwo_le_pslWordSub : specialAutTwo ≤ pslWordSub := fun _ hφ ↦
  (pslWordSub.closure_le).2 (by
    have hs_le : signedInnSub ≤ pslWordSub :=
      Subgroup.closure_mono (by rintro x (hx | rfl); exacts [Or.inl hx, Or.inr (Or.inl rfl)])
    have hrot : cpRot ∈ pslWordSub := Subgroup.subset_closure (by simp)
    have hord : cpOrd ∈ pslWordSub := Subgroup.subset_closure (by simp)
    have hA : cpAutA ∈ pslWordSub := cpAutA_decomp ▸ mul_mem
      (hs_le (mul_mem (conj_mem_signedInn _) cpNeg_mem_signedInn))
      (mul_mem (mul_mem hrot hord) hord)
    have hC : cpAutC ∈ pslWordSub := cpAutC_decomp ▸ mul_mem (hs_le (conj_mem_signedInn _)) hA
    rintro x (rfl | rfl | rfl)
    · exact hA
    · exact (eq_mul_inv_of_mul_eq (rfl : cpAutB * cpAutC = cpOrd)) ▸ mul_mem hord (inv_mem hC)
    · exact hC) (mem_cpSub_of_mem_specialAutTwo hφ)

private inductive PSLSyl where | s | u | u2

private def isOrderTwo : PSLSyl → Bool | .s => true | _ => false

private def isAlt : List PSLSyl → Prop
  | [] => True | [_] => True | x :: y :: rest => isOrderTwo x ≠ isOrderTwo y ∧ isAlt (y :: rest)

private def sylAut : PSLSyl → MulAut (FreeGroup (Fin 2))
  | .s => cpRot | .u => cpOrd | .u2 => cpOrd * cpOrd

private def altAut : List PSLSyl → MulAut (FreeGroup (Fin 2))
  | [] => 1 | x :: xs => sylAut x * altAut xs

private def inNormalForm (φ : MulAut (FreeGroup (Fin 2))) : Prop :=
  ∃ κ ∈ signedInnSub, ∃ L : List PSLSyl, isAlt L ∧ φ = κ * altAut L

private lemma inNormalForm_mul_signedInn {φ κ₀ : MulAut (FreeGroup (Fin 2))}
    (hφ : inNormalForm φ) (hκ₀ : κ₀ ∈ signedInnSub) : inNormalForm (κ₀ * φ) := by
  obtain ⟨κ, hκ, L, halt, rfl⟩ := hφ; exact ⟨κ₀ * κ, mul_mem hκ₀ hκ, L, halt, mul_assoc ..⟩

private lemma inNormalForm_cpRot_mul {φ : MulAut (FreeGroup (Fin 2))} (hφ : inNormalForm φ) :
    inNormalForm (cpRot * φ) := by
  obtain ⟨κ, hκ, L, halt, rfl⟩ := hφ
  have hκ' : cpRot * κ * cpRot⁻¹ ∈ signedInnSub := mem_signedInn_conj_left hκ cpRot
    (by simpa [show cpRot * cpNeg * cpRot⁻¹ = cpNeg by rw [cpNeg]; group] using cpNeg_mem_signedInn)
  rw [show cpRot * (κ * altAut L) = (cpRot * κ * cpRot⁻¹) * (cpRot * altAut L) by group]
  cases L with
  | nil => exact ⟨_, hκ', [.s], trivial, by simp [altAut, sylAut]⟩
  | cons x xs => cases x with
    | s =>
      refine ⟨(cpRot * κ * cpRot⁻¹) * cpNeg, mul_mem hκ' cpNeg_mem_signedInn, xs,
        by cases xs <;> simp_all [isAlt], ?_⟩
      dsimp only [altAut, sylAut]
      rw [show cpRot * (cpRot * altAut xs) = cpNeg * altAut xs from (mul_assoc _ _ _).symm]; group
    | u => exact ⟨_, hκ', .s :: .u :: xs, ⟨by decide, halt⟩, by simp [altAut, sylAut, mul_assoc]⟩
    | u2 => exact ⟨_, hκ', .s :: .u2 :: xs, ⟨by decide, halt⟩, by simp [altAut, sylAut, mul_assoc]⟩

private lemma inNormalForm_cpOrd_mul {φ : MulAut (FreeGroup (Fin 2))} (hφ : inNormalForm φ) :
    inNormalForm (cpOrd * φ) := by
  obtain ⟨κ, hκ, L, halt, rfl⟩ := hφ
  have hκ' : cpOrd * κ * cpOrd⁻¹ ∈ signedInnSub := mem_signedInn_conj_left hκ cpOrd
    (cpOrd_cpNeg_cpOrd_inv.symm ▸ mul_mem (conj_mem_signedInn _) cpNeg_mem_signedInn)
  rw [show cpOrd * (κ * altAut L) = (cpOrd * κ * cpOrd⁻¹) * (cpOrd * altAut L) by group]
  cases L with
  | nil => exact ⟨_, hκ', [.u], trivial, by simp [altAut, sylAut]⟩
  | cons x xs => cases x with
    | s => exact ⟨_, hκ', .u :: .s :: xs, ⟨by decide, halt⟩, by simp [altAut, sylAut, mul_assoc]⟩
    | u =>
      refine ⟨_, hκ', .u2 :: xs, ?_, by simp [altAut, sylAut, mul_assoc]⟩
      cases xs with
      | nil => trivial
      | cons _ _ => exact ⟨by simpa [isOrderTwo] using halt.1, halt.2⟩
    | u2 =>
      refine ⟨(cpOrd * κ * cpOrd⁻¹) * (MulAut.conj (of 1 * (of 0)⁻¹) * cpNeg),
        mul_mem hκ' (mul_mem (conj_mem_signedInn _) cpNeg_mem_signedInn), xs,
        by cases xs <;> simp_all [isAlt], ?_⟩
      dsimp only [altAut, sylAut]
      rw [show (cpOrd * κ * cpOrd⁻¹) * (cpOrd * (cpOrd * cpOrd * altAut xs)) =
        (cpOrd * κ * cpOrd⁻¹) * ((cpOrd * cpOrd * cpOrd) * altAut xs) by group, cpOrd_cubed]; group

private lemma inNormalForm_of_mem_specialAutTwo {φ : MulAut (FreeGroup (Fin 2))}
    (hφ : φ ∈ specialAutTwo) : inNormalForm φ := by
  refine Subgroup.closure_induction_left (p := fun ψ _ ↦ inNormalForm ψ)
    ⟨1, one_mem signedInnSub, [], trivial, by simp [altAut]⟩ ?_ ?_ (specialAutTwo_le_pslWordSub hφ)
  · rintro x (⟨u, rfl⟩ | rfl | rfl | rfl) y _ hy
    · exact inNormalForm_mul_signedInn hy (conj_mem_signedInn u)
    · exact inNormalForm_mul_signedInn hy cpNeg_mem_signedInn
    · exact inNormalForm_cpRot_mul hy
    · exact inNormalForm_cpOrd_mul hy
  · rintro x (⟨u, rfl⟩ | rfl | rfl | rfl) y _ hy
    · exact inNormalForm_mul_signedInn hy (inv_mem (conj_mem_signedInn u))
    · exact inNormalForm_mul_signedInn hy (inv_mem cpNeg_mem_signedInn)
    · rw [show cpRot⁻¹ * y = cpNeg * (cpRot * y) by
        rw [show cpRot⁻¹ = cpNeg * cpRot by rw [inv_eq_iff_mul_eq_one, ← mul_assoc]; exact cpNeg_sq,
          mul_assoc]]
      exact inNormalForm_mul_signedInn (inNormalForm_cpRot_mul hy) cpNeg_mem_signedInn
    · rw [show cpOrd⁻¹ * y = (MulAut.conj (of 1 * (of 0)⁻¹) * cpNeg)⁻¹ * (cpOrd * (cpOrd * y)) by
        rw [← cpOrd_cubed]; group]
      exact inNormalForm_mul_signedInn (inNormalForm_cpOrd_mul (inNormalForm_cpOrd_mul hy))
        (inv_mem (mul_mem (conj_mem_signedInn _) cpNeg_mem_signedInn))

private def l2Sq (v : Fin 2 → ℤ) : ℤ := v 0 ^ 2 + v 1 ^ 2

private def inCone (ordTwo : Bool) (v : Fin 2 → ℤ) : Prop :=
  if ordTwo then 0 < v 0 * v 1 else v 0 * v 1 < 0

private def initVec : List PSLSyl → (Fin 2 → ℤ)
  | [] => ![1, 1] | [x] => if isOrderTwo x then ![1, -1] else ![1, 1]
  | _ :: y :: ys => initVec (y :: ys)

private lemma abMatrixTwo_cpRot : abMatrixTwo cpRot = Matrix.of ![![0, -1], ![1, 0]] := by
  rw [cpRot, abMatrixTwo_mul, abMatrixTwo_mul, abMatrixTwo_cpAutA, abMatrixTwo_cpAutB,
    abMatrixTwo_cpAutC]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma abMatrixTwo_cpOrd : abMatrixTwo cpOrd = Matrix.of ![![0, -1], ![1, 1]] := by
  rw [cpOrd, abMatrixTwo_mul, abMatrixTwo_cpAutB, abMatrixTwo_cpAutC]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma abMatrixTwo_cpNeg : abMatrixTwo cpNeg = -1 := by
  rw [cpNeg, abMatrixTwo_mul, abMatrixTwo_cpRot]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sylAut_vec_step (x : PSLSyl) {v : Fin 2 → ℤ} (hv : inCone (!isOrderTwo x) v) :
    inCone (isOrderTwo x) ((abMatrixTwo (sylAut x)).mulVec v) ∧
      (if isOrderTwo x then l2Sq v ≤ l2Sq ((abMatrixTwo (sylAut x)).mulVec v)
       else l2Sq v < l2Sq ((abMatrixTwo (sylAut x)).mulVec v)) := by
  cases x with
  | s =>
    simp only [sylAut, isOrderTwo, inCone, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      abMatrixTwo_cpRot, l2Sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv ⊢; exact ⟨by nlinarith, by nlinarith⟩
  | u =>
    simp only [sylAut, isOrderTwo, inCone, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      abMatrixTwo_cpOrd, l2Sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv ⊢
    exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)], by nlinarith⟩
  | u2 =>
    dsimp only [sylAut, isOrderTwo, inCone] at hv ⊢
    rw [abMatrixTwo_mul, abMatrixTwo_cpOrd, ← Matrix.mulVec_mulVec]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, l2Sq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv ⊢
    exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)], by nlinarith⟩

private lemma two_le_l2Sq_of_inCone {b : Bool} {v : Fin 2 → ℤ} (hv : inCone b v) : 2 ≤ l2Sq v := by
  have hprod : v 0 * v 1 ≠ 0 := by cases b <;> (simp [inCone] at hv; linarith)
  have hsq : ∀ z : ℤ, z ≠ 0 → 1 ≤ z ^ 2 := fun z hz ↦ by
    rcases lt_trichotomy z 0 with h | rfl | h <;> first | nlinarith | exact (hz rfl).elim
  have := hsq (v 0) (left_ne_zero_of_mul hprod); have := hsq (v 1) (right_ne_zero_of_mul hprod)
  dsimp only [l2Sq]; omega

private lemma altAut_vec_prop : ∀ {x : PSLSyl} {xs : List PSLSyl}, isAlt (x :: xs) →
    let w := (abMatrixTwo (altAut (x :: xs))).mulVec (initVec (x :: xs))
    inCone (isOrderTwo x) w ∧ (isOrderTwo x = false ∨ xs ≠ [] → 2 < l2Sq w)
  | x, [], _ => by
    have h0 : inCone (!isOrderTwo x) (initVec [x]) ∧ l2Sq (initVec [x]) = 2 := by
      cases x <;> simp [inCone, isOrderTwo, initVec, l2Sq]
    rw [altAut, altAut, mul_one]; obtain ⟨hc, hn⟩ := sylAut_vec_step x h0.1
    refine ⟨hc, fun h ↦ ?_⟩; cases hx : isOrderTwo x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hn; omega
    · simp [hx] at h
  | x, y :: ys, ⟨hne, halt'⟩ => by
    change let w := (abMatrixTwo (sylAut x * altAut (y :: ys))).mulVec (initVec (y :: ys))
      inCone (isOrderTwo x) w ∧ (isOrderTwo x = false ∨ y :: ys ≠ [] → 2 < l2Sq w)
    rw [abMatrixTwo_mul, ← Matrix.mulVec_mulVec]; obtain ⟨hc_y, hn_y⟩ := altAut_vec_prop halt'
    have hnot : isOrderTwo y = !isOrderTwo x := by
      cases hx : isOrderTwo x <;> cases hy : isOrderTwo y <;> simp_all
    obtain ⟨hc_x, hn_x⟩ := sylAut_vec_step x (hnot ▸ hc_y); refine ⟨hc_x, fun _ ↦ ?_⟩
    cases hx : isOrderTwo x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hn_x
      have := two_le_l2Sq_of_inCone hc_y; omega
    · simp only [hx, ↓reduceIte] at hn_x
      have := hn_y (Or.inl (by rw [hnot, hx]; rfl)); omega

private lemma abMatrixTwo_altAut_ne_smul_one {L : List PSLSyl} (halt : isAlt L) (hL : L ≠ [])
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    abMatrixTwo (altAut L) ≠ ε • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x xs =>
    intro heq; obtain ⟨hc, hn⟩ := altAut_vec_prop halt; set v := initVec (x :: xs)
    have hv_norm : l2Sq v = 2 := by
      clear hc hn heq halt hL
      induction xs generalizing x with
      | nil => cases x <;> simp [v, initVec, isOrderTwo, l2Sq]
      | cons y _ ih => exact ih y
    have hw : (abMatrixTwo (altAut (x :: xs))).mulVec v = ε • v := by
      rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    by_cases hcase : isOrderTwo x = false ∨ xs ≠ []
    · have hgt := hn hcase
      have hl2 : l2Sq (ε • v) = 2 := by
        rcases hε with rfl | rfl <;>
          (simp only [l2Sq, Pi.smul_apply, smul_eq_mul] at hv_norm ⊢; linarith)
      rw [hw, hl2] at hgt; omega
    · push Not at hcase; obtain ⟨hx_not, rfl⟩ := hcase
      cases x with
      | s =>
        rw [hw, show v = ![1, -1] from rfl] at hc; dsimp only [inCone, isOrderTwo] at hc
        rcases hε with rfl | rfl <;> simp at hc
      | u => simp [isOrderTwo] at hx_not
      | u2 => simp [isOrderTwo] at hx_not

/-- **Nielsen's abelianization kernel criterion**: $\mathrm{ab}(\varphi) = I_2$ iff $\varphi$ is an
inner automorphism `MulAut.conj u`. -/
theorem abMatrixTwo_eq_one_iff {φ : MulAut (FreeGroup (Fin 2))} :
    abMatrixTwo φ = 1 ↔ ∃ u : FreeGroup (Fin 2), φ = MulAut.conj u := by
  refine ⟨fun hab ↦ ?_, fun ⟨u, h⟩ ↦ h ▸ abMatrixTwo_conj u⟩
  obtain ⟨κ, hκ, L, halt, rfl⟩ :=
    inNormalForm_of_mem_specialAutTwo (by rw [mem_specialAutTwo_iff, hab, Matrix.det_one])
  rcases mem_signedInn_elim hκ with ⟨u, rfl | rfl⟩
  · rw [abMatrixTwo_mul, abMatrixTwo_conj, one_mul] at hab
    by_cases hL : L = []
    · subst hL; exact ⟨u, by simp [altAut]⟩
    · exact (abMatrixTwo_altAut_ne_smul_one halt hL 1 (Or.inl rfl) (by simpa using hab)).elim
  · rw [abMatrixTwo_mul, abMatrixTwo_mul, abMatrixTwo_conj, one_mul, abMatrixTwo_cpNeg] at hab
    by_cases hL : L = []
    · subst hL; simp only [altAut, abMatrixTwo_one, mul_one] at hab
      have h00 := congrFun (congrFun hab 0) 0; simp at h00
    · exact (abMatrixTwo_altAut_ne_smul_one halt hL (-1) (Or.inr rfl)
        (by simpa using congrArg (- ·) hab)).elim

/-- **Nielsen's abelianization kernel theorem ($\ker(\mathrm{ab}) = \mathrm{Inn}(F_2)$)**: the
kernel of `FreeGroup.abGLTwoHom` is the subgroup of inner automorphisms of `FreeGroup (Fin 2)`. -/
theorem ker_abGLTwoHom_eq_range_conj :
    abGLTwoHom.ker = (MulAut.conj : FreeGroup (Fin 2) →* MulAut (FreeGroup (Fin 2))).range := by
  ext φ; rw [MonoidHom.mem_ker, Units.ext_iff, coe_abGLTwoHom, Units.val_one,
    abMatrixTwo_eq_one_iff, MonoidHom.mem_range]
  exact exists_congr fun _ ↦ eq_comm

end CrispPaoluzziGeneration

end FreeGroup
