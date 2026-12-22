module

public import PaperLib.RepresentationTheory.HeckeAlgebra.FiniteGL
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The Affine Type-$\mathrm{GL}_n$ Hecke Algebra and PBW Basis

For a commutative ring `R`, a unit `t : Rˣ`, and `n : ℕ`, `HeckeAlgebra.AffineGL R t n` is the
extended affine Hecke algebra of type $\mathrm{GL}_n$ in the $t$-convention, generated over `R` by
finite Hecke generators $T_0, \dots, T_{n-2}$ and invertible commuting Laurent generators
$X_0^{\pm 1}, \dots, X_{n-1}^{\pm 1}$ subject to the finite type-$A$ Iwahori–Hecke relations,
commutativity of the $X_j$, $T_i X_i T_i = t X_{i+1}$, and $T_i X_j = X_j T_i$ for
$j \notin \{i, i + 1\}$.

## Main declarations

* `HeckeAlgebra.permActWeight`, `HeckeAlgebra.weightDot`, `HeckeAlgebra.simpleRoot`,
  `HeckeAlgebra.permActWeight_transposition_eq`,
  `HeckeAlgebra.permActWeight_eq_self_iff_mem_parabolic_of_antitone`: $S_n$-action on
  $\mathbb{Z}^n$, invariant pairing, simple roots, and dominant-weight parabolic stabilizers.
* `HeckeAlgebra.permActLaurent`, `HeckeAlgebra.lusztigDiff`,
  `HeckeAlgebra.one_sub_simpleRoot_mul_lusztigDiff`, `HeckeAlgebra.mul_left_cancel_one_sub_single`,
  `HeckeAlgebra.lusztigDiff_mul`, `HeckeAlgebra.lusztigDiff_lusztigDiff`,
  `HeckeAlgebra.lusztigDiff_braid`: $S_n$-action and division-free Lusztig divided differences.
* `HeckeAlgebra.AffineGL.Gen`, `HeckeAlgebra.AffineGL.Rel`, `HeckeAlgebra.AffineGL`,
  `HeckeAlgebra.AffineGL.T`, `HeckeAlgebra.AffineGL.X`, `HeckeAlgebra.AffineGL.unitX`,
  `HeckeAlgebra.AffineGL.lift`, `HeckeAlgebra.AffineGL.hom_ext`,
  `HeckeAlgebra.AffineGL.ofFinite`, `HeckeAlgebra.AffineGL.Tw`, `HeckeAlgebra.AffineGL.Xpow`,
  `HeckeAlgebra.AffineGL.ofLaurent`: presentation, universal property, and subalgebra maps.
* `HeckeAlgebra.AffineGL.T_mul_ofLaurent_sub`, `HeckeAlgebra.AffineGL.T_mul_Xpow_sub`,
  `HeckeAlgebra.AffineGL.T_mul_Xpow_mul_T_of_weightDot_eq_one`,
  `HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_zero`,
  `HeckeAlgebra.AffineGL.Tw_mul_Xpow_of_mem_parabolic`,
  `HeckeAlgebra.AffineGL.Tw_mul_Xpow_of_antitone`: Lusztig commutation relations.
* `HeckeAlgebra.AffineGL.regularRep`, `HeckeAlgebra.AffineGL.basisXpowTw`,
  `HeckeAlgebra.AffineGL.laurentEquiv`, `HeckeAlgebra.AffineGL.laurentCoord`,
  `HeckeAlgebra.AffineGL.sum_Xpow_mul_ofFinite_eq_iff`,
  `HeckeAlgebra.AffineGL.ofFinite_injective`, `HeckeAlgebra.AffineGL.ofLaurent_injective`:
  Demazure–Lusztig regular representation, PBW basis $\{X^\mu T_w\}$, and subalgebra injectivity.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, CUP (2003), Sections 4.2–4.3.
* G. Lusztig, *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2 (1989),
  599–635.
* Aritra Bhattacharya, *The monomial expansion formula for Hall-Littlewood $P$-polynomials*,
  arXiv:2407.14652 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace HeckeAlgebra

open CoxeterSystem TauCeti TauCeti.BraidGroup

/-! ### 1. Weight Lattice, $S_n$-Action, Bilinear Pairing, and Simple Roots -/

section WeightLattice
variable {n : ℕ}
/-- Left coordinate-permutation action of `Equiv.Perm (Fin n)` on `Fin n → ℤ`:
`(w • μ) k = μ (w⁻¹ k)`. -/
def permActWeight (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) : Fin n → ℤ := fun k ↦ μ (w⁻¹ k)
@[simp, grind =] theorem permActWeight_apply (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ)
    (k : Fin n) : permActWeight w μ k = μ (w⁻¹ k) := (rfl)
@[simp, grind =] theorem permActWeight_one (μ : Fin n → ℤ) :
    permActWeight (1 : Equiv.Perm (Fin n)) μ = μ := by ext k; simp
/-- Multiplicativity of the left permutation action on weights. -/
theorem permActWeight_mul (w₁ w₂ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    permActWeight (w₁ * w₂) μ = permActWeight w₁ (permActWeight w₂ μ) := by
  ext k; simp [mul_inv_rev]
@[simp, grind =] theorem permActWeight_zero (w : Equiv.Perm (Fin n)) :
    permActWeight w (0 : Fin n → ℤ) = 0 := by ext k; simp
@[simp, grind =] theorem permActWeight_add (w : Equiv.Perm (Fin n)) (μ ν : Fin n → ℤ) :
    permActWeight w (μ + ν) = permActWeight w μ + permActWeight w ν := by ext k; simp
@[simp, grind =] theorem permActWeight_neg (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    permActWeight w (-μ) = -permActWeight w μ := by ext k; simp
@[simp, grind =] theorem permActWeight_sub (w : Equiv.Perm (Fin n)) (μ ν : Fin n → ℤ) :
    permActWeight w (μ - ν) = permActWeight w μ - permActWeight w ν := by ext k; simp
/-- The permutation action on weights is `ℤ`-linear with respect to scalar multiplication. -/
@[grind =] theorem permActWeight_smul (w : Equiv.Perm (Fin n)) (z : ℤ) (μ : Fin n → ℤ) :
    permActWeight w (z • μ) = z • permActWeight w μ := by ext k; simp
@[simp, grind =] theorem permActWeight_single (w : Equiv.Perm (Fin n)) (r : Fin n) (c : ℤ) :
    permActWeight w (Pi.single r c) = Pi.single (w r) c := by
  ext k
  have hiff : w⁻¹ k = r ↔ k = w r :=
    ⟨fun h ↦ by rw [← h]; exact (w.apply_symm_apply k).symm,
     fun h ↦ by rw [h]; exact w.symm_apply_apply r⟩
  simp only [permActWeight_apply, Pi.single_apply, hiff]
@[simp, grind =] theorem permActWeight_transposition_transposition (i : Fin (n - 1))
    (μ : Fin n → ℤ) : permActWeight (transposition i) (permActWeight (transposition i) μ) = μ := by
  rw [← permActWeight_mul, transposition_mul_self, permActWeight_one]
/-- Evaluation of `permActWeight (transposition i) μ` on coordinate `k`. -/
theorem permActWeight_transposition (i : Fin (n - 1)) (μ : Fin n → ℤ) (k : Fin n) :
    permActWeight (transposition i) μ k = μ (transposition i k) := by
  rw [permActWeight_apply, inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
/-- `permActWeight w` bundled as an additive group automorphism of `Fin n → ℤ`. -/
def permActWeightEquiv (w : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun := permActWeight w
  invFun := permActWeight w⁻¹
  left_inv μ := by rw [← permActWeight_mul, inv_mul_cancel, permActWeight_one]
  right_inv μ := by rw [← permActWeight_mul, mul_inv_cancel, permActWeight_one]
  map_add' := permActWeight_add w
@[simp, grind =] theorem permActWeightEquiv_apply (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    permActWeightEquiv w μ = permActWeight w μ := (rfl)
@[simp, grind =] theorem permActWeightEquiv_symm (w : Equiv.Perm (Fin n)) :
    (permActWeightEquiv w).symm = permActWeightEquiv w⁻¹ := by ext μ k; simp [permActWeightEquiv]
/-- Standard $S_n$-invariant Euclidean pairing $\langle \mu, \nu \rangle = \sum_k \mu_k \nu_k$. -/
def weightDot (μ ν : Fin n → ℤ) : ℤ := ∑ k : Fin n, μ k * ν k
/-- Definitional sum formula for `weightDot`. -/
theorem weightDot_def (μ ν : Fin n → ℤ) : weightDot μ ν = ∑ k : Fin n, μ k * ν k := (rfl)
/-- Symmetry of `weightDot`. -/
theorem weightDot_comm (μ ν : Fin n → ℤ) : weightDot μ ν = weightDot ν μ :=
  Finset.sum_congr rfl fun k _ ↦ mul_comm (μ k) (ν k)
@[simp, grind =] theorem weightDot_add_left (μ₁ μ₂ ν : Fin n → ℤ) :
    weightDot (μ₁ + μ₂) ν = weightDot μ₁ ν + weightDot μ₂ ν := by
  simp only [weightDot_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem weightDot_sub_left (μ₁ μ₂ ν : Fin n → ℤ) :
    weightDot (μ₁ - μ₂) ν = weightDot μ₁ ν - weightDot μ₂ ν := by
  simp only [weightDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] theorem weightDot_single_right (μ : Fin n → ℤ) (r : Fin n) (c : ℤ) :
    weightDot μ (Pi.single r c) = μ r * c := by
  simp [weightDot_def, Pi.single_apply]
/-- $S_n$-invariance of the standard pairing `weightDot`. -/
theorem weightDot_permActWeight (w : Equiv.Perm (Fin n)) (μ ν : Fin n → ℤ) :
    weightDot (permActWeight w μ) (permActWeight w ν) = weightDot μ ν := by
  simpa only [weightDot_def, permActWeight_apply] using Equiv.sum_comp w⁻¹ (fun k ↦ μ k * ν k)
/-- The $i$-th type-$A_{n-1}$ simple root $\alpha_i = \varepsilon_i - \varepsilon_{i+1}$. -/
def simpleRoot (i : Fin (n - 1)) : Fin n → ℤ :=
  Pi.single (strand i) 1 - Pi.single (strandSucc i) 1
/-- Definitional formula for `simpleRoot`. -/
theorem simpleRoot_def (i : Fin (n - 1)) :
    simpleRoot i = Pi.single (strand i) 1 - Pi.single (strandSucc i) 1 := (rfl)
/-- Every simple root is nonzero. -/
theorem simpleRoot_ne_zero (i : Fin (n - 1)) : simpleRoot i ≠ 0 := fun h ↦ by
  have hk := congrFun h (strand i)
  simp [simpleRoot_def, Pi.single_eq_of_ne (strand_ne_strandSucc i)] at hk
@[simp, grind =] theorem weightDot_simpleRoot (μ : Fin n → ℤ) (i : Fin (n - 1)) :
    weightDot μ (simpleRoot i) = μ (strand i) - μ (strandSucc i) := by
  rw [simpleRoot_def, weightDot_comm, weightDot_sub_left, weightDot_comm _ μ, weightDot_comm _ μ,
    weightDot_single_right, weightDot_single_right]; ring
/-- Reflection formula: $s_i \mu = \mu - \langle \mu, \alpha_i \rangle \alpha_i$. -/
theorem permActWeight_transposition_eq (μ : Fin n → ℤ) (i : Fin (n - 1)) :
    permActWeight (transposition i) μ = μ - weightDot μ (simpleRoot i) • simpleRoot i := by
  ext k
  rw [permActWeight_transposition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weightDot_simpleRoot,
    simpleRoot_def, Pi.sub_apply]
  by_cases h1 : k = strand i
  · subst h1; simp [Pi.single_eq_of_ne (strand_ne_strandSucc i)]
  · by_cases h2 : k = strandSucc i
    · subst h2; simp [Pi.single_eq_of_ne (strand_ne_strandSucc i).symm]
    · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
@[simp, grind =] theorem permActWeight_transposition_simpleRoot_self (i : Fin (n - 1)) :
    permActWeight (transposition i) (simpleRoot i) = -simpleRoot i := by simp [simpleRoot_def]
/-- For adjacent simple roots ($|i - j| = 1$), $s_i \alpha_j = \alpha_i + \alpha_j$. -/
theorem permActWeight_transposition_simpleRoot_of_adj {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    permActWeight (transposition i) (simpleRoot j) = simpleRoot i + simpleRoot j := by
  ext k
  rw [permActWeight_transposition_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    weightDot_simpleRoot, simpleRoot_def, simpleRoot_def]
  rcases h with h | h
  · have h1 := strand_eq_strandSucc_of_succ h
    have h3 : strandSucc i ≠ strandSucc j := h1 ▸ strand_ne_strandSucc j
    simp [h1, Pi.single_eq_of_ne (strand_ne_strandSucc i),
      Pi.single_eq_of_ne (strand_ne_strandSucc_of_succ h), Pi.single_eq_of_ne h3]
  · have h1 := strand_eq_strandSucc_of_succ h
    have h3 : strandSucc j ≠ strandSucc i := h1 ▸ strand_ne_strandSucc i
    simp [h1, Pi.single_eq_of_ne (strand_ne_strandSucc j).symm,
      Pi.single_eq_of_ne (strand_ne_strandSucc_of_succ h).symm, Pi.single_eq_of_ne h3.symm]
/-- The sum of two adjacent simple roots is nonzero. -/
theorem simpleRoot_add_ne_zero_of_adj {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : simpleRoot i + simpleRoot j ≠ 0 := fun hz ↦ by
  have h1 := congrArg (permActWeight (transposition i))
    ((permActWeight_transposition_simpleRoot_of_adj h).trans hz)
  rw [permActWeight_transposition_transposition, permActWeight_zero] at h1
  exact simpleRoot_ne_zero j h1
/-- Distant simple roots ($|i - j| \ge 2$) are fixed by each other's simple reflection. -/
theorem permActWeight_transposition_simpleRoot_of_distant {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    permActWeight (transposition i) (simpleRoot j) = simpleRoot j := by
  have hnd := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨_, h1, h2⟩, ⟨h3, h4⟩, _⟩
  rw [permActWeight_transposition_eq, weightDot_simpleRoot, simpleRoot_def]
  simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
/-- Any permutation in the standard parabolic subgroup generated by simple reflections fixing `μ`
fixes `μ`. -/
theorem permActWeight_eq_self_of_mem_parabolic {μ : Fin n → ℤ} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic {i | weightDot μ (simpleRoot i) = 0}) :
    permActWeight w μ = μ := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_wordProd_eq_of_mem_parabolic hw
  clear hw; induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [wordProd_cons, permCoxeterSystem_simple, permActWeight_mul,
      ih fun j hj ↦ hω j (List.mem_cons_of_mem i hj), permActWeight_transposition_eq,
      show weightDot μ (simpleRoot i) = 0 from hω i (List.mem_cons_self ..), zero_smul, sub_zero]
/-- For an antitone (dominant) weight `μ`, the stabilizer of `μ` in $S_n$ is precisely the
standard parabolic subgroup generated by $\{s_i : \langle \mu, \alpha_i \rangle = 0\}$. -/
theorem permActWeight_eq_self_iff_mem_parabolic_of_antitone {μ : Fin n → ℤ} (hμ : Antitone μ)
    {w : Equiv.Perm (Fin n)} :
    permActWeight w μ = μ ↔
      w ∈ (permCoxeterSystem n).parabolic {i | weightDot μ (simpleRoot i) = 0} := by
  refine ⟨fun hw ↦ ?_, permActWeight_eq_self_of_mem_parabolic⟩
  induction hk : (permCoxeterSystem n).length w using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases h1 : w = 1
    · rw [h1]; exact one_mem _
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one h1
    have hle1 : μ (strandSucc i) ≤ μ (strand i) := hμ (Fin.le_def.mpr (by simp))
    have hle2 : μ (strand i) ≤ μ (strandSucc i) := by
      have := hμ (isLeftDescent_permCoxeterSystem_iff.mp hi).le
      rwa [← permActWeight_apply w μ (strand i), ← permActWeight_apply w μ (strandSucc i), hw]
        at this
    have heq : weightDot μ (simpleRoot i) = 0 := by rw [weightDot_simpleRoot]; omega
    have hw' : permActWeight (transposition i * w) μ = μ := by
      rw [permActWeight_mul, hw, permActWeight_transposition_eq, heq, zero_smul, sub_zero]
    have hsi : transposition i ∈
        (permCoxeterSystem n).parabolic {j | weightDot μ (simpleRoot j) = 0} := by
      rw [← permCoxeterSystem_simple]; exact (permCoxeterSystem n).simple_mem_parabolic heq
    have hmul := mul_mem hsi (ih _ (by rw [← hk, ← permCoxeterSystem_simple]; exact hi) hw' rfl)
    rwa [← mul_assoc, transposition_mul_self, one_mul] at hmul
end WeightLattice

/-! ### 2. $S_n$-Action and Division-Free Lusztig Divided Differences on Laurent Polynomials -/

section LaurentDiff
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {n : ℕ}
variable (R) in
/-- The `R`-algebra automorphism of `AddMonoidAlgebra R (Fin n → ℤ)` induced by
`permActWeight w` on exponents. -/
noncomputable def permActLaurent (w : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra R (Fin n → ℤ) ≃ₐ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  AddMonoidAlgebra.domCongr R R (permActWeightEquiv w)
@[simp, grind =] theorem permActLaurent_single (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) (r : R) :
    permActLaurent R w (single μ r) = single (permActWeight w μ) r := by simp [permActLaurent]
@[simp, grind =] theorem permActLaurent_one :
    permActLaurent R (1 : Equiv.Perm (Fin n)) = AlgEquiv.refl :=
  AlgEquiv.ext fun f ↦ by
    induction f using AddMonoidAlgebra.induction with
    | zero => simp | single_add μ r g _ _ ih => simp [ih]
/-- Multiplicativity of `permActLaurent`. -/
theorem permActLaurent_mul (w₁ w₂ : Equiv.Perm (Fin n)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (w₁ * w₂) f = permActLaurent R w₁ (permActLaurent R w₂ f) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp | single_add μ r g _ _ ih => simp [permActWeight_mul, ih]
@[simp, grind =] theorem permActLaurent_transposition_transposition (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (transposition i) (permActLaurent R (transposition i) f) = f := by
  rw [← permActLaurent_mul, transposition_mul_self, permActLaurent_one]; rfl
/-- Left multiplication by `1 - single α 1` is injective on `AddMonoidAlgebra R (Fin n → ℤ)`
whenever `α ≠ 0`, over every commutative ring `R`. -/
theorem mul_left_cancel_one_sub_single {α : Fin n → ℤ} (hα : α ≠ 0)
    {f g : AddMonoidAlgebra R (Fin n → ℤ)}
    (h : (1 - single α (1 : R)) * f = (1 - single α (1 : R)) * g) : f = g := by
  suffices ∀ x : AddMonoidAlgebra R (Fin n → ℤ), (1 - single α (1 : R)) * x = 0 → x = 0 from
    sub_eq_zero.mp (this (f - g) (by rw [mul_sub, h, sub_self]))
  intro x hx; by_contra hx0
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℤ, x.coeff μ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx0 (AddMonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have hstep : ∀ ν : Fin n → ℤ, x.coeff (ν + α) = x.coeff ν := fun ν ↦ by
    have hc := congrArg (fun z : AddMonoidAlgebra R (Fin n → ℤ) ↦ z.coeff (α + ν)) hx
    simpa [sub_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single_mul_add,
      sub_eq_zero, add_comm] using hc
  have hpow : ∀ k : ℕ, x.coeff (μ + (k : ℤ) • α) = x.coeff μ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd : μ + ((k + 1 : ℕ) : ℤ) • α = (μ + (k : ℤ) • α) + α := by
        ext r; simp [add_mul, add_assoc]
      rw [hadd, hstep, ih]
  obtain ⟨r, hr⟩ : ∃ r : Fin n, α r ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  have hinj : Function.Injective (fun k : ℕ ↦ μ + (k : ℤ) • α) := fun k₁ k₂ hk ↦ by
    have hkr := congrFun hk r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hkr
    exact Int.ofNat.inj (mul_right_cancel₀ hr hkr)
  refine (Set.infinite_range_of_injective hinj) ((Finset.finite_toSet x.coeff.support).subset ?_)
  rintro _ ⟨k, rfl⟩
  exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by rw [hpow k]; exact hμ))
variable (R) in
/-- The **division-free Lusztig divided-difference operator**
$\Delta_i(f) = (f - s_i f) / (1 - X^{\alpha_i})$ on `AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def lusztigDiff (i : Fin (n - 1)) :
    AddMonoidAlgebra R (Fin n → ℤ) →ₗ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  (Finsupp.linearCombination R fun μ : Fin n → ℤ ↦
    let m := weightDot μ (simpleRoot i)
    if 0 < m then
      -∑ j ∈ Finset.range m.toNat, single (μ - ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R)
    else if m < 0 then
      ∑ j ∈ Finset.range (-m).toNat, single (μ + ((j : ℕ) : ℤ) • simpleRoot i) (1 : R)
    else 0).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
private theorem lusztigDiff_single_one_def (i : Fin (n - 1)) (μ : Fin n → ℤ) :
    lusztigDiff R i (single μ 1) =
      let m := weightDot μ (simpleRoot i)
      if 0 < m then
        -∑ j ∈ Finset.range m.toNat, single (μ - ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R)
      else if m < 0 then
        ∑ j ∈ Finset.range (-m).toNat, single (μ + ((j : ℕ) : ℤ) • simpleRoot i) (1 : R)
      else 0 := by simp [lusztigDiff]
/-- Fundamental defining identity: $(1 - X^{\alpha_i}) \Delta_i(f) = f - s_i(f)$. -/
theorem one_sub_simpleRoot_mul_lusztigDiff (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    (1 - single (simpleRoot i) (1 : R)) * lusztigDiff R i f =
      f - permActLaurent R (transposition i) f := by
  have hlin : (LinearMap.mulLeft R (1 - single (simpleRoot i) (1 : R))).comp (lusztigDiff R i) =
      LinearMap.id - (permActLaurent R (transposition i)).toLinearMap := by
    refine AddMonoidAlgebra.lhom_ext' fun μ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, LinearMap.mulLeft_apply,
      LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply, permActLaurent_single,
      lusztigDiff_single_one_def]
    by_cases hpos : 0 < weightDot μ (simpleRoot i)
    · simp only [hpos, ↓reduceIte]
      rw [mul_neg, sub_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      have hterm : ∀ j : ℕ,
          -(single (μ - ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R) -
            single (simpleRoot i) (1 : R) *
              single (μ - ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R)) =
          single (μ - (j : ℤ) • simpleRoot i) (1 : R) -
            single (μ - ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R) := fun j ↦ by
        rw [neg_sub, AddMonoidAlgebra.single_mul_single, one_mul]; congr 2; ext k; simp; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun j ↦ single (μ - (j : ℤ) • simpleRoot i) (1 : R)),
        Nat.cast_zero, zero_smul, sub_zero, Int.toNat_of_nonneg hpos.le,
        permActWeight_transposition_eq]
    · by_cases hneg : weightDot μ (simpleRoot i) < 0
      · simp only [hpos, hneg, ↓reduceIte]
        rw [sub_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : ℕ,
            single (simpleRoot i) (1 : R) * single (μ + ((j : ℕ) : ℤ) • simpleRoot i) (1 : R) =
            single (μ + ((j + 1 : ℕ) : ℤ) • simpleRoot i) (1 : R) := fun j ↦ by
          rw [AddMonoidAlgebra.single_mul_single, one_mul]; congr 1; ext k; simp; ring
        simp_rw [hterm]
        rw [Finset.sum_range_sub' (fun j ↦ single (μ + (j : ℤ) • simpleRoot i) (1 : R)),
          Nat.cast_zero, zero_smul, add_zero, Int.toNat_of_nonneg (by omega), neg_smul,
          ← sub_eq_add_neg, permActWeight_transposition_eq]
      · have hm0 : weightDot μ (simpleRoot i) = 0 := by omega
        simp only [hpos, hneg, ↓reduceIte, mul_zero]
        rw [permActWeight_transposition_eq, hm0, zero_smul, sub_zero, sub_self]
  exact LinearMap.congr_fun hlin f
@[simp, grind =] theorem lusztigDiff_one (i : Fin (n - 1)) :
    lusztigDiff R i (1 : AddMonoidAlgebra R (Fin n → ℤ)) = 0 :=
  mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) <| by
    rw [one_sub_simpleRoot_mul_lusztigDiff, map_one, sub_self, mul_zero]
/-- **Twisted Leibniz rule**: $\Delta_i(fg) = \Delta_i(f) g + s_i(f) \Delta_i(g)$. -/
theorem lusztigDiff_mul (i : Fin (n - 1)) (f g : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (f * g) =
      lusztigDiff R i f * g + permActLaurent R (transposition i) f * lusztigDiff R i g := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have hf := one_sub_simpleRoot_mul_lusztigDiff (R := R) i f
  have hg := one_sub_simpleRoot_mul_lusztigDiff (R := R) i g
  rw [one_sub_simpleRoot_mul_lusztigDiff, mul_add, ← mul_assoc, hf, mul_left_comm, hg, map_mul]
  ring
@[simp, grind =] theorem lusztigDiff_permAct (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (permActLaurent R (transposition i) f) = -lusztigDiff R i f :=
  mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) <| by
    rw [one_sub_simpleRoot_mul_lusztigDiff, permActLaurent_transposition_transposition, mul_neg,
      one_sub_simpleRoot_mul_lusztigDiff, neg_sub]
/-- Action of $s_i$ on $\Delta_i$: $s_i(\Delta_i f) = X^{\alpha_i} \Delta_i(f)$. -/
theorem permAct_lusztigDiff (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (transposition i) (lusztigDiff R i f) =
      single (simpleRoot i) (1 : R) * lusztigDiff R i f := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have hact := congrArg (permActLaurent R (transposition i))
    (one_sub_simpleRoot_mul_lusztigDiff (R := R) i f)
  simp only [map_mul, map_sub, map_one, permActLaurent_single,
    permActWeight_transposition_simpleRoot_self, permActLaurent_transposition_transposition] at hact
  have hu : single (simpleRoot i) (1 : R) * (1 - single (-simpleRoot i) (1 : R)) =
      -(1 - single (simpleRoot i) (1 : R)) := by
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, neg_sub]
  have hmul := congrArg (single (simpleRoot i) (1 : R) * ·) hact
  rw [← mul_assoc, hu, neg_mul, neg_eq_iff_eq_neg] at hmul
  rw [hmul, ← mul_neg, neg_sub, ← one_sub_simpleRoot_mul_lusztigDiff, mul_left_comm]
@[simp, grind =] theorem lusztigDiff_lusztigDiff (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (lusztigDiff R i f) = lusztigDiff R i f :=
  mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) <| by
    rw [one_sub_simpleRoot_mul_lusztigDiff, permAct_lusztigDiff, sub_mul, one_mul]
/-- Anticommutator: $\Delta_i(s_i f) + s_i(\Delta_i f) = s_i f - f$. -/
theorem lusztigDiff_permAct_add_permAct_lusztigDiff (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (permActLaurent R (transposition i) f) +
      permActLaurent R (transposition i) (lusztigDiff R i f) =
      permActLaurent R (transposition i) f - f := by
  rw [lusztigDiff_permAct, permAct_lusztigDiff]
  have h := one_sub_simpleRoot_mul_lusztigDiff (R := R) i f
  rw [sub_mul, one_mul] at h; linear_combination -h
/-- Evaluation of `lusztigDiff i` on a monomial with $\langle \mu, \alpha_i \rangle = 0$. -/
theorem lusztigDiff_single_of_weightDot_eq_zero {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = 0) : lusztigDiff R i (single μ (1 : R)) = 0 := by
  rw [lusztigDiff_single_one_def]; simp [h]
/-- Evaluation of `lusztigDiff i` on a monomial with $\langle \mu, \alpha_i \rangle = 1$. -/
theorem lusztigDiff_single_of_weightDot_eq_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = 1) :
    lusztigDiff R i (single μ (1 : R)) = -single (permActWeight (transposition i) μ) (1 : R) := by
  rw [lusztigDiff_single_one_def, permActWeight_transposition_eq]; simp [h]
/-- Evaluation of `lusztigDiff i` on a monomial with $\langle \mu, \alpha_i \rangle = -1$. -/
theorem lusztigDiff_single_of_weightDot_eq_neg_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = -1) :
    lusztigDiff R i (single μ (1 : R)) = single μ (1 : R) := by
  rw [lusztigDiff_single_one_def]; simp [h]
private theorem lusztigDiff_permAct_of_distant {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (permActLaurent R (transposition j) f) =
      permActLaurent R (transposition j) (lusztigDiff R i f) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have hsj : permActLaurent R (transposition j) (1 - single (simpleRoot i) (1 : R)) =
      1 - single (simpleRoot i) (1 : R) := by
    simp [permActWeight_transposition_simpleRoot_of_distant h.symm]
  rw [one_sub_simpleRoot_mul_lusztigDiff, ← hsj, ← map_mul, one_sub_simpleRoot_mul_lusztigDiff,
    map_sub, ← permActLaurent_mul, ← permActLaurent_mul, transposition_mul_transposition_comm h]
private theorem lusztigDiff_comm_of_distant {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (lusztigDiff R j f) = lusztigDiff R j (lusztigDiff R i f) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero j) ?_
  have hcomm : permActLaurent R (transposition i) (permActLaurent R (transposition j) f) =
      permActLaurent R (transposition j) (permActLaurent R (transposition i) f) := by
    rw [← permActLaurent_mul, ← permActLaurent_mul, transposition_mul_transposition_comm h]
  have h1 : (1 - single (simpleRoot j) (1 : R)) *
      ((1 - single (simpleRoot i) (1 : R)) * lusztigDiff R i (lusztigDiff R j f)) =
      f - permActLaurent R (transposition j) f - permActLaurent R (transposition i) f +
        permActLaurent R (transposition j) (permActLaurent R (transposition i) f) := by
    rw [one_sub_simpleRoot_mul_lusztigDiff, mul_sub, one_sub_simpleRoot_mul_lusztigDiff,
      ← lusztigDiff_permAct_of_distant h.symm, one_sub_simpleRoot_mul_lusztigDiff]; ring
  have h2 : (1 - single (simpleRoot j) (1 : R)) *
      ((1 - single (simpleRoot i) (1 : R)) * lusztigDiff R j (lusztigDiff R i f)) =
      f - permActLaurent R (transposition i) f - permActLaurent R (transposition j) f +
        permActLaurent R (transposition i) (permActLaurent R (transposition j) f) := by
    rw [mul_left_comm, one_sub_simpleRoot_mul_lusztigDiff, mul_sub,
      one_sub_simpleRoot_mul_lusztigDiff, ← lusztigDiff_permAct_of_distant h,
      one_sub_simpleRoot_mul_lusztigDiff]; ring
  rw [h1, h2, hcomm]; ring
private theorem permAct_permAct_lusztigDiff_of_adj {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (transposition i) (permActLaurent R (transposition j) (lusztigDiff R i f)) =
      lusztigDiff R j
        (permActLaurent R (transposition i) (permActLaurent R (transposition j) f)) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero j) ?_
  have hroot : permActWeight (transposition i) (permActWeight (transposition j) (simpleRoot i)) =
      simpleRoot j := by
    rw [permActWeight_transposition_simpleRoot_of_adj h.symm, permActWeight_add,
      permActWeight_transposition_simpleRoot_self, permActWeight_transposition_simpleRoot_of_adj h]
    abel
  have hd : permActLaurent R (transposition i)
      (permActLaurent R (transposition j) (1 - single (simpleRoot i) (1 : R))) =
      1 - single (simpleRoot j) (1 : R) := by simp [hroot]
  rw [one_sub_simpleRoot_mul_lusztigDiff, ← hd, ← map_mul, ← map_mul,
    one_sub_simpleRoot_mul_lusztigDiff, map_sub, map_sub, ← permActLaurent_mul,
    ← permActLaurent_mul, ← permActLaurent_mul, ← permActLaurent_mul, ← mul_assoc,
    transposition_braid h]
private theorem one_sub_adj_mul_permAct_lusztigDiff {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (g : AddMonoidAlgebra R (Fin n → ℤ)) :
    (1 - single (simpleRoot i + simpleRoot j) (1 : R)) *
        permActLaurent R (transposition i) (lusztigDiff R j g) =
      permActLaurent R (transposition i) g -
        permActLaurent R (transposition i) (permActLaurent R (transposition j) g) := by
  have hsi : permActLaurent R (transposition i) (1 - single (simpleRoot j) (1 : R)) =
      1 - single (simpleRoot i + simpleRoot j) (1 : R) := by
    simp [permActWeight_transposition_simpleRoot_of_adj h]
  rw [← hsi, ← map_mul, one_sub_simpleRoot_mul_lusztigDiff, map_sub]
private theorem permAct_lusztigDiff_permAct_of_adj {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (transposition i) (lusztigDiff R j (permActLaurent R (transposition i) f)) =
      permActLaurent R (transposition j)
        (lusztigDiff R i (permActLaurent R (transposition j) f)) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_add_ne_zero_of_adj h) ?_
  rw [one_sub_adj_mul_permAct_lusztigDiff h, add_comm (simpleRoot i),
    one_sub_adj_mul_permAct_lusztigDiff h.symm, permActLaurent_transposition_transposition,
    permActLaurent_transposition_transposition, ← permActLaurent_mul, ← permActLaurent_mul,
    ← permActLaurent_mul, ← permActLaurent_mul, transposition_braid h]
private theorem lusztigDiff_braid_mid {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    permActLaurent R (transposition i) (lusztigDiff R j (permActLaurent R (transposition i) f)) +
      lusztigDiff R i (lusztigDiff R j (permActLaurent R (transposition i) f)) +
      permActLaurent R (transposition i) (lusztigDiff R j (lusztigDiff R i f)) =
      lusztigDiff R j (permActLaurent R (transposition i) (lusztigDiff R j f)) := by
  set u := single (simpleRoot i) (1 : R); set v := single (simpleRoot j) (1 : R)
  set w := single (simpleRoot i + simpleRoot j) (1 : R)
  set si := permActLaurent R (transposition i); set sj := permActLaurent R (transposition j)
  set di := lusztigDiff R i; set dj := lusztigDiff R j
  have hw : u * v = w := by simp [u, v, w, AddMonoidAlgebra.single_mul_single]
  have hbraid : si (sj (si f)) = sj (si (sj f)) := by
    simp only [si, sj, ← permActLaurent_mul, ← mul_assoc, transposition_braid h]
  have h1 : (1 - w) * si (dj (si f)) = f - si (sj (si f)) := by
    simpa [si, sj, dj, w] using one_sub_adj_mul_permAct_lusztigDiff (R := R) h (si f)
  have h2 : (1 - u) * (1 - v) * (1 - w) * di (dj (si f)) =
      (1 - w) * (si f - sj (si f)) - (1 - v) * (f - si (sj (si f))) := by
    rw [show (1 - u) * (1 - v) * (1 - w) * di (dj (si f)) =
      (1 - v) * (1 - w) * ((1 - u) * di (dj (si f))) by ring, one_sub_simpleRoot_mul_lusztigDiff]
    rw [show (1 - v) * (1 - w) * (dj (si f) - si (dj (si f))) =
      (1 - w) * ((1 - v) * dj (si f)) - (1 - v) * ((1 - w) * si (dj (si f))) by ring,
      one_sub_simpleRoot_mul_lusztigDiff, h1]
  have h3 : (1 - u) * (1 - v) * (1 - w) * si (dj (di f)) =
      (1 - v) * u * (f - si f) - (1 - u) * (si (sj f) - sj (si (sj f))) := by
    rw [mul_assoc, one_sub_adj_mul_permAct_lusztigDiff h, permAct_lusztigDiff,
      permAct_permAct_lusztigDiff_of_adj h,
      show (1 - u) * (1 - v) * (u * di f - dj (si (sj f))) =
        (1 - v) * u * ((1 - u) * di f) - (1 - u) * ((1 - v) * dj (si (sj f))) by ring,
      one_sub_simpleRoot_mul_lusztigDiff, one_sub_simpleRoot_mul_lusztigDiff]
  have hb : (1 - u) * sj (si (dj f)) = sj (si f) - sj (si (sj f)) := by
    rw [permAct_permAct_lusztigDiff_of_adj h.symm, one_sub_simpleRoot_mul_lusztigDiff,
      ← permActLaurent_mul, ← permActLaurent_mul, ← permActLaurent_mul, ← permActLaurent_mul,
      ← mul_assoc, transposition_braid h]
  have hrhs : (1 - u) * (1 - v) * (1 - w) * dj (si (dj f)) =
      (1 - u) * (si f - si (sj f)) - (1 - w) * (sj (si f) - sj (si (sj f))) := by
    rw [show (1 - u) * (1 - v) * (1 - w) * dj (si (dj f)) =
      (1 - u) * (1 - w) * ((1 - v) * dj (si (dj f))) by ring, one_sub_simpleRoot_mul_lusztigDiff,
      show (1 - u) * (1 - w) * (si (dj f) - sj (si (dj f))) =
        (1 - u) * ((1 - w) * si (dj f)) - (1 - w) * ((1 - u) * sj (si (dj f))) by ring,
      one_sub_adj_mul_permAct_lusztigDiff h, hb]
  refine mul_left_cancel_one_sub_single (simpleRoot_add_ne_zero_of_adj h)
    (mul_left_cancel_one_sub_single (simpleRoot_ne_zero j)
      (mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_))
  rw [show (1 - u) * ((1 - v) * ((1 - w) * (si (dj (si f)) + di (dj (si f)) + si (dj (di f))))) =
      (1 - u) * (1 - v) * ((1 - w) * si (dj (si f))) +
        (1 - u) * (1 - v) * (1 - w) * di (dj (si f)) +
        (1 - u) * (1 - v) * (1 - w) * si (dj (di f)) by ring,
    show (1 - u) * ((1 - v) * ((1 - w) * dj (si (dj f)))) =
      (1 - u) * (1 - v) * (1 - w) * dj (si (dj f)) by ring,
    h1, h2, h3, hrhs, hbraid, ← hw]; ring
private theorem denom_mul_lusztigDiff_braid {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    (1 - single (simpleRoot i) (1 : R)) * (1 - single (simpleRoot j) (1 : R)) *
      (1 - single (simpleRoot i + simpleRoot j) (1 : R)) *
      lusztigDiff R i (lusztigDiff R j (lusztigDiff R i f)) =
      f - permActLaurent R (transposition i) f - permActLaurent R (transposition j) f +
        permActLaurent R (transposition j) (permActLaurent R (transposition i) f) +
        permActLaurent R (transposition i) (permActLaurent R (transposition j) f) -
        permActLaurent R (transposition i)
          (permActLaurent R (transposition j) (permActLaurent R (transposition i) f)) := by
  set u := single (simpleRoot i) (1 : R); set v := single (simpleRoot j) (1 : R)
  set w := single (simpleRoot i + simpleRoot j) (1 : R)
  set si := permActLaurent R (transposition i); set sj := permActLaurent R (transposition j)
  set di := lusztigDiff R i; set dj := lusztigDiff R j
  have hw : u * v = w := by simp [u, v, w, AddMonoidAlgebra.single_mul_single]
  have hbraid : si (sj (si f)) = sj (si (sj f)) := by
    simp only [si, sj, ← permActLaurent_mul, ← mul_assoc, transposition_braid h]
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have h1 : (1 - u) * (1 - v) * (1 - w) * di (dj (di f)) =
      (1 - w) * (di f - sj (di f)) - (1 - v) * (si (di f) - si (sj (di f))) := by
    rw [show (1 - u) * (1 - v) * (1 - w) * di (dj (di f)) =
      (1 - v) * (1 - w) * ((1 - u) * di (dj (di f))) by ring, one_sub_simpleRoot_mul_lusztigDiff,
      show (1 - v) * (1 - w) * (dj (di f) - si (dj (di f))) =
        (1 - w) * ((1 - v) * dj (di f)) - (1 - v) * ((1 - w) * si (dj (di f))) by ring,
      one_sub_simpleRoot_mul_lusztigDiff, one_sub_adj_mul_permAct_lusztigDiff h]
  have ha : (1 - w) * sj (di f) = sj f - sj (si f) := by
    simpa [w, sj, di, add_comm] using one_sub_adj_mul_permAct_lusztigDiff (R := R) h.symm f
  have hb : (1 - v) * si (sj (di f)) = si (sj f) - sj (si (sj f)) := by
    rw [permAct_permAct_lusztigDiff_of_adj h, one_sub_simpleRoot_mul_lusztigDiff]
  rw [h1, permAct_lusztigDiff,
    show (1 - u) * ((1 - w) * (di f - sj (di f)) - (1 - v) * (u * di f - si (sj (di f)))) =
      (1 - w) * ((1 - u) * di f) - (1 - u) * ((1 - w) * sj (di f)) -
        (1 - v) * u * ((1 - u) * di f) + (1 - u) * ((1 - v) * si (sj (di f))) by ring,
    one_sub_simpleRoot_mul_lusztigDiff, ha, hb, hbraid, ← hw]; ring
/-- Braid relation for `lusztigDiff`: $\Delta_i \Delta_j \Delta_i = \Delta_j \Delta_i \Delta_j$
whenever $|i - j| = 1$. -/
theorem lusztigDiff_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    lusztigDiff R i (lusztigDiff R j (lusztigDiff R i f)) =
      lusztigDiff R j (lusztigDiff R i (lusztigDiff R j f)) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_add_ne_zero_of_adj h)
    (mul_left_cancel_one_sub_single (simpleRoot_ne_zero j)
      (mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_))
  have hl := denom_mul_lusztigDiff_braid (R := R) h f
  have hr := denom_mul_lusztigDiff_braid (R := R) h.symm f
  have hbraid : permActLaurent R (transposition i)
        (permActLaurent R (transposition j) (permActLaurent R (transposition i) f)) =
      permActLaurent R (transposition j)
        (permActLaurent R (transposition i) (permActLaurent R (transposition j) f)) := by
    simp only [← permActLaurent_mul, ← mul_assoc, transposition_braid h]
  rw [add_comm (simpleRoot j)] at hr
  linear_combination hl - hr - hbraid
end LaurentDiff

/-! ### 3. Presentation, Universal Property, and Subalgebra Embeddings -/

namespace AffineGL
/-- Generators of `AffineGL R t n`: finite Hecke generators `T i` and Laurent generators
`X j`, `Xinv j`. -/
inductive Gen (n : ℕ) : Type
  | T (i : Fin (n - 1)) | X (j : Fin n) | Xinv (j : Fin n)
/-- Defining relations of `AffineGL R t n` on `FreeAlgebra R (AffineGL.Gen n)`. -/
inductive Rel (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ) :
    FreeAlgebra R (Gen n) → FreeAlgebra R (Gen n) → Prop
  | T_mul_self (i : Fin (n - 1)) :
      Rel R t n (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T i))
        (((t : R) - 1) • FreeAlgebra.ι R (.T i) + algebraMap R _ (t : R))
  | T_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      Rel R t n (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i))
        (FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j))
  | T_distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      Rel R t n (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.T j))
        (FreeAlgebra.ι R (.T j) * FreeAlgebra.ι R (.T i))
  | X_mul_Xinv (j : Fin n) : Rel R t n (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R (.Xinv j)) 1
  | Xinv_mul_X (j : Fin n) : Rel R t n (FreeAlgebra.ι R (.Xinv j) * FreeAlgebra.ι R (.X j)) 1
  | X_comm (j k : Fin n) :
      Rel R t n (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R (.X k))
        (FreeAlgebra.ι R (.X k) * FreeAlgebra.ι R (.X j))
  | T_X_T (i : Fin (n - 1)) :
      Rel R t n (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.X (strand i)) * FreeAlgebra.ι R (.T i))
        ((t : R) • FreeAlgebra.ι R (.X (strandSucc i)))
  | T_X_comm (i : Fin (n - 1)) (j : Fin n) (h1 : j ≠ strand i) (h2 : j ≠ strandSucc i) :
      Rel R t n (FreeAlgebra.ι R (.T i) * FreeAlgebra.ι R (.X j))
        (FreeAlgebra.ι R (.X j) * FreeAlgebra.ι R (.T i))
end AffineGL

/-- The extended affine Hecke algebra of type $\mathrm{GL}_n$ over a commutative ring `R` with
unit parameter `t : Rˣ` in the $t$-convention. -/
@[expose] def AffineGL (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ) : Type _ :=
  RingQuot (AffineGL.Rel R t n)

namespace AffineGL

section Instances
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
/-- Ring structure on `AffineGL R t n`. -/
instance instRing : Ring (AffineGL R t n) := inferInstanceAs (Ring (RingQuot (Rel R t n)))
/-- Inhabited instance on `AffineGL R t n`. -/
instance instInhabited : Inhabited (AffineGL R t n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R t n)))
/-- Algebra structure on `AffineGL R t n` over any commutative semiring `S` under `R`. -/
instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (AffineGL R t n) := inferInstanceAs (Algebra S (RingQuot (Rel R t n)))
/-- Canonical `R`-algebra structure on `AffineGL R t n`. -/
instance instAlgebra : Algebra R (AffineGL R t n) := inferInstance
/-- Scalar tower compatibility for `AffineGL R t n`. -/
instance instIsScalarTower {S T : Type*} [CommSemiring S] [CommSemiring T] [SMul S T]
    [Algebra S R] [Algebra T R] [IsScalarTower S T R] : IsScalarTower S T (AffineGL R t n) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel R t n)))
/-- Commuting scalar actions on `AffineGL R t n`. -/
instance instSMulCommClass {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] : SMulCommClass S T (AffineGL R t n) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel R t n)))
end Instances

section Presentation
variable (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ)
/-- Canonical quotient `R`-algebra map from `FreeAlgebra R (AffineGL.Gen n)` onto
`AffineGL R t n`. -/
def mkAlgHom : FreeAlgebra R (Gen n) →ₐ[R] AffineGL R t n := RingQuot.mkAlgHom R (Rel R t n)
variable {R n}
/-- Finite Hecke generator $T_i$ of `AffineGL R t n`. -/
def T (i : Fin (n - 1)) : AffineGL R t n := mkAlgHom R t n (FreeAlgebra.ι R (.T i))
/-- Laurent generator $X_j$ of `AffineGL R t n`. -/
def X (j : Fin n) : AffineGL R t n := mkAlgHom R t n (FreeAlgebra.ι R (.X j))
private def Xinv (j : Fin n) : AffineGL R t n := mkAlgHom R t n (FreeAlgebra.ι R (.Xinv j))
variable {t}
@[simp, grind =] theorem mkAlgHom_ι_T (i : Fin (n - 1)) :
    mkAlgHom R t n (FreeAlgebra.ι R (.T i)) = T t i := (rfl)
@[simp, grind =] theorem mkAlgHom_ι_X (j : Fin n) :
    mkAlgHom R t n (FreeAlgebra.ι R (.X j)) = X t j := (rfl)
/-- The canonical quotient map `mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R t n) :=
  RingQuot.mkAlgHom_surjective R (Rel R t n)
/-- Elements related by `AffineGL.Rel` have equal images under `mkAlgHom`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra R (Gen n)} (h : Rel R t n x y) :
    mkAlgHom R t n x = mkAlgHom R t n y := RingQuot.mkAlgHom_rel R h
/-- Quadratic relation $T_i^2 = (t - 1) T_i + t$ in `AffineGL R t n`. -/
@[simp, grind =] theorem T_mul_self (i : Fin (n - 1)) :
    T t i * T t i = ((t : R) - 1) • T t i + algebraMap R (AffineGL R t n) (t : R) := by
  simpa only [map_mul, map_add, map_smul, AlgHom.commutes, mkAlgHom_ι_T] using
    mkAlgHom_rel (Rel.T_mul_self (R := R) (t := t) i)
/-- Adjacent finite generators satisfy $T_i T_j T_i = T_j T_i T_j$. -/
theorem T_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    T t i * T t j * T t i = T t j * T t i * T t j := by
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι_T] using mkAlgHom_rel (Rel.T_braid (R := R) (t := t) h)
  · simpa only [map_mul, mkAlgHom_ι_T] using (mkAlgHom_rel (Rel.T_braid (R := R) (t := t) h)).symm
/-- Distant finite generators commute: $T_i T_j = T_j T_i$ whenever $|i - j| \ge 2$. -/
theorem commute_T {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (T t i) (T t j) := by
  rw [commute_iff_eq]
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι_T] using mkAlgHom_rel (Rel.T_distant (R := R) (t := t) h)
  · simpa only [map_mul, mkAlgHom_ι_T] using (mkAlgHom_rel (Rel.T_distant (R := R) (t := t) h)).symm
/-- Any two Laurent generators `X t j` and `X t k` commute. -/
theorem commute_X (j k : Fin n) : Commute (X (R := R) t j) (X t k) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_X] using
    mkAlgHom_rel (Rel.X_comm (R := R) (t := t) j k)
/-- Braid-Laurent relation $T_i X_i T_i = t X_{i+1}$. -/
theorem T_mul_X_mul_T (i : Fin (n - 1)) :
    T t i * X t (strand i) * T t i = (t : R) • X t (strandSucc i) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι_T, mkAlgHom_ι_X] using
    mkAlgHom_rel (Rel.T_X_T (R := R) (t := t) i)
/-- Distant commutation between `T t i` and `X t j` when `j ∉ {strand i, strandSucc i}`. -/
theorem commute_T_X {i : Fin (n - 1)} {j : Fin n} (h1 : j ≠ strand i) (h2 : j ≠ strandSucc i) :
    Commute (T (R := R) t i) (X t j) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_T, mkAlgHom_ι_X] using
    mkAlgHom_rel (Rel.T_X_comm (R := R) (t := t) i j h1 h2)
variable (t) in
/-- The Laurent generator `X t j` bundled as a unit of `AffineGL R t n`. -/
def unitX (j : Fin n) : (AffineGL R t n)ˣ where
  val := X t j
  inv := Xinv t j
  val_inv := by
    simpa only [Xinv, map_mul, map_one, mkAlgHom_ι_X] using
      mkAlgHom_rel (Rel.X_mul_Xinv (R := R) (t := t) j)
  inv_val := by
    simpa only [Xinv, map_mul, map_one, mkAlgHom_ι_X] using
      mkAlgHom_rel (Rel.Xinv_mul_X (R := R) (t := t) j)
@[simp, grind =] theorem val_unitX (j : Fin n) : (unitX (R := R) t j : AffineGL R t n) = X t j :=
  (rfl)
/-- Every Laurent generator `X t j` is a unit of `AffineGL R t n`. -/
theorem isUnit_X (j : Fin n) : IsUnit (X (R := R) t j) := (unitX t j).isUnit
/-- The units `unitX t j` pairwise commute. -/
theorem commute_unitX (j k : Fin n) : Commute (unitX (R := R) t j) (unitX t k) :=
  Units.ext (commute_X j k)
/-- Universal property of `AffineGL R t n`. -/
def lift {A : Type*} [Semiring A] [Algebra R A]
    (fT : Fin (n - 1) → A) (fX fXinv : Fin n → A)
    (hTself : ∀ i, fT i * fT i = ((t : R) - 1) • fT i + algebraMap R A (t : R))
    (hTbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fT i * fT j * fT i = fT j * fT i * fT j)
    (hTdist : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j → fT i * fT j = fT j * fT i)
    (hXinvR : ∀ j, fX j * fXinv j = 1) (hXinvL : ∀ j, fXinv j * fX j = 1)
    (hXcomm : ∀ j k, fX j * fX k = fX k * fX j)
    (hTXT : ∀ i, fT i * fX (strand i) * fT i = (t : R) • fX (strandSucc i))
    (hTXcomm : ∀ i j, j ≠ strand i → j ≠ strandSucc i → fT i * fX j = fX j * fT i) :
    AffineGL R t n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun g ↦ match g with
    | .T i => fT i | .X j => fX j | .Xinv j => fXinv j), by
    rintro x y (i | @⟨i, j, h⟩ | @⟨i, j, h⟩ | j | j | ⟨j, k⟩ | i | ⟨i, j, h1, h2⟩)
    · simpa [FreeAlgebra.lift_ι_apply] using hTself i
    · simpa [FreeAlgebra.lift_ι_apply] using hTbraid h
    · simpa [FreeAlgebra.lift_ι_apply] using hTdist h
    · simpa [FreeAlgebra.lift_ι_apply] using hXinvR j
    · simpa [FreeAlgebra.lift_ι_apply] using hXinvL j
    · simpa [FreeAlgebra.lift_ι_apply] using hXcomm j k
    · simpa [FreeAlgebra.lift_ι_apply] using hTXT i
    · simpa [FreeAlgebra.lift_ι_apply] using hTXcomm i j h1 h2⟩
@[simp, grind =] theorem lift_T {A : Type*} [Semiring A] [Algebra R A]
    (fT : Fin (n - 1) → A) (fX fXinv : Fin n → A) (h1) (h2) (h3) (h4) (h5) (h6) (h7) (h8)
    (i : Fin (n - 1)) : lift (t := t) fT fX fXinv h1 h2 h3 h4 h5 h6 h7 h8 (T t i) = fT i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp, grind =] theorem lift_X {A : Type*} [Semiring A] [Algebra R A]
    (fT : Fin (n - 1) → A) (fX fXinv : Fin n → A) (h1) (h2) (h3) (h4) (h5) (h6) (h7) (h8)
    (j : Fin n) : lift (t := t) fT fX fXinv h1 h2 h3 h4 h5 h6 h7 h8 (X t j) = fX j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp, grind =] theorem lift_inv_unitX {A : Type*} [Semiring A] [Algebra R A]
    (fT : Fin (n - 1) → A) (fX fXinv : Fin n → A) (h1) (h2) (h3) (h4) (h5) (h6) (h7) (h8)
    (j : Fin n) :
    lift (t := t) fT fX fXinv h1 h2 h3 h4 h5 h6 h7 h8 (↑(unitX t j)⁻¹ : AffineGL R t n) =
      fXinv j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
/-- Two `R`-algebra homomorphisms out of `AffineGL R t n` agreeing on all `T t i` and `X t j`
are equal. -/
@[ext] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {F G : AffineGL R t n →ₐ[R] A}
    (hT : ∀ i, F (T t i) = G (T t i)) (hX : ∀ j, F (X t j) = G (X t j)) : F = G := by
  refine RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext <| funext fun g ↦ ?_
  cases g with
  | T i => exact hT i | X j => exact hX j
  | Xinv j =>
    change F (↑(unitX t j)⁻¹ : AffineGL R t n) = G (↑(unitX t j)⁻¹ : AffineGL R t n)
    have hL : G (↑(unitX t j)⁻¹ : AffineGL R t n) * G (X t j) = 1 := by
      rw [← map_mul, ← val_unitX, Units.inv_mul, map_one]
    have hR : F (X t j) * F (↑(unitX t j)⁻¹ : AffineGL R t n) = 1 := by
      rw [← map_mul, ← val_unitX, Units.mul_inv, map_one]
    rw [← one_mul (F _), ← hL, mul_assoc, ← hX j, hR, mul_one]

/-! #### Embeddings of `FiniteGL` and Laurent polynomials -/

variable (t) in
/-- Canonical `R`-algebra homomorphism `FiniteGL R t n →ₐ[R] AffineGL R t n`. -/
def ofFinite : FiniteGL R t n →ₐ[R] AffineGL R t n :=
  FiniteGL.lift (T t) T_mul_self (fun h ↦ T_braid (.inl h)) (fun h ↦ (commute_T (.inl h)).eq)
@[simp, grind =] theorem ofFinite_T (i : Fin (n - 1)) :
    ofFinite (R := R) t (FiniteGL.T t i) = T t i := FiniteGL.lift_T _ _ _ _ i
variable (t) in
/-- The Matsumoto element $T_w \in \mathrm{AffineGL}\,R\,t\,n$ attached to $w \in S_n$. -/
noncomputable def Tw (w : Equiv.Perm (Fin n)) : AffineGL R t n := ofFinite t (FiniteGL.Tw t w)
@[simp, grind =] theorem ofFinite_Tw (w : Equiv.Perm (Fin n)) :
    ofFinite (R := R) t (FiniteGL.Tw t w) = Tw t w := (rfl)
@[simp, grind =] theorem Tw_one : Tw (R := R) t (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [Tw, FiniteGL.Tw_one, map_one]
/-- The Matsumoto element of a simple reflection is `T t i`. -/
theorem Tw_simple (i : Fin (n - 1)) : Tw (R := R) t ((permCoxeterSystem n).simple i) = T t i := by
  rw [Tw, FiniteGL.Tw_simple, ofFinite_T]
/-- `Tw t` evaluates along any reduced word to the product of generators `T t i`. -/
theorem Tw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    Tw (R := R) t ((permCoxeterSystem n).wordProd ω) = (ω.map (T t)).prod := by
  rw [Tw, FiniteGL.Tw_wordProd hω, map_list_prod, List.map_map]
  congr 1; exact List.map_congr_left fun i _ ↦ ofFinite_T i
/-- Length-additive multiplicativity for `AffineGL.Tw`. -/
theorem Tw_mul_Tw {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    Tw (R := R) t v * Tw t w = Tw t (v * w) := by
  simp only [Tw, ← map_mul, FiniteGL.Tw_mul_Tw h]
/-- Left multiplication by `T t i` in the ascent case. -/
theorem T_mul_Tw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * Tw t w = Tw t ((permCoxeterSystem n).simple i * w) := by
  simp only [Tw, ← ofFinite_T, ← map_mul, FiniteGL.T_mul_Tw_of_not_isLeftDescent h]
/-- Left multiplication by `T t i` in the descent case. -/
theorem T_mul_Tw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * Tw t w =
      ((t : R) - 1) • Tw t w + (t : R) • Tw t ((permCoxeterSystem n).simple i * w) := by
  simp only [Tw, ← ofFinite_T, ← map_mul, FiniteGL.T_mul_Tw_of_isLeftDescent h, map_add, map_smul]
variable (t) in
/-- The generator `T t i` bundled as a unit of `AffineGL R t n`. -/
def unitT (i : Fin (n - 1)) : (AffineGL R t n)ˣ :=
  Units.map (ofFinite t).toMonoidHom (FiniteGL.unitT t i)
@[simp, grind =] theorem val_unitT (i : Fin (n - 1)) :
    (unitT (R := R) t i : AffineGL R t n) = T t i := by simp [unitT]
/-- Cleared-denominator inverse identity $t T_i^{-1} = T_i + (1 - t)$ in `AffineGL R t n`. -/
theorem t_smul_invT (i : Fin (n - 1)) :
    (t : R) • (↑(unitT t i)⁻¹ : AffineGL R t n) =
      T t i + algebraMap R (AffineGL R t n) (1 - (t : R)) := by
  have h := congrArg (ofFinite (R := R) t) (FiniteGL.t_smul_invT (R := R) (t := t) i)
  simpa [unitT, map_smul, map_add, AlgHom.commutes] using h
variable (t) in
/-- The Matsumoto element `Tw t w` bundled as a unit of `AffineGL R t n`. -/
noncomputable def unitTw (w : Equiv.Perm (Fin n)) : (AffineGL R t n)ˣ :=
  Units.map (ofFinite t).toMonoidHom (FiniteGL.unitTw t w)
@[simp, grind =] theorem coe_unitTw (w : Equiv.Perm (Fin n)) :
    (unitTw (R := R) t w : AffineGL R t n) = Tw t w := by simp [unitTw]
/-- The inverse-reversal element $(T_{w^{-1}})^{-1}$ in `AffineGL R t n`. -/
noncomputable def invTwInv (t : Rˣ) (w : Equiv.Perm (Fin n)) : AffineGL R t n :=
  ofFinite t (FiniteGL.invTwInv t w)
/-- Definitional unfolding of `AffineGL.invTwInv`. -/
theorem invTwInv_def (t : Rˣ) (w : Equiv.Perm (Fin n)) :
    invTwInv t w = ofFinite t (FiniteGL.invTwInv t w) := (rfl)
/-- The full finite symmetrizer $\mathbf{1}_0 = \sum_{w \in S_n} T_w$ inside `AffineGL R t n`. -/
noncomputable def oneZero (t : Rˣ) (n : ℕ) : AffineGL R t n := ofFinite t (FiniteGL.oneZero t n)
/-- Definitional unfolding of `AffineGL.oneZero`. -/
theorem oneZero_def (t : Rˣ) (n : ℕ) :
    oneZero t n = ofFinite t (FiniteGL.oneZero t n) := (rfl)
/-- The parabolic symmetrizer $\sum_{w \in W_J} T_w$ inside `AffineGL R t n`. -/
noncomputable def parabolicSymm (t : Rˣ) (J : Set (Fin (n - 1))) : AffineGL R t n :=
  ofFinite t (FiniteGL.parabolicSymm t J)
/-- Definitional unfolding of `AffineGL.parabolicSymm`. -/
theorem parabolicSymm_def (t : Rˣ) (J : Set (Fin (n - 1))) :
    parabolicSymm t J = ofFinite t (FiniteGL.parabolicSymm t J) := (rfl)
private theorem pairwise_commute_unitX_zpow (t : Rˣ) (μ : Fin n → ℤ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute fun j ↦ unitX t j ^ μ j) :=
  fun j _ k _ _ ↦ ((commute_unitX j k).zpow_left _).zpow_right _
variable (t) in
/-- The Laurent monomial $X^\mu = \prod_{j=0}^{n-1} X_j^{\mu_j}$ bundled as a unit of
`AffineGL R t n`. -/
def unitXpow (μ : Fin n → ℤ) : (AffineGL R t n)ˣ :=
  Finset.univ.noncommProd (fun j ↦ unitX t j ^ μ j) (pairwise_commute_unitX_zpow t μ)
variable (t) in
/-- The Laurent monomial $X^\mu = \prod_{j=0}^{n-1} X_j^{\mu_j} \in \mathrm{AffineGL}\,R\,t\,n$. -/
def Xpow (μ : Fin n → ℤ) : AffineGL R t n := (unitXpow t μ : AffineGL R t n)
@[simp, grind =] theorem coe_unitXpow (μ : Fin n → ℤ) :
    (unitXpow (R := R) t μ : AffineGL R t n) = Xpow t μ := (rfl)
@[simp, grind =] theorem unitXpow_zero : unitXpow (R := R) t (0 : Fin n → ℤ) = 1 := by
  rw [unitXpow, Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp), one_pow]
@[simp, grind =] theorem Xpow_zero : Xpow (R := R) t (0 : Fin n → ℤ) = 1 := by
  rw [Xpow, unitXpow_zero, Units.val_one]
/-- Multiplicativity of `unitXpow`: $X^{\mu + \nu} = X^\mu X^\nu$ as units. -/
theorem unitXpow_add (μ ν : Fin n → ℤ) :
    unitXpow (R := R) t (μ + ν) = unitXpow t μ * unitXpow t ν := by
  have hgf : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      fun j k ↦ Commute (unitX (R := R) t j ^ ν j) (unitX t k ^ μ k) :=
    fun j _ k _ _ ↦ ((commute_unitX j k).zpow_left _).zpow_right _
  have hcongr : unitXpow (R := R) t (μ + ν) =
      Finset.univ.noncommProd ((fun j ↦ unitX t j ^ μ j) * (fun j ↦ unitX t j ^ ν j))
        (Finset.noncommProd_mul_distrib_aux (pairwise_commute_unitX_zpow t μ)
          (pairwise_commute_unitX_zpow t ν) hgf) :=
    Finset.noncommProd_congr rfl (fun j _ ↦ by simp [Pi.add_apply, zpow_add]) _
  rw [hcongr, Finset.noncommProd_mul_distrib _ _ _ _ hgf]; rfl
/-- Multiplicativity of `Xpow`: $X^{\mu + \nu} = X^\mu X^\nu$. -/
theorem Xpow_add (μ ν : Fin n → ℤ) : Xpow (R := R) t (μ + ν) = Xpow t μ * Xpow t ν := by
  rw [Xpow, unitXpow_add, Units.val_mul]; rfl
/-- Product of Laurent monomials: $X^\mu X^\nu = X^{\mu + \nu}$. -/
theorem Xpow_mul_Xpow (μ ν : Fin n → ℤ) : Xpow (R := R) t μ * Xpow t ν = Xpow t (μ + ν) :=
  (Xpow_add μ ν).symm
/-- Any two Laurent monomials commute. -/
theorem commute_Xpow (μ ν : Fin n → ℤ) : Commute (Xpow (R := R) t μ) (Xpow t ν) := by
  rw [commute_iff_eq, Xpow_mul_Xpow, Xpow_mul_Xpow, add_comm]
@[simp, grind =] theorem unitXpow_single (j : Fin n) (m : ℤ) :
    unitXpow (R := R) t (Pi.single j m) = unitX t j ^ m := by
  have h1 : (Finset.univ.erase j).noncommProd
      (fun k ↦ unitX (R := R) t k ^ (Pi.single j m : Fin n → ℤ) k)
      (fun _ hx _ hy hxy ↦ pairwise_commute_unitX_zpow t (Pi.single j m)
        (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1
      fun k hk ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]).trans (one_pow _)
  calc unitXpow (R := R) t (Pi.single j m)
      = unitX t j ^ (Pi.single j m : Fin n → ℤ) j *
          (Finset.univ.erase j).noncommProd
            (fun k ↦ unitX t k ^ (Pi.single j m : Fin n → ℤ) k) _ :=
        (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j) _ _).symm
    _ = unitX t j ^ m := by rw [h1, mul_one, Pi.single_eq_same]
@[simp, grind =] theorem Xpow_single_one (j : Fin n) : Xpow (R := R) t (Pi.single j 1) = X t j := by
  rw [Xpow, unitXpow_single, zpow_one, val_unitX]
@[simp, grind =] theorem Xpow_single_neg_one (j : Fin n) :
    Xpow (R := R) t (Pi.single j (-1)) = (↑(unitX t j)⁻¹ : AffineGL R t n) := by
  rw [Xpow, unitXpow_single, zpow_neg_one]
private def XpowMonoidHom (t : Rˣ) : Multiplicative (Fin n → ℤ) →* AffineGL R t n where
  toFun μ := Xpow t μ.toAdd
  map_one' := Xpow_zero
  map_mul' μ ν := Xpow_add μ.toAdd ν.toAdd
variable (t) in
/-- Canonical `R`-algebra homomorphism `AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] AffineGL R t n`. -/
noncomputable def ofLaurent : AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] AffineGL R t n :=
  AddMonoidAlgebra.lift R (AffineGL R t n) (Fin n → ℤ) (XpowMonoidHom t)
@[simp, grind =] theorem ofLaurent_single (μ : Fin n → ℤ) (r : R) :
    ofLaurent (R := R) t (AddMonoidAlgebra.single μ r) = r • Xpow t μ :=
  AddMonoidAlgebra.lift_single (XpowMonoidHom t) μ r
/-- `ofLaurent t` sends `AddMonoidAlgebra.single μ 1` to `Xpow t μ`. -/
theorem ofLaurent_single_one (μ : Fin n → ℤ) :
    ofLaurent (R := R) t (AddMonoidAlgebra.single μ (1 : R)) = Xpow t μ := by
  rw [ofLaurent_single, one_smul]
end Presentation

/-! ### 4. Lusztig Commutation Relations -/

section LusztigComm
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
private theorem T_mul_X_sub (i : Fin (n - 1)) (j : Fin n) :
    T (R := R) t i * ofLaurent t (single (Pi.single j 1) (1 : R)) -
      ofLaurent t (permActLaurent R (transposition i) (single (Pi.single j 1) (1 : R))) * T t i =
      ((t : R) - 1) • ofLaurent t (lusztigDiff R i (single (Pi.single j 1) (1 : R))) := by
  by_cases h1 : j = strand i
  · subst h1
    have hdot : weightDot (Pi.single (strand i) 1) (simpleRoot i) = 1 := by
      rw [weightDot_simpleRoot, Pi.single_eq_same,
        Pi.single_eq_of_ne (strand_ne_strandSucc i).symm]; rfl
    rw [lusztigDiff_single_of_weightDot_eq_one hdot, map_neg, smul_neg, permActLaurent_single,
      permActWeight_single, transposition_apply_strand, ofLaurent_single_one, ofLaurent_single_one,
      Xpow_single_one, Xpow_single_one]
    have hTX : T t i * X t (strand i) =
        X t (strandSucc i) * ((t : R) • (↑(unitT t i)⁻¹ : AffineGL R t n)) := by
      rw [← mul_one (T t i * X t (strand i)), ← Units.mul_inv (unitT t i), val_unitT,
        ← mul_assoc, T_mul_X_mul_T, smul_mul_assoc, mul_smul_comm]
    rw [hTX, t_smul_invT, mul_add, ← Algebra.commutes, ← Algebra.smul_def, add_sub_cancel_left,
      ← neg_smul, neg_sub]
  · by_cases h2 : j = strandSucc i
    · subst h2
      have hdot : weightDot (Pi.single (strandSucc i) 1) (simpleRoot i) = -1 := by
        rw [weightDot_simpleRoot, Pi.single_eq_same,
          Pi.single_eq_of_ne (strand_ne_strandSucc i)]; rfl
      rw [lusztigDiff_single_of_weightDot_eq_neg_one hdot, permActLaurent_single,
        permActWeight_single, transposition_apply_strandSucc, ofLaurent_single_one,
        ofLaurent_single_one, Xpow_single_one, Xpow_single_one]
      have hmul : (t : R) • (T (R := R) t i * X t (strandSucc i)) =
          (t : R) • (X t (strand i) * T t i + ((t : R) - 1) • X t (strandSucc i)) := by
        rw [← mul_smul_comm, ← T_mul_X_mul_T, ← mul_assoc, ← mul_assoc, T_mul_self, add_mul,
          add_mul, smul_mul_assoc, smul_mul_assoc, ← Algebra.smul_def, smul_mul_assoc,
          T_mul_X_mul_T, smul_add, smul_comm, add_comm]
      have hc := congrArg ((↑t⁻¹ : R) • ·) hmul
      simp only [smul_smul, Units.inv_mul, one_smul] at hc
      rw [hc, add_sub_cancel_left]
    · have hdot : weightDot (Pi.single j 1) (simpleRoot i) = 0 := by
        rw [weightDot_simpleRoot, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2),
          sub_self]
      rw [lusztigDiff_single_of_weightDot_eq_zero hdot, map_zero, smul_zero, permActLaurent_single,
        permActWeight_transposition_eq, hdot, zero_smul, sub_zero, ofLaurent_single_one,
        Xpow_single_one, (commute_T_X h1 h2).eq, sub_self]
/-- **Lusztig's commutation relation** on Laurent monomials $X^\mu$. -/
theorem T_mul_Xpow_sub (i : Fin (n - 1)) (μ : Fin n → ℤ) :
    T (R := R) t i * Xpow t μ - Xpow t (permActWeight (transposition i) μ) * T t i =
      ((t : R) - 1) • ofLaurent t (lusztigDiff R i (single μ (1 : R))) := by
  let s := permActLaurent R (transposition i)
  let P : AddMonoidAlgebra R (Fin n → ℤ) → Prop := fun g ↦
    T (R := R) t i * ofLaurent t g - ofLaurent t (s g) * T t i =
      ((t : R) - 1) • ofLaurent t (lusztigDiff R i g)
  suffices P (single μ (1 : R)) by simpa only [P, s, ofLaurent_single_one, permActLaurent_single]
  have hP_one : P 1 := by simp [P, s]
  have hP_mul : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ * g₂) := fun {g₁ g₂} h1 h2 ↦ by
    have hsplit : T t i * (ofLaurent t g₁ * ofLaurent t g₂) -
        ofLaurent t (s g₁) * ofLaurent t (s g₂) * T t i =
        (T t i * ofLaurent t g₁ - ofLaurent t (s g₁) * T t i) * ofLaurent t g₂ +
        ofLaurent t (s g₁) * (T t i * ofLaurent t g₂ - ofLaurent t (s g₂) * T t i) := by
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    simp only [P, map_mul, lusztigDiff_mul, map_add, smul_add]
    rw [hsplit, h1, h2, smul_mul_assoc, mul_smul_comm]
  have hP_inv : ∀ {g g'}, g * g' = 1 → P g → P g' := fun {g g'} hgg' hg ↦ by
    have hsgg' : s g * s g' = 1 := by rw [← map_mul, hgg', map_one]
    have hdiff : lusztigDiff R i g * g' + s g * lusztigDiff R i g' = 0 := by
      rw [← lusztigDiff_mul, hgg', lusztigDiff_one]
    have hdiff' : lusztigDiff R i g' = -(s g' * lusztigDiff R i g * g') := by
      linear_combination s g' * hdiff - lusztigDiff R i g' * hsgg'
    have hstep : ofLaurent t (s g) * (T t i * ofLaurent t g' - ofLaurent t (s g') * T t i) =
        -((T t i * ofLaurent t g - ofLaurent t (s g) * T t i) * ofLaurent t g') := by
      have h1 : ofLaurent t g * ofLaurent t g' = 1 := by rw [← map_mul, hgg', map_one]
      have h2 : ofLaurent t (s g) * ofLaurent t (s g') = 1 := by rw [← map_mul, hsgg', map_one]
      refine eq_neg_of_add_eq_zero_right ?_
      simp only [sub_mul, mul_sub, mul_assoc, h1, mul_one]
      rw [← mul_assoc (ofLaurent t (s g)) (ofLaurent t (s g')) (T t i), h2, one_mul]; abel
    have hmul := congrArg (ofLaurent t (s g') * ·) hstep
    rw [← mul_assoc, ← map_mul, mul_comm (s g'), hsgg', map_one, one_mul, hg, smul_mul_assoc,
      mul_neg, mul_smul_comm] at hmul
    change T t i * ofLaurent t g' - ofLaurent t (s g') * T t i = _
    rw [hmul, hdiff', map_neg, map_mul, map_mul, smul_neg, mul_assoc]
  have hP_z : ∀ (j : Fin n) (m : ℤ), P (single (Pi.single j m) (1 : R)) := fun j m ↦ by
    induction m using Int.induction_on with
    | zero => simpa [AddMonoidAlgebra.one_def] using hP_one
    | succ k ih =>
      rw [Pi.single_add, ← one_mul (1 : R), ← AddMonoidAlgebra.single_mul_single]
      exact hP_mul ih (T_mul_X_sub i j)
    | pred k ih =>
      rw [sub_eq_add_neg, Pi.single_add, ← one_mul (1 : R), ← AddMonoidAlgebra.single_mul_single]
      exact hP_mul ih (hP_inv (by rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
        add_neg_cancel, Pi.single_zero, ← AddMonoidAlgebra.one_def]) (T_mul_X_sub i j))
  have hsum : ∑ j : Fin n, (Pi.single j (μ j) : Fin n → ℤ) = μ := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simpa [AddMonoidAlgebra.one_def] using hP_one
  | cons j s hj ih =>
    rw [Finset.sum_cons, ← one_mul (1 : R), ← AddMonoidAlgebra.single_mul_single]
    exact hP_mul (hP_z j (μ j)) ih
/-- **Lusztig's commutation relation** for arbitrary Laurent polynomials:
$T_i f - s_i(f) T_i = (t - 1) \Delta_i(f)$. -/
theorem T_mul_ofLaurent_sub (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    T (R := R) t i * ofLaurent t f -
      ofLaurent t (permActLaurent R (transposition i) f) * T t i =
      ((t : R) - 1) • ofLaurent t (lusztigDiff R i f) := by
  have hlin : (LinearMap.mulLeft R (T (R := R) t i)).comp (ofLaurent t).toLinearMap -
      (LinearMap.mulRight R (T t i)).comp
        ((ofLaurent t).toLinearMap.comp (permActLaurent R (transposition i)).toLinearMap) =
      ((t : R) - 1) • (ofLaurent t).toLinearMap.comp (lusztigDiff R i) := by
    refine AddMonoidAlgebra.lhom_ext' fun μ ↦ LinearMap.ext_ring ?_
    simpa [ofLaurent_single_one] using T_mul_Xpow_sub (R := R) (t := t) i μ
  exact LinearMap.congr_fun hlin f
/-- When $\langle \mu, \alpha_i \rangle = 0$, $T_i$ commutes with $X^\mu$. -/
theorem T_mul_Xpow_of_weightDot_eq_zero {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = 0) : T (R := R) t i * Xpow t μ = Xpow t μ * T t i := by
  have hcomm := T_mul_Xpow_sub (R := R) (t := t) i μ
  rw [lusztigDiff_single_of_weightDot_eq_zero h, map_zero, smul_zero,
    permActWeight_transposition_eq, h, zero_smul, sub_zero, sub_eq_zero] at hcomm
  exact hcomm
/-- When $\langle \mu, \alpha_i \rangle = 1$, $T_i X^\mu T_i = t X^{s_i \mu}$. -/
theorem T_mul_Xpow_mul_T_of_weightDot_eq_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = 1) :
    T (R := R) t i * Xpow t μ * T t i = (t : R) • Xpow t (permActWeight (transposition i) μ) := by
  have hcomm := T_mul_Xpow_sub (R := R) (t := t) i μ
  rw [lusztigDiff_single_of_weightDot_eq_one h, map_neg, ofLaurent_single_one, smul_neg,
    sub_eq_iff_eq_add] at hcomm
  rw [hcomm, add_mul, neg_mul, smul_mul_assoc, mul_assoc, T_mul_self, mul_add, mul_smul_comm,
    ← Algebra.commutes, ← Algebra.smul_def]; abel
/-- Equivalent unit-inverse form when $\langle \mu, \alpha_i \rangle = 1$:
$T_i X^\mu = X^{s_i \mu} (t T_i^{-1})$. -/
theorem T_mul_Xpow_of_weightDot_eq_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = 1) :
    T (R := R) t i * Xpow t μ =
      Xpow t (permActWeight (transposition i) μ) *
        ((t : R) • (↑(unitT t i)⁻¹ : AffineGL R t n)) := by
  rw [← mul_one (T t i * Xpow t μ), ← Units.mul_inv (unitT t i), val_unitT, ← mul_assoc,
    T_mul_Xpow_mul_T_of_weightDot_eq_one h, smul_mul_assoc, mul_smul_comm]
/-- When $\langle \mu, \alpha_i \rangle = -1$, $T_i X^\mu = X^{s_i \mu} T_i + (t - 1) X^\mu$. -/
theorem T_mul_Xpow_of_weightDot_eq_neg_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : weightDot μ (simpleRoot i) = -1) :
    T (R := R) t i * Xpow t μ =
      Xpow t (permActWeight (transposition i) μ) * T t i + ((t : R) - 1) • Xpow t μ := by
  have hcomm := T_mul_Xpow_sub (R := R) (t := t) i μ
  rw [lusztigDiff_single_of_weightDot_eq_neg_one h, ofLaurent_single_one,
    sub_eq_iff_eq_add] at hcomm
  rw [hcomm, add_comm]
/-- Any Matsumoto element $T_w$ with $w$ in the standard parabolic subgroup generated by
$\{s_i : \langle \mu, \alpha_i \rangle = 0\}$ commutes with $X^\mu$. -/
theorem Tw_mul_Xpow_of_mem_parabolic {μ : Fin n → ℤ} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic {i | weightDot μ (simpleRoot i) = 0}) :
    Tw (R := R) t w * Xpow t μ = Xpow t μ * Tw t w := by
  obtain ⟨ω, hred, hω, rfl⟩ :=
    (permCoxeterSystem n).exists_isReduced_wordProd_eq_of_mem_parabolic hw
  rw [Tw_wordProd hred]
  refine (Commute.list_prod_left _ _ fun x hx ↦ ?_).eq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact T_mul_Xpow_of_weightDot_eq_zero (hω i hi)
/-- For an antitone (dominant) weight $\mu$ and any $w \in S_n$ fixing $\mu$, $T_w$ commutes
with $X^\mu$. -/
theorem Tw_mul_Xpow_of_antitone {μ : Fin n → ℤ} (hμ : Antitone μ) {w : Equiv.Perm (Fin n)}
    (hw : permActWeight w μ = μ) : Tw (R := R) t w * Xpow t μ = Xpow t μ * Tw t w :=
  Tw_mul_Xpow_of_mem_parabolic ((permActWeight_eq_self_iff_mem_parabolic_of_antitone hμ).mp hw)
end LusztigComm

/-! ### 5. Demazure–Lusztig Regular Representation and PBW Basis Theorem -/

section RegularRep
open Finsupp
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
private noncomputable def laurentTensor :
    AddMonoidAlgebra R (Fin n → ℤ) →ₗ[R]
      FiniteGL R t n →ₗ[R] ((Fin n → ℤ) →₀ FiniteGL R t n) where
  toFun f :=
    { toFun h := f.coeff.mapRange (fun c ↦ c • h) (zero_smul R h)
      map_add' h₁ h₂ := by ext μ; simp [smul_add]
      map_smul' r h := by ext μ; simpa using smul_comm (f.coeff μ) r h }
  map_add' f g := by ext h μ; simp [add_smul]
  map_smul' r f := by ext h μ; simp [mul_smul]
private theorem laurentTensor_single (μ : Fin n → ℤ) (r : R) (h : FiniteGL R t n) :
    laurentTensor (AddMonoidAlgebra.single μ r) h = single μ (r • h) := by
  change (AddMonoidAlgebra.single μ r).coeff.mapRange (fun c ↦ c • h) (zero_smul R h) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single]
private theorem laurentTensor_single_one (μ : Fin n → ℤ) (h : FiniteGL R t n) :
    laurentTensor (AddMonoidAlgebra.single μ (1 : R)) h = single μ h := by
  rw [laurentTensor_single, one_smul]
private noncomputable def lMul :
    AddMonoidAlgebra R (Fin n → ℤ) →ₗ[R] Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n) where
  toFun f := Finsupp.lsum R fun μ ↦ laurentTensor (f * AddMonoidAlgebra.single μ (1 : R))
  map_add' f g := Finsupp.lhom_ext fun μ h ↦ by simp [add_mul]
  map_smul' r f := Finsupp.lhom_ext fun μ h ↦ by simp
private theorem lMul_single (f : AddMonoidAlgebra R (Fin n → ℤ)) (μ : Fin n → ℤ)
    (h : FiniteGL R t n) :
    lMul f (single μ h) = laurentTensor (f * AddMonoidAlgebra.single μ (1 : R)) h := by
  change Finsupp.lsum R (fun ν ↦ laurentTensor (f * AddMonoidAlgebra.single ν (1 : R)))
    (single μ h) = _
  rw [Finsupp.lsum_single]
private theorem lMul_laurentTensor (f g : AddMonoidAlgebra R (Fin n → ℤ)) (h : FiniteGL R t n) :
    lMul f (laurentTensor g h) = laurentTensor (f * g) h := by
  induction g using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ r g _ _ ih =>
    rw [map_add, LinearMap.add_apply, map_add, ih, laurentTensor_single, lMul_single, mul_add,
      map_add, LinearMap.add_apply, map_smul, ← LinearMap.smul_apply, ← map_smul, ← mul_smul_comm,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
private theorem lMul_one :
    lMul (R := R) (t := t) (n := n) (1 : AddMonoidAlgebra R (Fin n → ℤ)) = 1 :=
  Finsupp.lhom_ext fun μ h ↦ by
    rw [lMul_single, one_mul, laurentTensor_single_one, one_apply_eq_self]
private theorem lMul_mul (f g : AddMonoidAlgebra R (Fin n → ℤ)) :
    lMul (R := R) (t := t) (n := n) (f * g) = lMul f * lMul g :=
  Finsupp.lhom_ext fun μ h ↦ by
    rw [mul_apply_eq_comp, lMul_single, lMul_single, lMul_laurentTensor, mul_assoc]
private noncomputable def repT (t : Rˣ) (i : Fin (n - 1)) :
    Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n) :=
  Finsupp.lsum R fun μ ↦
    (Finsupp.lsingle (permActWeight (transposition i) μ)).comp
      (LinearMap.mulLeft R (FiniteGL.T t i)) +
    ((t : R) - 1) • laurentTensor (lusztigDiff R i (AddMonoidAlgebra.single μ (1 : R)))
private theorem repT_single (i : Fin (n - 1)) (μ : Fin n → ℤ) (h : FiniteGL R t n) :
    repT t i (single μ h) =
      single (permActWeight (transposition i) μ) (FiniteGL.T t i * h) +
        ((t : R) - 1) • laurentTensor (lusztigDiff R i (AddMonoidAlgebra.single μ (1 : R))) h := by
  rw [repT, Finsupp.lsum_single]; rfl
private theorem repT_laurentTensor (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ))
    (h : FiniteGL R t n) :
    repT t i (laurentTensor f h) =
      laurentTensor (permActLaurent R (transposition i) f) (FiniteGL.T t i * h) +
        ((t : R) - 1) • laurentTensor (lusztigDiff R i f) h := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ r g _ _ ih =>
    have hsmul : AddMonoidAlgebra.single μ r = r • AddMonoidAlgebra.single μ (1 : R) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [map_add, LinearMap.add_apply, map_add, ih, laurentTensor_single, repT_single, map_add,
      map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, smul_add,
      permActLaurent_single, laurentTensor_single, mul_smul_comm]
    have hd : laurentTensor (lusztigDiff R i (AddMonoidAlgebra.single μ r)) h =
        laurentTensor (lusztigDiff R i (AddMonoidAlgebra.single μ (1 : R))) (r • h) := by
      rw [hsmul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
    rw [hd]; abel
private theorem repT_mul_self (i : Fin (n - 1)) :
    repT (R := R) t i * repT t i =
      ((t : R) - 1) • repT t i +
        algebraMap R (Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n)) (t : R) := by
  refine Finsupp.lhom_ext fun μ h ↦ ?_
  set f := AddMonoidAlgebra.single μ (1 : R)
  have hf : single μ h = laurentTensor f h := (laurentTensor_single_one μ h).symm
  have hcomb : ((t : R) - 1) • laurentTensor (permActLaurent R (transposition i) f)
        (FiniteGL.T t i * h) =
      ((t : R) - 1) • laurentTensor (lusztigDiff R i (permActLaurent R (transposition i) f))
          (FiniteGL.T t i * h) +
        ((t : R) - 1) • laurentTensor (permActLaurent R (transposition i) (lusztigDiff R i f))
          (FiniteGL.T t i * h) +
        ((t : R) - 1) • laurentTensor f (FiniteGL.T t i * h) := by
    refine eq_add_of_sub_eq' ?_
    rw [← smul_add, ← LinearMap.add_apply, ← map_add, lusztigDiff_permAct_add_permAct_lusztigDiff,
      map_sub, LinearMap.sub_apply, smul_sub]; abel
  rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply,
    hf, repT_laurentTensor, map_add, map_smul, repT_laurentTensor, repT_laurentTensor,
    permActLaurent_transposition_transposition, lusztigDiff_lusztigDiff, ← mul_assoc,
    FiniteGL.T_mul_self, add_mul, smul_mul_assoc, ← Algebra.smul_def, map_add, map_smul, map_smul,
    smul_add, smul_add, smul_smul, hcomb]; abel
private theorem repT_mul_lMul (i : Fin (n - 1)) (g : AddMonoidAlgebra R (Fin n → ℤ)) :
    repT (R := R) t i * lMul g =
      lMul (permActLaurent R (transposition i) g) * repT t i +
        ((t : R) - 1) • lMul (lusztigDiff R i g) := by
  refine Finsupp.lhom_ext fun μ h ↦ ?_
  have hf : single μ h = laurentTensor (AddMonoidAlgebra.single μ (1 : R)) h :=
    (laurentTensor_single_one μ h).symm
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hf, lMul_laurentTensor,
    repT_laurentTensor, map_add, map_smul, map_mul, lusztigDiff_mul, smul_add]; abel
private theorem repT_distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    repT (R := R) t i * repT t j = repT t j * repT t i := by
  refine Finsupp.lhom_ext fun μ x ↦ ?_
  have hf : single μ x = laurentTensor (AddMonoidAlgebra.single μ (1 : R)) x :=
    (laurentTensor_single_one μ x).symm
  simp only [mul_apply_eq_comp, hf, repT_laurentTensor, map_add, map_smul, smul_add, smul_smul,
    ← mul_assoc]
  rw [(FiniteGL.commute_T (.inl h)).eq, ← permActLaurent_mul, ← permActLaurent_mul,
    transposition_mul_transposition_comm (.inl h), lusztigDiff_permAct_of_distant (.inl h),
    lusztigDiff_permAct_of_distant (.inr h), lusztigDiff_comm_of_distant (.inl h)]; abel
private theorem repT_braid_expand (i j : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ))
    (x : FiniteGL R t n) :
    let si := permActLaurent R (transposition i); let sj := permActLaurent R (transposition j)
    let di := lusztigDiff R i; let dj := lusztigDiff R j; let c := (t : R) - 1
    (repT t i * repT t j * repT t i) (laurentTensor f x) =
      laurentTensor (si (sj (si f))) (FiniteGL.T t i * (FiniteGL.T t j * (FiniteGL.T t i * x))) +
      c • laurentTensor (di (sj (si f))) (FiniteGL.T t j * (FiniteGL.T t i * x)) +
      c • laurentTensor (si (sj (di f))) (FiniteGL.T t i * (FiniteGL.T t j * x)) +
      (c * c) • laurentTensor (si (dj (si f)) + di (dj (si f)) + si (dj (di f)))
        (FiniteGL.T t i * x) +
      (c * c) • laurentTensor (di (sj (di f))) (FiniteGL.T t j * x) +
      (c * (t : R)) • laurentTensor (si (dj (si f))) x +
      (c * (c * c)) • laurentTensor (di (dj (di f))) x := by
  have hTi2 : FiniteGL.T t i * (FiniteGL.T t i * x) =
      ((t : R) - 1) • (FiniteGL.T t i * x) + (t : R) • x := by
    rw [← mul_assoc, FiniteGL.T_mul_self, add_mul, smul_mul_assoc, ← Algebra.smul_def]
  simp only [mul_apply_eq_comp, repT_laurentTensor, map_add, map_smul, LinearMap.add_apply,
    smul_add, smul_smul, hTi2]; abel
private theorem repT_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    repT (R := R) t i * repT t j * repT t i = repT t j * repT t i * repT t j := by
  refine Finsupp.lhom_ext fun μ x ↦ ?_
  set f := AddMonoidAlgebra.single μ (1 : R)
  have hf : single μ x = laurentTensor f x := (laurentTensor_single_one μ x).symm
  have hbraid : permActLaurent R (transposition i)
        (permActLaurent R (transposition j) (permActLaurent R (transposition i) f)) =
      permActLaurent R (transposition j)
        (permActLaurent R (transposition i) (permActLaurent R (transposition j) f)) := by
    simp only [← permActLaurent_mul, ← mul_assoc, transposition_braid (.inl h)]
  have hTbraid : FiniteGL.T t i * (FiniteGL.T t j * (FiniteGL.T t i * x)) =
      FiniteGL.T t j * (FiniteGL.T t i * (FiniteGL.T t j * x)) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, FiniteGL.T_braid (.inl h)]
  rw [hf, repT_braid_expand i j f x, repT_braid_expand j i f x, hbraid, hTbraid,
    permAct_permAct_lusztigDiff_of_adj (.inl h) f, permAct_permAct_lusztigDiff_of_adj (.inr h) f,
    lusztigDiff_braid_mid (.inl h) f, lusztigDiff_braid_mid (.inr h) f,
    permAct_lusztigDiff_permAct_of_adj (.inl h) f, lusztigDiff_braid (.inl h) f]; abel
variable (t) in
/-- The **Demazure–Lusztig regular representation** of `AffineGL R t n` on
`(Fin n → ℤ) →₀ FiniteGL R t n`. -/
noncomputable def regularRep :
    AffineGL R t n →ₐ[R] Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n) :=
  lift (repT t)
    (fun j ↦ lMul (AddMonoidAlgebra.single (Pi.single j 1) (1 : R)))
    (fun j ↦ lMul (AddMonoidAlgebra.single (Pi.single j (-1)) (1 : R)))
    repT_mul_self (fun h ↦ repT_braid h) (fun h ↦ repT_distant h)
    (fun j ↦ by
      rw [← lMul_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
        add_neg_cancel, Pi.single_zero, ← AddMonoidAlgebra.one_def, lMul_one])
    (fun j ↦ by
      rw [← lMul_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
        neg_add_cancel, Pi.single_zero, ← AddMonoidAlgebra.one_def, lMul_one])
    (fun j k ↦ by rw [← lMul_mul, ← lMul_mul, mul_comm])
    (fun i ↦ by
      have hdot : weightDot (Pi.single (strand i) 1) (simpleRoot i) = 1 := by
        rw [weightDot_simpleRoot, Pi.single_eq_same,
          Pi.single_eq_of_ne (strand_ne_strandSucc i).symm]; rfl
      have hneg : ∀ A B : Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n), (-A) * B = -(A * B) :=
        fun A B ↦ LinearMap.ext fun _ ↦ rfl
      have hcan : ∀ A : Module.End R ((Fin n → ℤ) →₀ FiniteGL R t n), A + -A = 0 :=
        fun A ↦ LinearMap.ext fun v ↦ add_neg_cancel (A v)
      rw [repT_mul_lMul, permActLaurent_single, permActWeight_single, transposition_apply_strand,
        lusztigDiff_single_of_weightDot_eq_one hdot, permActWeight_single,
        transposition_apply_strand, map_neg, add_mul, smul_mul_assoc, hneg, mul_assoc,
        repT_mul_self, mul_add, mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def,
        add_right_comm, ← smul_add, hcan, smul_zero, zero_add])
    (fun i j h1 h2 ↦ by
      have hdot : weightDot (Pi.single j 1) (simpleRoot i) = 0 := by
        rw [weightDot_simpleRoot, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2),
          sub_self]
      rw [repT_mul_lMul, permActLaurent_single, permActWeight_transposition_eq, hdot, zero_smul,
        sub_zero, lusztigDiff_single_of_weightDot_eq_zero hdot, map_zero, smul_zero, add_zero])
private theorem regularRep_ofFinite_apply_zero (h k : FiniteGL R t n) :
    regularRep (R := R) t (ofFinite t h) (single 0 k) = single 0 (h * k) := by
  have hh : h ∈ Algebra.adjoin R (Set.range (FiniteGL.T (R := R) (n := n) t)) := by
    rw [FiniteGL.adjoin_range_T]; trivial
  induction hh using Algebra.adjoin_induction generalizing k with
  | mem _ hmem =>
    obtain ⟨i, rfl⟩ := hmem
    rw [ofFinite_T, regularRep, lift_T, repT_single, permActWeight_zero,
      ← AddMonoidAlgebra.one_def, lusztigDiff_one, map_zero, LinearMap.zero_apply, smul_zero,
      add_zero]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Finsupp.smul_single,
      Algebra.smul_def]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul, Finsupp.single_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, hb, ha, mul_assoc]
private theorem regularRep_Xpow (μ : Fin n → ℤ) :
    regularRep (R := R) t (Xpow t μ) = lMul (AddMonoidAlgebra.single μ (1 : R)) := by
  have hzpow : ∀ (j : Fin n) (m : ℤ),
      regularRep (R := R) t (Xpow t (Pi.single j m)) =
      lMul (AddMonoidAlgebra.single (Pi.single j m) (1 : R)) := fun j m ↦ by
    induction m using Int.induction_on with
    | zero => rw [Pi.single_zero, Xpow_zero, map_one, ← AddMonoidAlgebra.one_def, lMul_one]
    | succ k ih =>
      rw [Pi.single_add, Xpow_add, map_mul, ih, Xpow_single_one, regularRep, lift_X,
        ← lMul_mul, AddMonoidAlgebra.single_mul_single, one_mul]
    | pred k ih =>
      rw [sub_eq_add_neg, Pi.single_add, Xpow_add, map_mul, ih, Xpow_single_neg_one, regularRep,
        lift_inv_unitX, ← lMul_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hsum : ∑ j : Fin n, (Pi.single j (μ j) : Fin n → ℤ) = μ := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Xpow_zero, map_one, ← AddMonoidAlgebra.one_def, lMul_one]
  | cons j s hj ih =>
    rw [Finset.sum_cons, Xpow_add, map_mul, hzpow, ih, ← lMul_mul,
      AddMonoidAlgebra.single_mul_single, one_mul]
/-- Evaluation of `regularRep t (Xpow t μ * ofFinite t h)` on the cyclic vector `single 0 1`. -/
theorem regularRep_Xpow_mul_ofFinite_apply_one (μ : Fin n → ℤ) (h : FiniteGL R t n) :
    regularRep (R := R) t (Xpow t μ * ofFinite t h) (single 0 1) = single μ h := by
  rw [map_mul, mul_apply_eq_comp, regularRep_ofFinite_apply_zero, mul_one, regularRep_Xpow,
    lMul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul, laurentTensor_single_one]
/-- Evaluation of `regularRep t (Xpow t μ * Tw t w)` on the cyclic vector `single 0 1`. -/
theorem regularRep_Xpow_mul_Tw_apply_one (μ : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    regularRep (R := R) t (Xpow t μ * Tw t w) (single 0 1) = single μ (FiniteGL.Tw t w) :=
  regularRep_Xpow_mul_ofFinite_apply_one μ (FiniteGL.Tw t w)
private noncomputable def evalOne : AffineGL R t n →ₗ[R] ((Fin n → ℤ) →₀ FiniteGL R t n) :=
  LinearMap.applyₗ (single 0 1) ∘ₗ (regularRep (R := R) t).toLinearMap
/-- The PBW family `{Xpow t μ * Tw t w | (μ, w) ∈ ℤ^n × S_n}` is `R`-linearly independent over
every commutative ring `R` and every unit `t : Rˣ`. -/
theorem linearIndependent_Xpow_mul_Tw :
    LinearIndependent R
      (fun p : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦ Xpow (R := R) t p.1 * Tw t p.2) := by
  refine LinearIndependent.of_comp (evalOne (R := R) (t := t) (n := n)) ?_
  let b : Module.Basis (Σ _ : Fin n → ℤ, Equiv.Perm (Fin n)) R
      ((Fin n → ℤ) →₀ FiniteGL R t n) := Finsupp.basis fun _ ↦ FiniteGL.basisTw (R := R) t
  have hcomp : ⇑(evalOne (R := R) (t := t) (n := n)) ∘
        (fun p : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦ Xpow t p.1 * Tw t p.2) =
      ⇑b ∘ (Equiv.sigmaEquivProd (Fin n → ℤ) (Equiv.Perm (Fin n))).symm := by
    funext ⟨μ, w⟩
    simp only [Function.comp_apply, b, Equiv.sigmaEquivProd_symm_apply, Finsupp.coe_basis,
      FiniteGL.coe_basisTw, evalOne, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      AlgHom.toLinearMap_apply, regularRep_Xpow_mul_Tw_apply_one]
  rw [hcomp]
  exact b.linearIndependent.comp _ (Equiv.sigmaEquivProd _ _).symm.injective
/-- The PBW family `{Xpow t μ * Tw t w | (μ, w) ∈ ℤ^n × S_n}` spans `AffineGL R t n` over `R`. -/
theorem span_range_Xpow_mul_Tw :
    Submodule.span R
      (Set.range fun p : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦
        Xpow (R := R) t p.1 * Tw t p.2) = ⊤ := by
  let S : Submodule R (AffineGL R t n) :=
    Submodule.span R (Set.range fun p : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦ Xpow t p.1 * Tw t p.2)
  have hmem : ∀ μ w, Xpow (R := R) t μ * Tw t w ∈ S := fun μ w ↦ Submodule.subset_span ⟨(μ, w), rfl⟩
  have hofLaurent : ∀ (f : AddMonoidAlgebra R (Fin n → ℤ)) (w : Equiv.Perm (Fin n)),
      ofLaurent t f * Tw t w ∈ S := fun f w ↦ by
    induction f using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add μ r g _ _ ih =>
      rw [map_add, add_mul, ofLaurent_single, smul_mul_assoc]
      exact add_mem (Submodule.smul_mem S r (hmem μ w)) ih
  have hmul_gen : ∀ a : AffineGL R t n,
      (∀ μ w, a * (Xpow t μ * Tw t w) ∈ S) → ∀ y ∈ S, a * y ∈ S := fun a ha y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨⟨μ, w⟩, rfl⟩ := h; exact ha μ w
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem S r h1
  have hT : ∀ i, ∀ y ∈ S, T t i * y ∈ S := fun i ↦ hmul_gen (T t i) fun μ w ↦ by
    have hcomm := T_mul_Xpow_sub (R := R) (t := t) i μ
    rw [sub_eq_iff_eq_add] at hcomm
    rw [← mul_assoc, hcomm, add_mul, smul_mul_assoc, mul_assoc]
    refine add_mem (Submodule.smul_mem S _ (hofLaurent _ w)) ?_
    by_cases hd : (permCoxeterSystem n).IsLeftDescent w i
    · rw [T_mul_Tw_of_isLeftDescent hd, mul_add, mul_smul_comm, mul_smul_comm]
      exact add_mem (Submodule.smul_mem S _ (hmem _ _)) (Submodule.smul_mem S _ (hmem _ _))
    · rw [T_mul_Tw_of_not_isLeftDescent hd]; exact hmem _ _
  have hmul : ∀ x : AffineGL R t n, ∀ y ∈ S, x * y ∈ S := fun x ↦ by
    obtain ⟨z, rfl⟩ := mkAlgHom_surjective (R := R) (t := t) (n := n) x
    induction z using FreeAlgebra.induction with
    | grade0 r =>
      intro y hy; rw [AlgHom.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem S r hy
    | grade1 g =>
      cases g with
      | T i => exact hT i
      | X j =>
        exact hmul_gen (X t j) fun μ w ↦ by
          rw [← mul_assoc, ← Xpow_single_one, Xpow_mul_Xpow]; exact hmem _ _
      | Xinv j =>
        exact hmul_gen (↑(unitX t j)⁻¹ : AffineGL R t n) fun μ w ↦ by
          rw [← mul_assoc, ← Xpow_single_neg_one, Xpow_mul_Xpow]; exact hmem _ _
    | add a b ha hb => intro y hy; rw [map_add, add_mul]; exact add_mem (ha y hy) (hb y hy)
    | mul a b ha hb => intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  simpa only [mul_one] using hmul x 1 (by simpa [Xpow_zero, Tw_one] using hmem 0 1)
variable (t) in
/-- **PBW basis theorem for `AffineGL R t n`**: $\{X^\mu T_w : \mu \in \mathbb{Z}^n, w \in S_n\}$
is a free `R`-basis of `AffineGL R t n`. -/
noncomputable def basisXpowTw :
    Module.Basis ((Fin n → ℤ) × Equiv.Perm (Fin n)) R (AffineGL R t n) :=
  .mk linearIndependent_Xpow_mul_Tw span_range_Xpow_mul_Tw.ge
@[simp, grind =] theorem coe_basisXpowTw :
    ⇑(basisXpowTw (R := R) (n := n) t) = fun p ↦ Xpow t p.1 * Tw t p.2 :=
  Module.Basis.coe_mk _ _
@[simp, grind =] theorem basisXpowTw_repr_Xpow_mul_Tw (μ : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    (basisXpowTw (R := R) t).repr (Xpow t μ * Tw t w) = single (μ, w) 1 := by
  simpa only [coe_basisXpowTw] using (basisXpowTw (R := R) t).repr_self (μ, w)
/-- `AffineGL R t n` is a free `R`-module. -/
instance instModuleFree : Module.Free R (AffineGL R t n) :=
  .of_basis (basisXpowTw (R := R) (n := n) t)
variable (t) in
/-- `R`-linear isomorphism `AffineGL R t n ≃ₗ[R] ((Fin n → ℤ) →₀ FiniteGL R t n)` expressing
$\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n) \cong
\bigoplus_{\mu \in \mathbb{Z}^n} X^\mu \mathcal{H}_t(S_n)$. -/
noncomputable def laurentEquiv : AffineGL R t n ≃ₗ[R] ((Fin n → ℤ) →₀ FiniteGL R t n) :=
  (basisXpowTw t).equiv (Finsupp.basis fun _ ↦ FiniteGL.basisTw t)
    (Equiv.sigmaEquivProd (Fin n → ℤ) (Equiv.Perm (Fin n))).symm
/-- `laurentEquiv t` agrees with evaluating `regularRep t` at `single 0 1`. -/
theorem laurentEquiv_apply (x : AffineGL R t n) :
    laurentEquiv t x = regularRep t x (single 0 1) := by
  have key : (laurentEquiv (R := R) (n := n) t).toLinearMap = evalOne :=
    (basisXpowTw t).ext fun ⟨μ, w⟩ ↦ by
      rw [laurentEquiv, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp only [Equiv.sigmaEquivProd_symm_apply, Finsupp.coe_basis, FiniteGL.coe_basisTw,
        evalOne, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
        coe_basisXpowTw, regularRep_Xpow_mul_Tw_apply_one]
  exact LinearMap.congr_fun key x
@[simp, grind =] theorem laurentEquiv_Xpow_mul_ofFinite (μ : Fin n → ℤ) (h : FiniteGL R t n) :
    laurentEquiv t (Xpow t μ * ofFinite t h) = single μ h := by
  rw [laurentEquiv_apply, regularRep_Xpow_mul_ofFinite_apply_one]
@[simp, grind =] theorem laurentEquiv_symm_single (μ : Fin n → ℤ) (h : FiniteGL R t n) :
    (laurentEquiv t).symm (single μ h) = Xpow t μ * ofFinite t h := by
  rw [LinearEquiv.symm_apply_eq, laurentEquiv_Xpow_mul_ofFinite]
/-- The Demazure–Lusztig regular representation `regularRep t` is faithful. -/
theorem regularRep_injective : Function.Injective (regularRep (R := R) (n := n) t) := fun x y h ↦
  (laurentEquiv t).injective <| by rw [laurentEquiv_apply, laurentEquiv_apply, h]
variable (t) in
/-- `R`-linear projection extracting the `FiniteGL R t n`-coefficient of $X^\mu$. -/
noncomputable def laurentCoord (μ : Fin n → ℤ) : AffineGL R t n →ₗ[R] FiniteGL R t n :=
  (FunLike.evalLinearMap R _ μ).comp (laurentEquiv t).toLinearMap
@[simp, grind =] theorem laurentCoord_Xpow_mul_ofFinite (μ ν : Fin n → ℤ) (h : FiniteGL R t n) :
    laurentCoord t μ (Xpow t ν * ofFinite t h) = if ν = μ then h else 0 := by
  simp [laurentCoord, Finsupp.single_apply, eq_comm]
@[simp, grind =] theorem laurentCoord_ofFinite_zero (h : FiniteGL R t n) :
    laurentCoord t 0 (ofFinite t h) = h := by
  simpa [Xpow_zero] using laurentCoord_Xpow_mul_ofFinite (t := t) 0 0 h
/-- Uniqueness of coefficients in finite sums
$\sum_{\mu \in S} X^\mu \iota_{\mathrm{fin}}(f(\mu))$. -/
theorem sum_Xpow_mul_ofFinite_eq_iff {S : Finset (Fin n → ℤ)}
    {f g : (Fin n → ℤ) → FiniteGL R t n} :
    (∑ μ ∈ S, Xpow t μ * ofFinite t (f μ)) = (∑ μ ∈ S, Xpow t μ * ofFinite t (g μ)) ↔
      ∀ μ ∈ S, f μ = g μ := by
  refine ⟨fun h μ hμ ↦ ?_, fun h ↦ Finset.sum_congr rfl fun μ hμ ↦ by rw [h μ hμ]⟩
  simpa [map_sum, hμ] using congrArg (laurentCoord t μ) h
/-- The embedding `ofFinite t : FiniteGL R t n →ₐ[R] AffineGL R t n` is injective. -/
theorem ofFinite_injective : Function.Injective (ofFinite (R := R) (n := n) t) := fun h₁ h₂ h ↦ by
  simpa using congrArg (laurentCoord t 0) h
/-- `laurentCoord t μ` evaluates `ofLaurent t f` to the scalar `f.coeff μ` inside
`FiniteGL R t n`. -/
theorem laurentCoord_ofLaurent (μ : Fin n → ℤ) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    laurentCoord t μ (ofLaurent t f) = algebraMap R (FiniteGL R t n) (f.coeff μ) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add ν r g _ _ ih =>
    rw [map_add, map_add, ih, AddMonoidAlgebra.coeff_add, add_apply, map_add,
      ofLaurent_single, map_smul, ← mul_one (Xpow t ν), ← map_one (ofFinite t),
      laurentCoord_Xpow_mul_ofFinite, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : ν = μ
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [h, Ne.symm h]
/-- The Laurent embedding `ofLaurent t : AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] AffineGL R t n` is
injective. -/
theorem ofLaurent_injective : Function.Injective (ofLaurent (R := R) (n := n) t) := fun f g h ↦ by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ ?_)
  refine FiniteGL.algebraMap_injective (t := t) (n := n) ?_
  rw [← laurentCoord_ofLaurent, ← laurentCoord_ofLaurent, h]
/-- The scalar map `R → AffineGL R t n` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (AffineGL R t n)) := by
  have hcomp : algebraMap R (AffineGL R t n) = ofFinite t ∘ algebraMap R (FiniteGL R t n) := by
    ext r; exact (AlgHom.commutes (ofFinite t) r).symm
  rw [hcomp]
  exact ofFinite_injective.comp FiniteGL.algebraMap_injective
/-- Over a nontrivial commutative ring, `AffineGL R t n` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (AffineGL R t n) :=
  algebraMap_injective.nontrivial
end RegularRep

end AffineGL

end HeckeAlgebra
