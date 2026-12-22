module

public import PaperLib.NumberTheory.GaussSum.JacobiSum
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.LegendreSymbol.Complex
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Algebra.Group.AddChar.Equiv
import TauCeti.Algebra.Group.AddChar.Nat
import TauCeti.Algebra.Group.AddChar.Order
import TauCeti.Algebra.Group.AddChar.Pairing
import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Algebra.Group.AddChar.Reduction
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Group.AddChar.Valuation
import TauCeti.NumberTheory.MulChar.Real

/-!
# Multivariable Jacobi Sums, Diagonal Hypersurface Point Counts, and Weil Bounds

Multivariable Jacobi fiber sums over finite commutative rings, inductive recurrences, Gauss–Jacobi
factorization, Weil archimedean norms, and character-sum point-count formulas and Hasse–Weil
bounds for affine diagonal hypersurfaces over finite fields:

1. **Multivariable Jacobi fiber sums, symmetry, functoriality, unit rescaling, and recurrences**:
   for $c \in A$ and $\chi_1, \dots, \chi_m \in \mathrm{MulChar}(A, R)$ over a finite commutative
   ring $A$, `MulChar.multiJacobiFiber c χ` sums $\prod_i \chi_i(x_i)$ over $\sum_i x_i = c$,
   specializing to `MulChar.multiJacobiSum` ($c = 1$) and `MulChar.homogJacobiSum` ($c = 0$), with
   $S_m$-symmetry, ring-homomorphism and `star` equivariance, unit rescaling, binary compatibility
   with `jacobiSum`, homogeneous evaluation across generic ($\prod_i \chi_i \neq 1$) and resonant
   ($\prod_i \chi_i = 1$) tuples, and the universal inductive recurrence.
2. **Multivariable Gauss–Jacobi factorization and Weil archimedean norms**:
   over a finite field $F$ of cardinality $q = |F|$, generic tuples ($\prod_i \chi_i \neq 1$)
   satisfy $g(\prod_i \chi_i, \psi)\,J(\chi) = \prod_i g(\chi_i, \psi)$ for every $\psi$, while
   resonant nontrivial tuples ($\chi_i \neq 1$, $\prod_i \chi_i = 1$, $m \ge 2$) satisfy
   $J(\chi_1, \dots, \chi_m) = -\chi_m(-1)\,J(\chi_1, \dots, \chi_{m-1})$ and
   $\prod_i g(\chi_i, \psi) = \chi_m(-1)\,q\,J(\chi_1, \dots, \chi_{m-1})$ ($\psi \neq 1$). Over
   $\mathbb{C}$, nontrivial tuples have norm $q^{(m-1)/2}$ (generic) or $q^{(m-2)/2}$ and
   homogeneous norm $(q - 1)\,q^{(m-2)/2}$ (resonant), with bound $|J(\chi)| \le q^{(m-1)/2}$.
3. **Weil point-count expansion and Hasse–Weil bounds for affine diagonal hypersurfaces**:
   for $a_i \in F^\times$, $d_i \ge 1$, and $b \in F$, `MulChar.diagonalPointCount a d b` expands
   via `MulChar.nontrivialTorsionFinset` and `MulChar.multiJacobiFiber`, giving the inhomogeneous
   ($b \neq 0$) and homogeneous ($b = 0$, $m \ge 2$, via `MulChar.diagonalResonantCount`)
   Hasse–Weil bounds, illustrated on `ZMod 5`.

## Main declarations

- `MulChar.multiJacobiFiber`, `MulChar.multiJacobiSum`, `MulChar.homogJacobiSum`,
  `MulChar.diagonalPointCount`, `MulChar.diagonalResonantFinset`, `MulChar.diagonalResonantCount`:
  multivariable Jacobi fiber, unit-hyperplane, and homogeneous sums, affine diagonal solution
  counts, and resonant character-tuple finsets and counts.
- `MulChar.multiJacobiFiber_perm`, `MulChar.multiJacobiFiber_ringHomComp`,
  `MulChar.map_multiJacobiFiber`, `MulChar.star_multiJacobiFiber`,
  `MulChar.multiJacobiFiber_mul_unit`, `MulChar.multiJacobiFiber_unit_eq`,
  `MulChar.multiJacobiSum_two`, `MulChar.homogJacobiSum_eq_zero_of_prod_ne_one`,
  `MulChar.homogJacobiSum_of_prod_eq_one`, `MulChar.multiJacobiSum_succ`: symmetry, functoriality,
  unit rescaling, binary compatibility, homogeneous evaluation, and inductive recurrence.
- `MulChar.gaussSum_prod_mul_multiJacobiSum`, `MulChar.multiJacobiSum_of_prod_eq_one`,
  `MulChar.prod_gaussSum_of_prod_eq_one`, `MulChar.norm_multiJacobiSum_of_prod_ne_one`,
  `MulChar.norm_multiJacobiSum_of_prod_eq_one`, `MulChar.norm_homogJacobiSum_of_prod_eq_one`,
  `MulChar.norm_multiJacobiSum_le`: multivariable Gauss–Jacobi factorizations, resonant
  reductions, and Weil archimedean norm equalities and bounds.
- `MulChar.card_nontrivialTorsionFinset_complex`, `MulChar.diagonalPointCount_eq`,
  `MulChar.abs_diagonalPointCount_sub_le_of_ne_zero`,
  `MulChar.abs_diagonalPointCount_zero_sub_le`,
  `MulChar.diagonalPointCount_conic_zmod_five`,
  `MulChar.abs_diagonalPointCount_conic_zmod_five_le`: nontrivial torsion count, exact Jacobi-sum
  point-count expansion, inhomogeneous and homogeneous Hasse–Weil bounds, and `ZMod 5` witnesses.
-/

public section

namespace MulChar

section ProdApply

variable {M R ι : Type*} [CommMonoid M] [CommMonoidWithZero R]

private lemma prod_apply_unit_finset (s : Finset ι) (χ : ι → MulChar M R) (u : Mˣ) :
    (∏ i ∈ s, χ i) (u : M) = ∏ i ∈ s, χ i (u : M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_apply_coe]
  | @insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, ih, Finset.prod_insert ha]

private lemma prod_apply_of_nonempty_finset {s : Finset ι} (hs : s.Nonempty)
    (χ : ι → MulChar M R) (x : M) :
    (∏ i ∈ s, χ i) x = ∏ i ∈ s, χ i x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx; exact prod_apply_unit_finset s χ u
  · obtain ⟨i₀, hi₀⟩ := hs
    rw [(∏ i ∈ s, χ i).map_nonunit hx, Finset.prod_eq_zero hi₀ ((χ i₀).map_nonunit hx)]

private lemma prod_apply_univ_of_nonempty [Fintype ι] [Nonempty ι]
    (χ : ι → MulChar M R) (x : M) :
    (∏ i, χ i) x = ∏ i, χ i x :=
  prod_apply_of_nonempty_finset Finset.univ_nonempty χ x

end ProdApply

/-! ### 1. Multivariable Jacobi fiber sums, symmetry, functoriality, and unit rescaling -/

section Fiber

variable {A R S : Type*} [CommRing A] [Fintype A] [CommRing R] [CommRing S]

/-- Multivariable Jacobi fiber sum
$J_c(\chi_1, \dots, \chi_m) = \sum_{x_1 + \cdots + x_m = c} \prod_{i=1}^m \chi_i(x_i)$ over a finite
commutative ring $A$ with values in a commutative ring $R$. -/
noncomputable def multiJacobiFiber {m : ℕ} (c : A) (χ : Fin m → MulChar A R) : R := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin m → A ↦ ∑ i, x i = c), ∏ i, χ i (x i)

/-- Defining hyperplane-sum presentation of `MulChar.multiJacobiFiber`. -/
theorem multiJacobiFiber_def [DecidableEq A] {m : ℕ} (c : A) (χ : Fin m → MulChar A R) :
    multiJacobiFiber c χ =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → A ↦ ∑ i, x i = c), ∏ i, χ i (x i) := by
  dsimp only [multiJacobiFiber]; congr 1; ext x; simp

/-- Multivariable Jacobi sum $J(\chi_1, \dots, \chi_m) = J_1(\chi_1, \dots, \chi_m)$ over the unit
affine hyperplane $x_1 + \cdots + x_m = 1$. -/
noncomputable def multiJacobiSum {m : ℕ} (χ : Fin m → MulChar A R) : R :=
  multiJacobiFiber 1 χ

/-- Defining equality `multiJacobiSum χ = multiJacobiFiber 1 χ`. -/
theorem multiJacobiSum_def {m : ℕ} (χ : Fin m → MulChar A R) :
    multiJacobiSum χ = multiJacobiFiber 1 χ := by rfl

/-- Homogeneous multivariable Jacobi sum $J_0(\chi_1, \dots, \chi_m)$ over the homogeneous
hyperplane $x_1 + \cdots + x_m = 0$. -/
noncomputable def homogJacobiSum {m : ℕ} (χ : Fin m → MulChar A R) : R :=
  multiJacobiFiber 0 χ

/-- Defining equality `homogJacobiSum χ = multiJacobiFiber 0 χ`. -/
theorem homogJacobiSum_def {m : ℕ} (χ : Fin m → MulChar A R) :
    homogJacobiSum χ = multiJacobiFiber 0 χ := by rfl

/-- On a `1`-tuple of characters, `MulChar.multiJacobiFiber c χ` evaluates to `χ 0 c`. -/
@[simp, grind =]
theorem multiJacobiFiber_one_tuple (c : A) (χ : Fin 1 → MulChar A R) :
    multiJacobiFiber c χ = χ 0 c := by
  classical
  rw [multiJacobiFiber_def, show (Finset.univ.filter fun x : Fin 1 → A ↦ ∑ i, x i = c) =
    {fun _ ↦ c} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, Fin.sum_univ_one, true_and,
        Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h, fun h ↦ congrFun h 0⟩,
    Finset.sum_singleton, Fin.prod_univ_one]

/-- On a `1`-tuple of characters, `MulChar.multiJacobiSum χ` equals `1`. -/
@[simp, grind =]
theorem multiJacobiSum_one_tuple (χ : Fin 1 → MulChar A R) :
    multiJacobiSum χ = 1 := by
  rw [multiJacobiSum_def, multiJacobiFiber_one_tuple, MulChar.map_one]

/-- Over a nontrivial finite commutative ring `A`, `MulChar.homogJacobiSum χ` vanishes on every
`1`-tuple of characters. -/
@[simp, grind =]
theorem homogJacobiSum_one_tuple [Nontrivial A] (χ : Fin 1 → MulChar A R) :
    homogJacobiSum χ = 0 := by
  rw [homogJacobiSum_def, multiJacobiFiber_one_tuple, MulChar.map_zero]

/-- Permutation symmetry $J_c(\chi_{\sigma(1)}, \dots, \chi_{\sigma(m)}) = J_c(\chi_1, \dots,
\chi_m)$ of `MulChar.multiJacobiFiber` under $\sigma \in S_m$. -/
theorem multiJacobiFiber_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : A)
    (χ : Fin m → MulChar A R) :
    multiJacobiFiber c (χ ∘ σ) = multiJacobiFiber c χ := by
  classical
  rw [multiJacobiFiber_def, multiJacobiFiber_def]
  refine Finset.sum_bij (fun x _ ↦ x ∘ σ.symm)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Equiv.sum_comp σ.symm x).trans (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ i))
    (fun y hy ↦ ⟨y ∘ σ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Equiv.sum_comp σ y).trans (Finset.mem_filter.mp hy).2⟩,
      funext fun _ ↦ by simp⟩)
    (fun x _ ↦
      (by simp : ∏ i, χ (σ i) (x i) = ∏ i, χ (σ i) ((x ∘ σ.symm) (σ i))).trans
        (Equiv.prod_comp σ fun i ↦ χ i ((x ∘ σ.symm) i)))

/-- Functoriality of `MulChar.multiJacobiFiber` along a ring homomorphism $f : R \to+* S$:
$J_c(f \circ \chi_1, \dots, f \circ \chi_m) = f(J_c(\chi_1, \dots, \chi_m))$. -/
theorem multiJacobiFiber_ringHomComp {m : ℕ} (f : R →+* S) (c : A)
    (χ : Fin m → MulChar A R) :
    multiJacobiFiber c (fun i ↦ (χ i).ringHomComp f) = f (multiJacobiFiber c χ) := by
  classical simp only [multiJacobiFiber_def, map_sum, map_prod, ringHomComp_apply]

/-- Applying a ring homomorphism $f : R \to+* S$ to `MulChar.multiJacobiFiber` post-composes each
character with $f$. -/
theorem map_multiJacobiFiber {m : ℕ} (f : R →+* S) (c : A) (χ : Fin m → MulChar A R) :
    f (multiJacobiFiber c χ) = multiJacobiFiber c (fun i ↦ (χ i).ringHomComp f) :=
  (multiJacobiFiber_ringHomComp f c χ).symm

/-- Complex conjugation on `MulChar.multiJacobiFiber` inverts every character in the tuple. -/
@[simp, grind =]
theorem star_multiJacobiFiber {m : ℕ} (c : A) (χ : Fin m → MulChar A ℂ) :
    star (multiJacobiFiber c χ) = multiJacobiFiber c (fun i ↦ (χ i)⁻¹) := by
  rw [← starRingEnd_apply, map_multiJacobiFiber]; congr 1; funext i; exact star_eq_inv (χ i)

/-- Unit scaling of the fiber parameter: for $u \in A^\times$ and $c \in A$,
$J_{u c}(\chi_1, \dots, \chi_m) = \bigl(\prod_{i=1}^m \chi_i(u)\bigr)\,J_c(\chi_1, \dots,
\chi_m)$. -/
theorem multiJacobiFiber_mul_unit {m : ℕ} (u : Aˣ) (c : A) (χ : Fin m → MulChar A R) :
    multiJacobiFiber ((u : A) * c) χ = (∏ i, χ i (u : A)) * multiJacobiFiber c χ := by
  classical
  rw [multiJacobiFiber_def, multiJacobiFiber_def, Finset.mul_sum]
  refine Finset.sum_bij (fun x _ i ↦ ↑u⁻¹ * x i)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← Finset.mul_sum, (Finset.mem_filter.mp hx).2, Units.inv_mul_cancel_left]⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrArg ((u : A) * ·) (congrFun h i))
    (fun y hy ↦ ⟨fun i ↦ (u : A) * y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← Finset.mul_sum, (Finset.mem_filter.mp hy).2]⟩, funext fun _ ↦ by simp⟩)
    (fun x _ ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← map_mul, Units.mul_inv_cancel_left])

/-- Unit fiber evaluation: for every unit $u \in A^\times$,
$J_u(\chi_1, \dots, \chi_m) = \bigl(\prod_{i=1}^m \chi_i(u)\bigr)\,J(\chi_1, \dots, \chi_m)$. -/
theorem multiJacobiFiber_unit_eq {m : ℕ} (u : Aˣ) (χ : Fin m → MulChar A R) :
    multiJacobiFiber (u : A) χ = (∏ i, χ i (u : A)) * multiJacobiSum χ := by
  simpa [multiJacobiSum_def] using multiJacobiFiber_mul_unit u 1 χ

/-- Compatibility of `MulChar.multiJacobiSum` at $m = 2$ with Mathlib's binary `jacobiSum`. -/
theorem multiJacobiSum_two (χ₁ χ₂ : MulChar A R) :
    multiJacobiSum ![χ₁, χ₂] = jacobiSum χ₁ χ₂ := by
  classical
  rw [multiJacobiSum_def, multiJacobiFiber_def, jacobiSum]
  refine Finset.sum_bij (fun x _ ↦ x 0) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun a _ ↦ ⟨![a, 1 - a], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.sum_univ_two]; simp⟩, rfl⟩)
    (fun x hx ↦ ?_)
  · have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
    rw [Fin.sum_univ_two] at h1 h2
    funext i; fin_cases i
    · exact h
    · change x₁ 1 = x₂ 1; linear_combination h1 - h2 - h
  · have hsum := (Finset.mem_filter.mp hx).2
    rw [Fin.sum_univ_two] at hsum
    have hx1 : x 1 = 1 - x 0 := by linear_combination hsum
    rw [Fin.prod_univ_two, hx1]; rfl

/-- Hyperplane slicing along the last coordinate: for $\chi : \mathrm{Fin}(n + 1) \to
\mathrm{MulChar}(A, R)$ and $c \in A$,
$J_c(\chi_1, \dots, \chi_{n+1}) = \sum_{s \in A} J_s(\chi_1, \dots, \chi_n)\,\chi_{n+1}(c - s)$. -/
theorem multiJacobiFiber_snoc {n : ℕ} (c : A) (χ : Fin (n + 1) → MulChar A R) :
    multiJacobiFiber c χ =
      ∑ s : A, multiJacobiFiber s (Fin.init χ) * χ (Fin.last n) (c - s) := by
  classical
  simp_rw [multiJacobiFiber_def, Finset.sum_mul, Finset.sum_filter]
  have hrhs : (∑ s : A, ∑ y : Fin n → A,
      if ∑ i, y i = s then (∏ i, Fin.init χ i (y i)) * χ (Fin.last n) (c - s) else 0) =
      ∑ y : Fin n → A, (∏ i, Fin.init χ i (y i)) * χ (Fin.last n) (c - ∑ i, y i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (∑ i, y i)
      (fun s ↦ (∏ i, Fin.init χ i (y i)) * χ (Fin.last n) (c - s))]
    simp
  rw [hrhs, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ Fin.init x) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun y _ ↦ ⟨Fin.snoc y (c - ∑ i, y i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.sum_univ_castSucc]; simp⟩, by simp⟩)
    (fun x hx ↦ ?_)
  · have hs1 := (Finset.mem_filter.mp hx₁).2; have hs2 := (Finset.mem_filter.mp hx₂).2
    rw [Fin.sum_univ_castSucc] at hs1 hs2
    have hsum_init : ∑ i : Fin n, x₁ i.castSucc = ∑ i : Fin n, x₂ i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ congrFun h i
    have hlast : x₁ (Fin.last n) = x₂ (Fin.last n) := by
      rw [hsum_init] at hs1; linear_combination hs1 - hs2
    rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h, hlast]
  · have hs := (Finset.mem_filter.mp hx).2
    rw [Fin.sum_univ_castSucc] at hs
    rw [Fin.prod_univ_castSucc]
    congr 1
    change χ (Fin.last n) (x (Fin.last n)) = χ (Fin.last n) (c - ∑ i : Fin n, x i.castSucc)
    congr 1; linear_combination hs

/-- Grouping $\prod_{i=1}^m g(\chi_i, \psi)$ by additive fibers $x_1 + \cdots + x_m = c$ over any
finite commutative ring $A$ yields $\sum_{c \in A} J_c(\chi_1, \dots, \chi_m)\,\psi(c)$. -/
theorem prod_gaussSum_eq_sum_multiJacobiFiber {m : ℕ} (χ : Fin m → MulChar A R)
    (ψ : AddChar A R) :
    ∏ i, gaussSum (χ i) ψ = ∑ c : A, multiJacobiFiber c χ * ψ c := by
  classical
  simp_rw [gaussSum]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib, ← AddChar.map_sum_eq_prod ψ Finset.univ,
    multiJacobiFiber_def, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (∑ i, x i) (fun c ↦ (∏ i, χ i (x i)) * ψ c)]
  simp

end Fiber

/-! ### 2. Homogeneous evaluation, inductive recurrence, and Gauss–Jacobi factorization -/

section FieldRecurrenceAndGauss

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- Over a finite field $F$ and integral domain $R$, if $\prod_{i=1}^m \chi_i \neq 1$, then the
homogeneous Jacobi sum $J_0(\chi_1, \dots, \chi_m)$ vanishes. -/
theorem homogJacobiSum_eq_zero_of_prod_ne_one [IsDomain R] {m : ℕ}
    {χ : Fin m → MulChar F R} (h : ∏ i, χ i ≠ 1) :
    homogJacobiSum χ = 0 := by
  have hex : ∃ u : Fˣ, (∏ i, χ i) (u : F) ≠ 1 := by
    by_contra! hall
    exact h (MulChar.ext fun u ↦ (hall u).trans (MulChar.one_apply_coe u).symm)
  obtain ⟨u, hu⟩ := hex
  have hscale := multiJacobiFiber_mul_unit u 0 χ
  rw [mul_zero, ← homogJacobiSum_def, ← prod_apply_unit_finset Finset.univ χ u] at hscale
  have hzero : ((∏ i, χ i) (u : F) - 1) * homogJacobiSum χ = 0 := by linear_combination -hscale
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu)

/-- Resonant homogeneous evaluation over a finite field $F$ ($m = n + 2 \ge 2$): when
$\prod_{i=1}^m \chi_i = 1$,
$J_0(\chi_1, \dots, \chi_m) = \chi_m(-1)\,(|F| - 1)\,J(\chi_1, \dots, \chi_{m-1})$. -/
theorem homogJacobiSum_of_prod_eq_one {n : ℕ} {χ : Fin (n + 2) → MulChar F R}
    (h : ∏ i, χ i = 1) :
    homogJacobiSum χ =
      χ (Fin.last (n + 1)) (-1) * ((Fintype.card F - 1 : ℕ) : R) *
        multiJacobiSum (Fin.init χ) := by
  classical
  rw [homogJacobiSum_def, multiJacobiFiber_snoc,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), sub_zero, MulChar.map_zero, mul_zero,
    zero_add]
  have hsum : ∑ s ∈ Finset.univ.erase (0 : F),
      multiJacobiFiber s (Fin.init χ) * χ (Fin.last (n + 1)) (0 - s) =
      ∑ _ ∈ Finset.univ.erase (0 : F),
        χ (Fin.last (n + 1)) (-1) * multiJacobiSum (Fin.init χ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    let u : Fˣ := Units.mk0 s (Finset.ne_of_mem_erase hs)
    have hs_eq : s = (u : F) := rfl
    rw [zero_sub, hs_eq, multiJacobiFiber_unit_eq u (Fin.init χ),
      show -(u : F) = (-1 : F) * (u : F) by ring, map_mul]
    have hprod_u :
        (∏ i : Fin (n + 1), Fin.init χ i (u : F)) * χ (Fin.last (n + 1)) (u : F) = 1 := by
      have h1 : (∏ i : Fin (n + 2), χ i) (u : F) = 1 := by rw [h, MulChar.one_apply_coe]
      rw [prod_apply_unit_finset Finset.univ χ u, Fin.prod_univ_castSucc] at h1
      exact h1
    calc ((∏ i : Fin (n + 1), Fin.init χ i (u : F)) * multiJacobiSum (Fin.init χ)) *
          (χ (Fin.last (n + 1)) (-1) * χ (Fin.last (n + 1)) (u : F))
      _ = χ (Fin.last (n + 1)) (-1) * multiJacobiSum (Fin.init χ) *
          ((∏ i : Fin (n + 1), Fin.init χ i (u : F)) * χ (Fin.last (n + 1)) (u : F)) := by ring
      _ = χ (Fin.last (n + 1)) (-1) * multiJacobiSum (Fin.init χ) := by rw [hprod_u, mul_one]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Ring-subtraction form of `MulChar.homogJacobiSum_of_prod_eq_one`. -/
theorem homogJacobiSum_of_prod_eq_one_sub {n : ℕ} {χ : Fin (n + 2) → MulChar F R}
    (h : ∏ i, χ i = 1) :
    homogJacobiSum χ =
      χ (Fin.last (n + 1)) (-1) * ((Fintype.card F : R) - 1) * multiJacobiSum (Fin.init χ) := by
  rw [homogJacobiSum_of_prod_eq_one h, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card),
    Nat.cast_one]

/-- Universal inductive recurrence for `MulChar.multiJacobiSum` over a finite field $F$ and any
commutative ring $R$ ($m = n + 2 \ge 2$):
$J(\chi_1, \dots, \chi_m) = J_0(\chi_1, \dots, \chi_{m-1}) + J(\chi_1 \cdots \chi_{m-1},
\chi_m)\,J(\chi_1, \dots, \chi_{m-1})$. -/
theorem multiJacobiSum_succ {n : ℕ} (χ : Fin (n + 2) → MulChar F R) :
    multiJacobiSum χ =
      homogJacobiSum (Fin.init χ) +
        jacobiSum (∏ i : Fin (n + 1), Fin.init χ i) (χ (Fin.last (n + 1))) *
          multiJacobiSum (Fin.init χ) := by
  classical
  rw [multiJacobiSum_def, multiJacobiFiber_snoc,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), sub_zero, MulChar.map_one, mul_one,
    ← homogJacobiSum_def]
  congr 1
  rw [jacobiSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    (∏ i : Fin (n + 1), Fin.init χ i).map_zero, zero_mul, zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  let u : Fˣ := Units.mk0 s (Finset.ne_of_mem_erase hs)
  have hs_eq : s = (u : F) := rfl
  rw [hs_eq, multiJacobiFiber_unit_eq u (Fin.init χ), prod_apply_univ_of_nonempty]
  ring

/-- **Generic multivariable Gauss–Jacobi factorization**: over a finite field $F$ and integral
domain $R$, whenever $\prod_{i=1}^m \chi_i \neq 1$, we have
$g(\prod_{i=1}^m \chi_i, \psi)\,J(\chi_1, \dots, \chi_m) = \prod_{i=1}^m g(\chi_i, \psi)$ for every
additive character $\psi : \mathrm{AddChar}(F, R)$. -/
theorem gaussSum_prod_mul_multiJacobiSum [IsDomain R] {m : ℕ}
    {χ : Fin m → MulChar F R} (hχ : ∏ i, χ i ≠ 1) (ψ : AddChar F R) :
    gaussSum (∏ i, χ i) ψ * multiJacobiSum χ = ∏ i, gaussSum (χ i) ψ := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hχ
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [prod_gaussSum_eq_sum_multiJacobiFiber,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    ← homogJacobiSum_def, homogJacobiSum_eq_zero_of_prod_ne_one hχ, zero_mul, zero_add,
    gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    (∏ i, χ i).map_zero, zero_mul, zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  let u : Fˣ := Units.mk0 c (Finset.ne_of_mem_erase hc)
  have hc_eq : c = (u : F) := rfl
  rw [hc_eq, multiJacobiFiber_unit_eq u χ, prod_apply_univ_of_nonempty]
  ring

/-- **Resonant Jacobi reduction**: over a finite field $F$ and integral domain $R$, if $m = n + 2
\ge 2$, $\chi_m \neq 1$, and $\prod_{i=1}^m \chi_i = 1$, then
$J(\chi_1, \dots, \chi_m) = -\chi_m(-1)\,J(\chi_1, \dots, \chi_{m-1})$. -/
theorem multiJacobiSum_of_prod_eq_one [IsDomain R] {n : ℕ}
    {χ : Fin (n + 2) → MulChar F R} (hlast : χ (Fin.last (n + 1)) ≠ 1)
    (hprod : ∏ i, χ i = 1) :
    multiJacobiSum χ = -χ (Fin.last (n + 1)) (-1) * multiJacobiSum (Fin.init χ) := by
  have hmul : (∏ i : Fin (n + 1), Fin.init χ i) * χ (Fin.last (n + 1)) = 1 := by
    simpa only [Fin.prod_univ_castSucc, Fin.init] using hprod
  have hinit_ne : ∏ i : Fin (n + 1), Fin.init χ i ≠ 1 := fun h1 ↦
    hlast (by rw [h1, one_mul] at hmul; exact hmul)
  rw [multiJacobiSum_succ, homogJacobiSum_eq_zero_of_prod_ne_one hinit_ne, zero_add,
    jacobiSum_of_mul_eq_one hmul hinit_ne]
  have heq : ∏ i : Fin (n + 1), Fin.init χ i = (χ (Fin.last (n + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have hneg : (-1 : F) = ((-1 : Fˣ) : F) := by simp
  have hinv : (∏ i : Fin (n + 1), Fin.init χ i) (-1) = χ (Fin.last (n + 1)) (-1) := by
    rw [heq, hneg, inv_apply_unit (χ (Fin.last (n + 1))) (-1 : Fˣ)]; simp
  rw [hinv]

/-- **Resonant multivariable Gauss-sum product**: over a finite field $F$ and integral domain $R$,
if $m = n + 2 \ge 2$, $\chi_m \neq 1$, $\prod_{i=1}^m \chi_i = 1$, and $\psi : \mathrm{AddChar}(F,
R)$ is nontrivial ($\psi \neq 1$), then
$\prod_{i=1}^m g(\chi_i, \psi) = \chi_m(-1)\,|F|\,J(\chi_1, \dots, \chi_{m-1})$. -/
theorem prod_gaussSum_of_prod_eq_one [IsDomain R] {n : ℕ}
    {χ : Fin (n + 2) → MulChar F R} (hlast : χ (Fin.last (n + 1)) ≠ 1)
    (hprod : ∏ i, χ i = 1) {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    ∏ i, gaussSum (χ i) ψ =
      χ (Fin.last (n + 1)) (-1) * (Fintype.card F : R) * multiJacobiSum (Fin.init χ) := by
  have hmul : (∏ i : Fin (n + 1), Fin.init χ i) * χ (Fin.last (n + 1)) = 1 := by
    simpa only [Fin.prod_univ_castSucc, Fin.init] using hprod
  have heq : ∏ i : Fin (n + 1), Fin.init χ i = (χ (Fin.last (n + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have hinit_ne : ∏ i : Fin (n + 1), Fin.init χ i ≠ 1 := by rw [heq, inv_ne_one]; exact hlast
  have hsplit : ∏ i, gaussSum (χ i) ψ =
      (∏ i : Fin (n + 1), gaussSum (Fin.init χ i) ψ) * gaussSum (χ (Fin.last (n + 1))) ψ := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hsplit, ← gaussSum_prod_mul_multiJacobiSum hinit_ne ψ, heq]
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hneg : (-1 : F) = ((-1 : Fˣ) : F) := by simp
  have hg : gaussSum (χ (Fin.last (n + 1)))⁻¹ ψ * gaussSum (χ (Fin.last (n + 1))) ψ =
      χ (Fin.last (n + 1)) (-1) * (Fintype.card F : R) := by
    rw [mul_comm, ← mul_gaussSum_inv_eq_gaussSum (χ (Fin.last (n + 1)))⁻¹ ψ,
      ← mul_assoc, mul_right_comm (gaussSum (χ (Fin.last (n + 1))) ψ),
      gaussSum_mul_gaussSum_eq_card hlast hprim, hneg,
      inv_apply_unit (χ (Fin.last (n + 1))) (-1 : Fˣ)]
    simp [mul_comm]
  calc (gaussSum (χ (Fin.last (n + 1)))⁻¹ ψ * multiJacobiSum (Fin.init χ)) *
        gaussSum (χ (Fin.last (n + 1))) ψ
    _ = (gaussSum (χ (Fin.last (n + 1)))⁻¹ ψ * gaussSum (χ (Fin.last (n + 1))) ψ) *
        multiJacobiSum (Fin.init χ) := by ring
    _ = χ (Fin.last (n + 1)) (-1) * (Fintype.card F : R) *
        multiJacobiSum (Fin.init χ) := by rw [hg]

end FieldRecurrenceAndGauss

/-! ### 3. Weil archimedean norms for multivariable Jacobi sums over `ℂ` -/

private lemma rpow_half_eq_sqrt_pow (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    q ^ ((k : ℝ) / 2) = Real.sqrt q ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq, one_div_mul_eq_div]

section WeilNorms

variable {F : Type*} [Field F] [Fintype F]

/-- **Weil archimedean norm (generic `Real.sqrt` form)**: for nontrivial complex characters
$\chi_1, \dots, \chi_m \neq 1$ on a finite field $F$ with $\prod_{i=1}^m \chi_i \neq 1$,
$\|J(\chi_1, \dots, \chi_m)\| = (\sqrt{|F|})^{m-1}$. -/
theorem norm_multiJacobiSum_of_prod_ne_one_sqrt {m : ℕ} {χ : Fin m → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ = Real.sqrt (Fintype.card F) ^ (m - 1) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; simp at hprod
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hfac := congrArg norm (gaussSum_prod_mul_multiJacobiSum hprod ψ)
  rw [norm_mul, norm_prod, TauCeti.norm_gaussSum hprod hψ,
    show ∏ i : Fin m, ‖gaussSum (χ i) ψ‖ = Real.sqrt (Fintype.card F) ^ m by
      simp [fun i ↦ TauCeti.norm_gaussSum (hnt i) hψ]] at hfac
  have hsqrt_ne : Real.sqrt (Fintype.card F) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  apply mul_left_cancel₀ hsqrt_ne
  rw [hfac, ← pow_succ', Nat.sub_add_cancel hm]

/-- **Weil archimedean norm (generic half-integer `rpow` form)**: for nontrivial complex characters
$\chi_1, \dots, \chi_m \neq 1$ on a finite field $F$ with $\prod_{i=1}^m \chi_i \neq 1$,
$\|J(\chi_1, \dots, \chi_m)\| = |F|^{(m - 1) / 2}$. -/
theorem norm_multiJacobiSum_of_prod_ne_one {m : ℕ} {χ : Fin m → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ = (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; simp at hprod
  rw [norm_multiJacobiSum_of_prod_ne_one_sqrt hnt hprod,
    show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
    rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) (m - 1)]

/-- **Weil archimedean norm (resonant `Real.sqrt` form)**: for nontrivial complex characters
$\chi_1, \dots, \chi_{n+2} \neq 1$ on $F$ with $\prod_i \chi_i = 1$,
$\|J(\chi_1, \dots, \chi_{n+2})\| = (\sqrt{|F|})^n$. -/
theorem norm_multiJacobiSum_of_prod_eq_one_sqrt {n : ℕ} {χ : Fin (n + 2) → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖multiJacobiSum χ‖ = Real.sqrt (Fintype.card F) ^ n := by
  have hmul : (∏ i : Fin (n + 1), Fin.init χ i) * χ (Fin.last (n + 1)) = 1 := by
    simpa only [Fin.prod_univ_castSucc, Fin.init] using hprod
  have hinit_prod : ∏ i : Fin (n + 1), Fin.init χ i ≠ 1 := fun h1 ↦
    hnt (Fin.last (n + 1)) (by rw [h1, one_mul] at hmul; exact hmul)
  rw [multiJacobiSum_of_prod_eq_one (hnt (Fin.last (n + 1))) hprod, norm_mul, norm_neg,
    show (-1 : F) = ((-1 : Fˣ) : F) by simp, norm_apply_unit _ (-1 : Fˣ), one_mul,
    norm_multiJacobiSum_of_prod_ne_one_sqrt
      (χ := Fin.init χ) (fun i ↦ hnt i.castSucc) hinit_prod,
    Nat.add_sub_cancel]

/-- **Weil archimedean norm (resonant half-integer `rpow` form)**: for nontrivial complex characters
$\chi_1, \dots, \chi_{n+2} \neq 1$ on $F$ with $\prod_i \chi_i = 1$,
$\|J(\chi_1, \dots, \chi_{n+2})\| = |F|^{n / 2}$ (i.e., $|F|^{(m - 2)/2}$ at $m = n + 2$). -/
theorem norm_multiJacobiSum_of_prod_eq_one {n : ℕ} {χ : Fin (n + 2) → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖multiJacobiSum χ‖ = (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  rw [norm_multiJacobiSum_of_prod_eq_one_sqrt hnt hprod,
    rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) n]

/-- **Weil archimedean norm for resonant homogeneous Jacobi sums (`Real.sqrt` form)**: for
nontrivial complex characters $\chi_1, \dots, \chi_{n+2} \neq 1$ on $F$ with $\prod_i \chi_i = 1$,
$\|J_0(\chi_1, \dots, \chi_{n+2})\| = (|F| - 1)\,(\sqrt{|F|})^n$. -/
theorem norm_homogJacobiSum_of_prod_eq_one_sqrt {n : ℕ} {χ : Fin (n + 2) → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖homogJacobiSum χ‖ = ((Fintype.card F : ℝ) - 1) * Real.sqrt (Fintype.card F) ^ n := by
  have hmul : (∏ i : Fin (n + 1), Fin.init χ i) * χ (Fin.last (n + 1)) = 1 := by
    simpa only [Fin.prod_univ_castSucc, Fin.init] using hprod
  have hinit_prod : ∏ i : Fin (n + 1), Fin.init χ i ≠ 1 := fun h1 ↦
    hnt (Fin.last (n + 1)) (by rw [h1, one_mul] at hmul; exact hmul)
  rw [homogJacobiSum_of_prod_eq_one hprod, norm_mul, norm_mul,
    show (-1 : F) = ((-1 : Fˣ) : F) by simp, norm_apply_unit _ (-1 : Fˣ), one_mul,
    Complex.norm_natCast, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one,
    norm_multiJacobiSum_of_prod_ne_one_sqrt
      (χ := Fin.init χ) (fun i ↦ hnt i.castSucc) hinit_prod,
    Nat.add_sub_cancel]

/-- **Weil archimedean norm for resonant homogeneous Jacobi sums (`rpow` form)**: for nontrivial
complex characters $\chi_1, \dots, \chi_{n+2} \neq 1$ on $F$ with $\prod_i \chi_i = 1$,
$\|J_0(\chi_1, \dots, \chi_{n+2})\| = (|F| - 1)\,|F|^{n / 2}$. -/
theorem norm_homogJacobiSum_of_prod_eq_one {n : ℕ} {χ : Fin (n + 2) → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖homogJacobiSum χ‖ =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  rw [norm_homogJacobiSum_of_prod_eq_one_sqrt hnt hprod,
    rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) n]

/-- **Uniform Weil archimedean upper bound (`Real.sqrt` form)**: for any $m \ge 1$ and nontrivial
complex characters $\chi_1, \dots, \chi_m \neq 1$ on $F$ (whether generic or resonant),
$\|J(\chi_1, \dots, \chi_m)\| \le (\sqrt{|F|})^{m - 1}$. -/
theorem norm_multiJacobiSum_le_sqrt {m : ℕ} (hm : 1 ≤ m) {χ : Fin m → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ ≤ Real.sqrt (Fintype.card F) ^ (m - 1) := by
  by_cases hprod : ∏ i, χ i = 1
  · rcases m with _ | _ | n
    · omega
    · exfalso; rw [Fin.prod_univ_one] at hprod; exact hnt 0 hprod
    · rw [norm_multiJacobiSum_of_prod_eq_one_sqrt hnt hprod]
      have h1le : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
        exact_mod_cast Nat.one_le_of_lt Fintype.one_lt_card
      simpa only [Nat.add_sub_cancel] using pow_le_pow_right₀ h1le (Nat.le_succ n)
  · exact (norm_multiJacobiSum_of_prod_ne_one_sqrt hnt hprod).le

/-- **Uniform Weil archimedean upper bound (`rpow` form)**: for any $m \ge 1$ and nontrivial
complex characters $\chi_1, \dots, \chi_m \neq 1$ on $F$,
$\|J(\chi_1, \dots, \chi_m)\| \le |F|^{(m - 1) / 2}$. -/
theorem norm_multiJacobiSum_le {m : ℕ} (hm : 1 ≤ m) {χ : Fin m → MulChar F ℂ}
    (hnt : ∀ i, χ i ≠ 1) :
    ‖multiJacobiSum χ‖ ≤ (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
    rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) (m - 1)]
  exact norm_multiJacobiSum_le_sqrt hm hnt

end WeilNorms

/-! ### 4. Weil point-count formula and Hasse–Weil bounds for diagonal hypersurfaces -/

section DiagonalHypersurface

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field $F$ of cardinality $q = |F|$, the finset
`MulChar.nontrivialTorsionFinset F ℂ d` ($\mathcal{X}(F, \mathbb{C})[d] \setminus \{1\}$) has
cardinality $\gcd(d, q - 1) - 1$. -/
theorem card_nontrivialTorsionFinset_complex (d : ℕ) :
    (nontrivialTorsionFinset F ℂ d).card = Nat.gcd d (Fintype.card F - 1) - 1 := by
  classical
  have h1 : (1 : MulChar F ℂ) ∈ torsionFinset F ℂ d := by rw [mem_torsionFinset, one_pow]
  rw [nontrivialTorsionFinset_eq_erase, Finset.card_erase_of_mem h1, card_torsionFinset_complex]

/-- Affine diagonal hypersurface solution count
$N_F(\mathbf{a}, \mathbf{d}; b) = |\{x \in F^m \mid \sum_{i=1}^m a_i x_i^{d_i} = b\}|$. -/
noncomputable def diagonalPointCount {m : ℕ}
    (a : Fin m → F) (d : Fin m → ℕ) (b : F) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin m → F ↦ ∑ i, a i * x i ^ d i = b).card

/-- Defining `Finset.filter` cardinality presentation of `MulChar.diagonalPointCount`. -/
theorem diagonalPointCount_def [DecidableEq F] {m : ℕ}
    (a : Fin m → F) (d : Fin m → ℕ) (b : F) :
    diagonalPointCount a d b =
      (Finset.univ.filter fun x : Fin m → F ↦ ∑ i, a i * x i ^ d i = b).card := by
  dsimp only [diagonalPointCount]; congr 1; ext x; simp

variable (F) in
/-- Finset of resonant nontrivial torsion character tuples
$\{(\chi_1, \dots, \chi_m) \in \prod_{i=1}^m (\mathcal{X}(F, \mathbb{C})[d_i] \setminus \{1\}) \mid
\chi_1 \cdots \chi_m = 1\}$. -/
noncomputable def diagonalResonantFinset {m : ℕ}
    (d : Fin m → ℕ) : Finset (Fin m → MulChar F ℂ) := by
  classical
  exact (Fintype.piFinset fun i ↦ nontrivialTorsionFinset F ℂ (d i)).filter
    fun χ ↦ ∏ i, χ i = 1

/-- Defining `Finset.filter` presentation of `MulChar.diagonalResonantFinset`. -/
theorem diagonalResonantFinset_def [DecidableEq (MulChar F ℂ)] {m : ℕ} (d : Fin m → ℕ) :
    diagonalResonantFinset F d =
      (Fintype.piFinset fun i ↦ nontrivialTorsionFinset F ℂ (d i)).filter
        fun χ ↦ ∏ i, χ i = 1 := by
  dsimp only [diagonalResonantFinset]; ext χ; simp

/-- Membership characterization for `MulChar.diagonalResonantFinset`: each coordinate lies in
`nontrivialTorsionFinset F ℂ (d i)` and the product `∏ i, χ i` equals `1`. -/
@[simp, grind =]
theorem mem_diagonalResonantFinset {m : ℕ} {d : Fin m → ℕ} {χ : Fin m → MulChar F ℂ} :
    χ ∈ diagonalResonantFinset F d ↔
      (∀ i, χ i ∈ nontrivialTorsionFinset F ℂ (d i)) ∧ ∏ i, χ i = 1 := by
  classical rw [diagonalResonantFinset_def]; simp

variable (F) in
/-- Number $M(\mathbf{d}, q)$ of resonant nontrivial torsion character tuples in
$\prod_{i=1}^m (\mathcal{X}(F, \mathbb{C})[d_i] \setminus \{1\})$ satisfying
$\chi_1 \cdots \chi_m = 1$. -/
noncomputable def diagonalResonantCount {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  (diagonalResonantFinset F d).card

/-- Defining equality `diagonalResonantCount F d = (diagonalResonantFinset F d).card`. -/
theorem diagonalResonantCount_def {m : ℕ} (d : Fin m → ℕ) :
    diagonalResonantCount F d = (diagonalResonantFinset F d).card := by rfl

private lemma card_hyperplane {m : ℕ} (hm : 1 ≤ m) (b : F) [DecidableEq F] :
    (Finset.univ.filter fun y : Fin m → F ↦ ∑ i, y i = b).card =
      Fintype.card F ^ (m - 1) := by
  let j₀ : Fin m := ⟨0, hm⟩
  let S : Finset (Fin m) := Finset.univ.erase j₀
  have hS : S.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  rw [← show Fintype.card (S → F) = Fintype.card F ^ (m - 1) by
    rw [Fintype.card_fun, Fintype.card_coe, hS], ← Finset.card_univ]
  refine Finset.card_bij (fun y _ (i : S) ↦ y i.val) (fun _ _ ↦ Finset.mem_univ _)
    (fun y₁ hy₁ y₂ hy₂ h ↦ funext fun i ↦ ?_)
    (fun z _ ↦ ⟨fun i ↦ if h : i = j₀ then b - ∑ k : S, z k
      else z ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩, ?_,
      funext fun k ↦ by simp [(Finset.mem_erase.mp k.property).1]⟩)
  · by_cases hi : i = j₀
    · subst hi
      have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1 h2
      rw [Finset.sum_congr rfl fun k hk ↦ congrFun h ⟨k, hk⟩] at h1
      linear_combination h1 - h2
    · exact congrFun h ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), dite_eq_left rfl,
      show (∑ x ∈ S, if h : x = j₀ then b - ∑ k : S, z k
        else z ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩) = ∑ k : S, z k by
        rw [← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [(Finset.mem_erase.mp k.property).1],
      sub_add_cancel]

private lemma sum_hyperplane_prod_proper_eq_zero {m : ℕ} [DecidableEq F]
    {I : Finset (Fin m)} (hI_ne : I.Nonempty) (hI_lt : I ≠ Finset.univ)
    (b : F) {η : ∀ i ∈ I, MulChar F ℂ} (hη : ∀ i hi, η i hi ≠ 1) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ ∑ i, y i = b),
      ∏ i ∈ I.attach, η i.val i.property (y i.val) = 0 := by
  have hcompl : (Finset.univ \ I).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
    hI_lt (Finset.eq_univ_of_forall fun x ↦ hsub (Finset.mem_univ x))
  obtain ⟨j₀, hj₀_mem⟩ := hcompl
  have hj₀ : j₀ ∉ I := (Finset.mem_sdiff.mp hj₀_mem).2
  obtain ⟨i₀, hi₀⟩ := hI_ne
  have hij : i₀ ≠ j₀ := fun h ↦ hj₀ (h ▸ hi₀)
  let Rset : Finset (Fin m) := (Finset.univ.erase j₀).erase i₀
  let mkY (t : F) (z : Rset → F) (i : Fin m) : F :=
    if hi : i = j₀ then b - t - ∑ k : Rset, z k
    else if hi2 : i = i₀ then t
    else z ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩⟩
  have hmkY_mem (t : F) (z : Rset → F) :
      mkY t z ∈ Finset.univ.filter (fun y : Fin m → F ↦ ∑ i, y i = b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩),
      show mkY t z j₀ = b - t - ∑ k : Rset, z k by simp [mkY],
      show mkY t z i₀ = t by simp [mkY, hij],
      show ∑ x ∈ Rset, mkY t z x = ∑ k : Rset, z k by
        rw [← Finset.sum_attach Rset]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [mkY, (Finset.mem_erase.mp k.property).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp k.property).2).1]]
    ring
  have hbij : ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ ∑ i, y i = b),
      ∏ i ∈ I.attach, η i.val i.property (y i.val) =
      ∑ p : F × (Rset → F), ∏ i ∈ I.attach, η i.val i.property (mkY p.1 p.2 i.val) := by
    refine (Finset.sum_bij (fun (p : F × (Rset → F)) _ ↦ mkY p.1 p.2)
      (fun p _ ↦ hmkY_mem p.1 p.2) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun y hy ↦ ⟨(y i₀, fun k ↦ y k.val), Finset.mem_univ _, ?_⟩) (fun _ _ ↦ rfl)).symm
    · refine Prod.ext (by simpa [mkY, hij] using congrFun h i₀) (funext fun k ↦ ?_)
      simpa [mkY, (Finset.mem_erase.mp k.property).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp k.property).2).1] using congrFun h k.val
    · funext i
      by_cases hi1 : i = j₀
      · rw [hi1, show mkY (y i₀) (fun k : Rset ↦ y k.val) j₀ =
            b - y i₀ - ∑ k : Rset, y k.val by simp [mkY],
          show ∑ k : Rset, y k.val = ∑ x ∈ Rset, y x from Finset.sum_attach Rset y]
        have hsum := (Finset.mem_filter.mp hy).2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)] at hsum
        change b - y i₀ - ∑ x ∈ Rset, y x = y j₀
        have hsum' : y j₀ + (y i₀ + ∑ x ∈ Rset, y x) = b := hsum
        linear_combination -hsum'
      · by_cases hi2 : i = i₀
        · rw [hi2]; simp [mkY, hij]
        · simp [mkY, hi1, hi2]
  rw [hbij, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have hsplit : ∀ t : F, ∏ i ∈ I.attach, η i.val i.property (mkY t z i.val) =
      η i₀ hi₀ t *
        ∏ i ∈ I.attach.erase ⟨i₀, hi₀⟩, η i.val i.property (mkY 0 z i.val) := fun t ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach I ⟨i₀, hi₀⟩)]
    refine congrArg₂ _ (by simp [mkY, hij]) (Finset.prod_congr rfl fun k hk ↦ ?_)
    have hk_i0 : k.val ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)
    have hk_j0 : k.val ≠ j₀ := fun h ↦ hj₀ (h ▸ k.property)
    congr 1; simp [mkY, hk_i0, hk_j0]
  simp_rw [hsplit, ← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one (hη i₀ hi₀), zero_mul]

/-- **Universal Jacobi-sum point-count expansion for affine diagonal hypersurfaces**: over a finite
field $F$ of cardinality $q = |F|$, for $m \ge 1$, nonzero coefficients $a_1, \dots, a_m \neq 0$,
positive exponents $d_1, \dots, d_m \ge 1$, and any $b \in F$,
$N_F(\mathbf{a}, \mathbf{d}; b) = q^{m - 1} + \sum_{\chi \in \prod_i (\mathcal{X}(F,
\mathbb{C})[d_i] \setminus \{1\})} \bigl(\prod_i \chi_i^{-1}(a_i)\bigr)\,J_b(\chi_1, \dots,
\chi_m)$. -/
theorem diagonalPointCount_eq {m : ℕ} (hm : 1 ≤ m) {a : Fin m → F} (ha : ∀ i, a i ≠ 0)
    {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) (b : F) :
    (diagonalPointCount a d b : ℂ) =
      (Fintype.card F : ℂ) ^ (m - 1) +
        ∑ χ ∈ Fintype.piFinset (fun i ↦ nontrivialTorsionFinset F ℂ (d i)),
          (∏ i, (χ i)⁻¹ (a i)) * multiJacobiFiber b χ := by
  classical
  let H : Finset (Fin m → F) := Finset.univ.filter fun y : Fin m → F ↦ ∑ i, y i = b
  have hpart : (diagonalPointCount a d b : ℂ) =
      ∑ y ∈ H, ∏ i : Fin m,
        ((Finset.univ.filter fun x : F ↦ x ^ d i = (a i)⁻¹ * y i).card : ℂ) := by
    rw [diagonalPointCount_def, show
      (Finset.univ.filter fun x : Fin m → F ↦ ∑ i, a i * x i ^ d i = b).card =
        ∑ y ∈ H,
          (Finset.univ.filter fun x : Fin m → F ↦ ∀ i, a i * x i ^ d i = y i).card by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, H]
        exact ⟨fun hx ↦ ⟨fun i ↦ a i * x i ^ d i, hx, fun _ ↦ rfl⟩,
          fun ⟨y, hy, hxy⟩ ↦ by simpa only [hxy] using hy⟩
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          hne (funext fun i ↦ ((Finset.mem_filter.mp hx₁).2 i).symm.trans
            ((Finset.mem_filter.mp hx₂).2 i)), Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show (Finset.univ.filter fun x : Fin m → F ↦ ∀ i, a i * x i ^ d i = y i) =
        Fintype.piFinset fun i ↦ Finset.univ.filter fun x : F ↦ x ^ d i = (a i)⁻¹ * y i by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ (ha i)],
        fun h ↦ by rw [h, mul_inv_cancel_left₀ (ha i)]⟩,
      Fintype.card_piFinset, Nat.cast_prod]
  rw [hpart]
  have hterm : ∀ y : Fin m → F, ∀ i : Fin m,
      ((Finset.univ.filter fun x : F ↦ x ^ d i = (a i)⁻¹ * y i).card : ℂ) =
        1 + ∑ χ ∈ nontrivialTorsionFinset F ℂ (d i), (χ⁻¹ (a i) * χ (y i)) :=
      fun y i ↦ by
    rw [card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset (hd i) ((a i)⁻¹ * y i)]
    congr 1; refine Finset.sum_congr rfl fun χ _ ↦ ?_
    let ua : Fˣ := Units.mk0 (a i) (ha i)
    rw [map_mul, show (a i)⁻¹ = ((ua⁻¹ : Fˣ) : F) by simp [ua],
      ← inv_apply_unit χ ua]; rfl
  simp_rw [hterm, Finset.prod_one_add]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _
    (Finset.mem_powerset.mpr (Finset.empty_subset _) :
      (∅ : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powerset),
    show (∑ y ∈ H, ∏ i ∈ (∅ : Finset (Fin m)),
      ∑ χ ∈ nontrivialTorsionFinset F ℂ (d i), χ⁻¹ (a i) * χ (y i)) =
      (Fintype.card F : ℂ) ^ (m - 1) by
      simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [card_hyperplane hm b, Nat.cast_pow]]
  congr 1
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
    ⟨Finset.univ_nonempty.ne_empty, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩)]
  have hproper_zero :
      ∑ I ∈ ((Finset.univ : Finset (Fin m)).powerset.erase ∅).erase Finset.univ,
        ∑ y ∈ H, ∏ i ∈ I,
          ∑ χ ∈ nontrivialTorsionFinset F ℂ (d i), χ⁻¹ (a i) * χ (y i) = 0 := by
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hI_lt : I ≠ Finset.univ := (Finset.mem_erase.mp hI).1
    have hI_ne : I.Nonempty := Finset.ne_empty_iff_nonempty.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hI).2).1
    simp_rw [Finset.prod_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    rw [sum_hyperplane_prod_proper_eq_zero hI_ne hI_lt b fun i hi ↦
      (mem_nontrivialTorsionFinset.mp (Finset.mem_pi.mp hp i hi)).2, mul_zero]
  rw [hproper_zero, add_zero]
  simp_rw [Finset.prod_sum]; rw [Finset.sum_comm]
  refine Finset.sum_bij
    (fun (p : ∀ i ∈ (Finset.univ : Finset (Fin m)), MulChar F ℂ) _ i ↦
      p i (Finset.mem_univ i))
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_pi.mp hp i (Finset.mem_univ i))
    (fun _ _ _ _ h ↦ funext fun i ↦ funext fun _ ↦ congrFun h i)
    (fun χ hχ ↦ ⟨fun i _ ↦ χ i,
      Finset.mem_pi.mpr fun i _ ↦ Fintype.mem_piFinset.mp hχ i, rfl⟩)
    (fun p _ ↦ ?_)
  simp_rw [multiJacobiFiber_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (Finset.prod_attach (Finset.univ : Finset (Fin m))
    (fun i ↦ (p i (Finset.mem_univ i))⁻¹ (a i) * p i (Finset.mem_univ i) (y i))).trans
    Finset.prod_mul_distrib

/-- **Inhomogeneous Hasse–Weil bound for affine diagonal hypersurfaces**: over a finite field $F$
of cardinality $q = |F|$, for $m \ge 1$, nonzero coefficients $a_i \neq 0$, positive exponents
$d_i \ge 1$, and $b \neq 0$,
$|N_F(\mathbf{a}, \mathbf{d}; b) - q^{m - 1}| \le \bigl(\prod_{i=1}^m (\gcd(d_i, q - 1) - 1)\bigr)\,
q^{(m - 1) / 2}$. -/
theorem abs_diagonalPointCount_sub_le_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {a : Fin m → F} (ha : ∀ i, a i ≠ 0) {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    {b : F} (hb : b ≠ 0) :
    |(diagonalPointCount a d b : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (∏ i : Fin m, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  classical
  let D := Fintype.piFinset fun i ↦ nontrivialTorsionFinset F ℂ (d i)
  let δ : ℝ := (diagonalPointCount a d b : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)
  have hexp := diagonalPointCount_eq hm ha hd b
  have hcast : ((δ : ℝ) : ℂ) =
      (diagonalPointCount a d b : ℂ) - (Fintype.card F : ℂ) ^ (m - 1) := by
    dsimp only [δ]
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hdiff : (δ : ℂ) = ∑ χ ∈ D, (∏ i, (χ i)⁻¹ (a i)) * multiJacobiFiber b χ := by
    rw [hcast]; linear_combination hexp
  have hnorm_lhs : ‖(δ : ℂ)‖ = |δ| := (Complex.norm_real δ).trans (Real.norm_eq_abs δ)
  change |δ| ≤ _
  rw [← hnorm_lhs, hdiff]
  refine (norm_sum_le D _).trans ?_
  let ub : Fˣ := Units.mk0 b hb
  have hb_eq : b = (ub : F) := rfl
  have hterm_le : ∀ χ ∈ D,
      ‖(∏ i, (χ i)⁻¹ (a i)) * multiJacobiFiber b χ‖ ≤
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := fun χ hχ ↦ by
    have hnorm_a : ‖∏ i : Fin m, (χ i)⁻¹ (a i)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ norm_apply_unit (χ i)⁻¹ (Units.mk0 (a i) (ha i))
    have hnorm_b : ‖∏ i : Fin m, χ i (ub : F)‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ norm_apply_unit (χ i) ub
    rw [hb_eq, multiJacobiFiber_unit_eq ub χ, norm_mul, norm_mul, hnorm_a, hnorm_b,
      one_mul, one_mul]
    exact norm_multiJacobiSum_le hm fun i ↦
      (mem_nontrivialTorsionFinset.mp (Fintype.mem_piFinset.mp hχ i)).2
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod]
  have hcard_eq : (∏ i : Fin m, ((nontrivialTorsionFinset F ℂ (d i)).card : ℝ)) =
      ∏ i : Fin m, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [card_nontrivialTorsionFinset_complex]
  rw [hcard_eq]

/-- **Homogeneous Hasse–Weil bound for diagonal hypersurfaces**: over a finite field $F$ of
cardinality $q = |F|$, for $m \ge 2$, nonzero coefficients $a_i \neq 0$, and positive exponents
$d_i \ge 1$,
$|N_F(\mathbf{a}, \mathbf{d}; 0) - q^{m - 1}| \le M(\mathbf{d}, q)\,(q - 1)\,q^{(m - 2) / 2}$. -/
theorem abs_diagonalPointCount_zero_sub_le {m : ℕ} (hm : 2 ≤ m)
    {a : Fin m → F} (ha : ∀ i, a i ≠ 0) {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) :
    |(diagonalPointCount a d 0 : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (diagonalResonantCount F d : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) := by
  rcases m with _ | _ | n
  · omega
  · omega
  · classical
    let D := Fintype.piFinset fun i : Fin (n + 2) ↦ nontrivialTorsionFinset F ℂ (d i)
    let δ : ℝ := (diagonalPointCount a d 0 : ℝ) - (Fintype.card F : ℝ) ^ (n + 1)
    have hexp := diagonalPointCount_eq (by omega : 1 ≤ n + 2) ha hd 0
    have hres_sum : ∑ χ ∈ D, (∏ i, (χ i)⁻¹ (a i)) * multiJacobiFiber 0 χ =
        ∑ χ ∈ diagonalResonantFinset F d, (∏ i, (χ i)⁻¹ (a i)) * homogJacobiSum χ := by
      rw [diagonalResonantFinset_def]; simp_rw [← homogJacobiSum_def]
      refine (Finset.sum_filter_of_ne fun χ _ hne ↦ ?_).symm
      by_contra hprod
      exact hne (by rw [homogJacobiSum_eq_zero_of_prod_ne_one hprod, mul_zero])
    have hcast : ((δ : ℝ) : ℂ) =
        (diagonalPointCount a d 0 : ℂ) - (Fintype.card F : ℂ) ^ (n + 1) := by
      dsimp only [δ]
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hdiff : (δ : ℂ) =
        ∑ χ ∈ diagonalResonantFinset F d, (∏ i, (χ i)⁻¹ (a i)) * homogJacobiSum χ := by
      rw [← hres_sum, hcast]
      have hpow_idx : n + 2 - 1 = n + 1 := rfl
      rw [hpow_idx] at hexp; linear_combination hexp
    have hnorm_lhs : ‖(δ : ℂ)‖ = |δ| := (Complex.norm_real δ).trans (Real.norm_eq_abs δ)
    change |δ| ≤ _
    rw [← hnorm_lhs, hdiff, show ((n + 2 : ℕ) : ℝ) - 2 = (n : ℝ) by push_cast; ring]
    refine (norm_sum_le (diagonalResonantFinset F d) _).trans ?_
    have hterm_eq : ∀ χ ∈ diagonalResonantFinset F d,
        ‖(∏ i, (χ i)⁻¹ (a i)) * homogJacobiSum χ‖ ≤
          ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) :=
        fun χ hχ ↦ by
      obtain ⟨hχ_mem, hχ_prod⟩ := mem_diagonalResonantFinset.mp hχ
      have hnorm_a : ‖∏ i : Fin (n + 2), (χ i)⁻¹ (a i)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun i _ ↦ norm_apply_unit (χ i)⁻¹ (Units.mk0 (a i) (ha i))
      rw [norm_mul, hnorm_a, one_mul,
        norm_homogJacobiSum_of_prod_eq_one
          (fun i ↦ (mem_nontrivialTorsionFinset.mp (hχ_mem i)).2) hχ_prod]
    refine (Finset.sum_le_sum hterm_eq).trans ?_
    rw [Finset.sum_const, ← diagonalResonantCount_def, nsmul_eq_mul, mul_assoc]

end DiagonalHypersurface

/-! ### 5. Concrete `[Nontrivial]` witnesses on `ZMod 5` -/

section Witnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `[Nontrivial]` affine conic witness on `ZMod 5`: the circle $x_0^2 + x_1^2 = 1$ over
$\mathbb{F}_5$ has exactly $4 = 5 - 1$ rational points (`(±1, 0)` and `(0, ±1)`), matching
$5^1 + J(\chi_2, \chi_2) = 5 + (-1) = 4$. -/
theorem diagonalPointCount_conic_zmod_five :
    diagonalPointCount (![(1 : ZMod 5), 1]) (![2, 2]) (1 : ZMod 5) = 4 := by
  rw [diagonalPointCount_def]; decide

/-- `[Nontrivial]` inhomogeneous Weil bound witness on `ZMod 5` for $x_0^2 + x_1^2 = 1$:
$|4 - 5| = 1 \le (\gcd(2, 4) - 1)^2 \cdot 5^{1/2} = \sqrt{5}$. -/
theorem abs_diagonalPointCount_conic_zmod_five_le :
    |(diagonalPointCount (![(1 : ZMod 5), 1]) (![2, 2]) (1 : ZMod 5) : ℝ) - 5| ≤
      (5 : ℝ) ^ ((1 : ℝ) / 2) := by
  have ha : ∀ i : Fin 2, (![(1 : ZMod 5), 1] i) ≠ 0 := by decide
  have hd : ∀ i : Fin 2, 0 < (![2, 2] i) := by decide
  have hb : (1 : ZMod 5) ≠ 0 := by decide
  have hbound := abs_diagonalPointCount_sub_le_of_ne_zero (by decide : 1 ≤ 2) ha hd hb
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hgcd : Nat.gcd 2 (5 - 1) - 1 = 1 := by decide
  have hprod : (∏ i : Fin 2, ((Nat.gcd (![2, 2] i) (5 - 1) - 1 : ℕ) : ℝ)) = 1 := by
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hgcd, Nat.cast_one, mul_one]
  rw [hcard, hprod, one_mul] at hbound
  norm_num at hbound
  exact hbound

/-- `[Nontrivial]` resonant count witness on `ZMod 5` for exponents $\mathbf{d} = (2, 2)$: the
unique nontrivial quadratic character $\chi_2$ satisfies $\chi_2^2 = 1$, so
$M((2, 2), 5) = 1$. -/
theorem diagonalResonantCount_conic_zmod_five :
    diagonalResonantCount (ZMod 5) (![2, 2]) = 1 := by
  have hcard_nt : (nontrivialTorsionFinset (ZMod 5) ℂ 2).card = 1 := by
    rw [card_nontrivialTorsionFinset_complex, ZMod.card 5]; decide
  obtain ⟨χ₂, hχ₂⟩ := Finset.card_eq_one.mp hcard_nt
  have hmem : χ₂ ∈ nontrivialTorsionFinset (ZMod 5) ℂ 2 :=
    hχ₂ ▸ Finset.mem_singleton_self χ₂
  have hsq : χ₂ * χ₂ = 1 := by rw [← sq]; exact (mem_nontrivialTorsionFinset.mp hmem).1
  have hres : diagonalResonantFinset (ZMod 5) (![2, 2]) = {fun _ ↦ χ₂} := by
    ext χ
    rw [mem_diagonalResonantFinset, Finset.mem_singleton]
    refine ⟨fun ⟨h1, _⟩ ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> exact Finset.mem_singleton.mp (hχ₂ ▸ h1 _)
    · subst h
      refine ⟨fun i ↦ by fin_cases i <;> exact hmem, ?_⟩
      rw [Fin.prod_univ_two]; exact hsq
  rw [diagonalResonantCount_def, hres, Finset.card_singleton]

/-- `[Nontrivial]` homogeneous conic witness on `ZMod 5`: since $-1 \equiv 4 = 2^2 \pmod{5}$ is a
square in $\mathbb{F}_5$, the homogeneous conic $x_0^2 + x_1^2 = 0$ over $\mathbb{F}_5$ has
$9 = 5 + 1 \cdot (5 - 1) \cdot 5^0$ solutions, saturating the homogeneous Hasse–Weil bound
$|9 - 5| = 4 \le M((2, 2), 5)\,(5 - 1)\,5^0 = 4$. -/
theorem diagonalPointCount_homog_conic_zmod_five :
    diagonalPointCount (![(1 : ZMod 5), 1]) (![2, 2]) (0 : ZMod 5) = 9 := by
  rw [diagonalPointCount_def]; decide

end Witnesses

end MulChar
