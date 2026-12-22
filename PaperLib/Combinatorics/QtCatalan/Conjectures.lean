module

public import PaperLib.Combinatorics.QtCatalan.KDyckPath

/-!
# Open Symmetry Conjectures for Refined and Partition $q,t$-Catalan Polynomials

This module defines canonical `Prop` predicates for the two central open $q,t$-symmetry conjectures
on Xin and Zhang's refined and partition-indexed $q,t$-Catalan polynomials, following the standard
open-conjecture pattern (strictly `Prop` definitions under standard Lean axioms, equipped with
`_def` and `@[simp, grind =] _iff` characterizations and conditional evaluation-symmetry
eliminators):

* **Hook-step refined symmetry (`Combinatorics.BeckHookStepSymmetryConjecture`)**: conjectured by
  Beck, Hanada, Hlavacek, Lentfer, Vindas-Meléndez, and Waddle (*J. Comb.* 17 (2026), no. 2,
  179–221), asserting that $C_{(k, a, \dots, a)}(q, t)$ is symmetric in $q$ and $t$ for all
  $d \ge 0$ and positive integers $k, a$.
* **Near-rectangular partition symmetry (`Combinatorics.XinZhangNearRectangularConjecture`)**:
  conjectured by Xin and Zhang (*Adv. in Appl. Math.* 143 (2023), Paper No. 102455), asserting
  that $C_\lambda(q, t)$ is symmetric in $q$ and $t$ for every near-rectangular partition
  $\lambda = ((a + 1)^s, a^{n - s})$ with $a > 0$ and $0 \le s \le n$.

## Main declarations

* `Combinatorics.BeckHookStepSymmetryConjecture`,
  `Combinatorics.beckHookStepSymmetryConjecture_def`,
  `Combinatorics.beckHookStepSymmetryConjecture_iff`,
  `Combinatorics.BeckHookStepSymmetryConjecture.refinedQtCatalan_symm`: open conjecture on
  $q,t$-symmetry of $C_{(k, a, \dots, a)}(q, t)$ and its commutative-semiring specialization.
* `Combinatorics.XinZhangNearRectangularConjecture`,
  `Combinatorics.xinZhangNearRectangularConjecture_def`,
  `Combinatorics.xinZhangNearRectangularConjecture_iff`,
  `Combinatorics.XinZhangNearRectangularConjecture.partitionQtCatalan_symm`: open conjecture on
  $q,t$-symmetry of $C_{((a + 1)^s, a^{n - s})}(q, t)$ and its commutative-semiring specialization.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-- **Beck–Hanada–Hlavacek–Lentfer–Vindas-Meléndez–Waddle Conjecture** (*J. Comb.* 17 (2026),
no. 2, 179–221): for every trailing multiplicity $d \ge 0$ and all positive integers $k, a$, the
refined $q,t$-Catalan polynomial $C_{(k, a, \dots, a)}(X_0, X_1)$ with north-step vector
`Fin.cons k (fun _ : Fin d ↦ a)` is invariant under swapping $X_0$ and $X_1$. -/
def BeckHookStepSymmetryConjecture : Prop :=
  ∀ (d k a : ℕ), 0 < k → 0 < a →
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a)) =
    refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a)

/-- Definitional unfolding of `Combinatorics.BeckHookStepSymmetryConjecture`. -/
theorem beckHookStepSymmetryConjecture_def :
    BeckHookStepSymmetryConjecture =
      ∀ (d k a : ℕ), 0 < k → 0 < a →
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a)) =
        refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a) := rfl

@[simp, grind =]
theorem beckHookStepSymmetryConjecture_iff :
    BeckHookStepSymmetryConjecture ↔
      ∀ (d k a : ℕ), 0 < k → 0 < a →
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a)) =
        refinedQtCatalanPoly (Fin.cons k fun _ : Fin d ↦ a) := Iff.rfl

/-- Conditional elimination of `BeckHookStepSymmetryConjecture`: in any commutative semiring `R`,
$C_{(k, a, \dots, a)}(q, t) = C_{(k, a, \dots, a)}(t, q)$ for all $d \ge 0$ and $k, a > 0$. -/
theorem BeckHookStepSymmetryConjecture.refinedQtCatalan_symm
    (h : BeckHookStepSymmetryConjecture) {d k a : ℕ} (hk : 0 < k) (ha : 0 < a)
    {R : Type*} [CommSemiring R] (q t : R) :
    refinedQtCatalan (Fin.cons k fun _ : Fin d ↦ a) q t =
      refinedQtCatalan (Fin.cons k fun _ : Fin d ↦ a) t q :=
  refinedQtCatalan_symm_of_poly_symm (h d k a hk ha) q t

/-- **Xin–Zhang Near-Rectangular Symmetry Conjecture** (*Adv. in Appl. Math.* 143 (2023), Paper
No. 102455): for all $n \ge 0$, $a > 0$, and $0 \le s \le n$, the partition-indexed $q,t$-Catalan
polynomial $C_\lambda(X_0, X_1)$ associated with $\lambda = ((a + 1)^s, a^{n - s})$ is invariant
under swapping $X_0$ and $X_1$. -/
def XinZhangNearRectangularConjecture : Prop :=
  ∀ (n a s : ℕ), 0 < a → s ≤ n →
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a)) =
    partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a)

/-- Definitional unfolding of `Combinatorics.XinZhangNearRectangularConjecture`. -/
theorem xinZhangNearRectangularConjecture_def :
    XinZhangNearRectangularConjecture =
      ∀ (n a s : ℕ), 0 < a → s ≤ n →
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a)) =
        partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a) := rfl

@[simp, grind =]
theorem xinZhangNearRectangularConjecture_iff :
    XinZhangNearRectangularConjecture ↔
      ∀ (n a s : ℕ), 0 < a → s ≤ n →
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a)) =
        partitionQtCatalanPoly (List.replicate s (a + 1) ++ List.replicate (n - s) a) := Iff.rfl

/-- Conditional elimination of `XinZhangNearRectangularConjecture`: in any commutative semiring `R`,
$C_{((a + 1)^s, a^{n - s})}(q, t) = C_{((a + 1)^s, a^{n - s})}(t, q)$ for all $a > 0$ and
$s \le n$. -/
theorem XinZhangNearRectangularConjecture.partitionQtCatalan_symm
    (h : XinZhangNearRectangularConjecture) {n a s : ℕ} (ha : 0 < a) (hs : s ≤ n)
    {R : Type*} [CommSemiring R] (q t : R) :
    partitionQtCatalan (List.replicate s (a + 1) ++ List.replicate (n - s) a) q t =
      partitionQtCatalan (List.replicate s (a + 1) ++ List.replicate (n - s) a) t q :=
  partitionQtCatalan_symm_of_poly_symm (h n a s ha hs) q t

end Combinatorics
