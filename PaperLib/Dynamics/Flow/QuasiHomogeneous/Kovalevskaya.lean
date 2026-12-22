module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Quasi-Homogeneous Vector Fields, Newton Hyperplanes, and Kovalevskaya Matrices

Algebraic and complex-analytic foundations of quasi-homogeneous differential systems, non-autonomous
single-face Newton hyperplane scalings, indicial loci, Kovalevskaya matrices, and the universal
$-1$ Kovalevskaya exponent. All results are proved using standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.weightedScale`: coordinatewise $p$-weighted torus scaling
  $\tau_p(t, x)_i = t^{p_i} x_i$ on $K^m$.
- `PaperLib.Dynamics.IsQuasiHomogeneousDegOne`: degree-one autonomous quasi-homogeneity of a
  vector field with respect to weights $p$.
- `PaperLib.Dynamics.IsNonAutQuasiHomogeneous`: non-autonomous $(p, r, s)$-quasi-homogeneity over
  a field $K$.
- `PaperLib.Dynamics.IsIndicialLocus`: the $p$-indicial balance locus $-p_i \xi_i = f_i(\xi)$ with
  $\xi \neq 0$.
- `PaperLib.Dynamics.kovalevskayaMatrix`: the Kovalevskaya matrix $K(p, F, \xi)$ of a polynomial
  tuple at $\xi$.
- `PaperLib.Dynamics.painleveOneWeights`, `PaperLib.Dynamics.painleveOneAut`,
  `PaperLib.Dynamics.painleveOneIndicial`, `PaperLib.Dynamics.painleveOneNonAutPoly`: explicit
  anisotropic $(2, 3)$-weighted Painlevé I benchmark objects.

## Main results

- `PaperLib.Dynamics.eval_weightedScale_of_isWeightedHomogeneous` and
  `PaperLib.Dynamics.isQuasiHomogeneousDegOne_eval_of_isWeightedHomogeneous`: weighted scaling of
  weighted homogeneous polynomials and the induced degree-one quasi-homogeneous vector field.
- `PaperLib.Dynamics.isNonAutQuasiHomogeneous_succ_iff`,
  `PaperLib.Dynamics.IsQuasiHomogeneousDegOne.isNonAutQuasiHomogeneous_const`, and
  `PaperLib.Dynamics.isNonAutQuasiHomogeneous_of_newtonHyperplane`: specialization to $s = r + 1$
  and the single-face Newton hyperplane criterion.
- `PaperLib.Dynamics.fderiv_eval_mvPolynomial_single` and
  `PaperLib.Dynamics.kovalevskayaMatrix_eq_fderiv`: complex Fréchet derivative representation of
  the Kovalevskaya matrix.
- `PaperLib.Dynamics.weightedEuler_mvPolynomial`,
  `PaperLib.Dynamics.kovalevskayaMatrix_mulVec_weightedEuler`,
  `PaperLib.Dynamics.kovalevskayaMatrix_mulVec_of_isIndicialLocus`,
  `PaperLib.Dynamics.eval_neg_one_charpoly_kovalevskayaMatrix`, and
  `PaperLib.Dynamics.X_add_one_dvd_charpoly_kovalevskayaMatrix`: weighted Euler identity and the
  universal $-1$ Kovalevskaya eigenvalue along $(p_0 \xi_0, \dots, p_{m-1} \xi_{m-1})$.
- `PaperLib.Dynamics.isWeightedHomogeneous_painleveOneAut`,
  `PaperLib.Dynamics.isIndicialLocus_painleveOne`,
  `PaperLib.Dynamics.kovalevskayaMatrix_painleveOne_eq`,
  `PaperLib.Dynamics.charpoly_kovalevskayaMatrix_painleveOne`, and
  `PaperLib.Dynamics.isNonAutQuasiHomogeneous_painleveOne`: anisotropic $(2, 3)$-weighted
  Painlevé I Kovalevskaya spectrum and Newton scaling benchmarks.

## References

- H. Yoshida, *Necessary condition for the existence of algebraic first integrals*,
  Celestial Mech. 31 (1983), no. 4, 363–379, DOI: `10.1007/bf01230292`.
- H. Yoshida, *A criterion for the non-existence of an additional integral in Hamiltonian systems
  with a homogeneous potential*, Phys. D 29 (1987), no. 1–2, 128–142,
  DOI: `10.1016/0167-2789(87)90050-9`.
- J. J. Morales-Ruiz, *Differential Galois Theory and Non-Integrability of Hamiltonian Systems*,
  Progress in Mathematics 179, Birkhäuser Verlag, Basel, 1999,
  ISBN `3-7643-6078-X`, DOI: `10.1007/978-3-0348-0723-4`.
- A. Goriely, *Integrability and Nonintegrability of Dynamical Systems*,
  Advanced Series in Nonlinear Dynamics, World Scientific, 2001,
  ISBN `9789810235338`, DOI: `10.1142/9789812811943`.
- J. J. Morales-Ruiz and J.-P. Ramis, *A note on the non-integrability of some Hamiltonian systems
  with a homogeneous potential*, Methods Appl. Anal. 8 (2001), no. 1, 113–120,
  DOI: `10.4310/maa.2001.v8.n1.a4`.
- H. Chiba, *The first, second and fourth Painlevé equations on weighted projective spaces*,
  J. Differential Equations 260 (2015), no. 2, 1263–1313,
  DOI: `10.1016/j.jde.2015.09.020`.
* Changyu Zhou, *Kovalevskaya exponents of the Riccati hierarchy*, arXiv:2511.16994 (2025)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

section CommSemiring

variable {m : ℕ} {K : Type*} [CommSemiring K]

/-- Coordinatewise $p$-weighted scaling $\tau_p(t, x)_i = t^{p_i} x_i$ on $K^m$. -/
def weightedScale (p : Fin m → ℕ) (t : K) (x : Fin m → K) : Fin m → K :=
  fun i ↦ t ^ p i * x i

/-- Definitional equality for `weightedScale`. -/
lemma weightedScale_def (p : Fin m → ℕ) (t : K) (x : Fin m → K) :
    weightedScale p t x = fun i ↦ t ^ p i * x i :=
  by rfl

@[simp, grind =]
lemma weightedScale_apply (p : Fin m → ℕ) (t : K) (x : Fin m → K) (i : Fin m) :
    weightedScale p t x i = t ^ p i * x i :=
  by rfl

/-- Scaling by $1 \in K$ acts as the identity on $K^m$. -/
@[simp, grind =]
lemma weightedScale_one (p : Fin m → ℕ) (x : Fin m → K) :
    weightedScale p (1 : K) x = x := by
  ext i
  simp

/-- Weighted scaling defines a multiplicative monoid action of $(K, \cdot)$ on $K^m$. -/
lemma weightedScale_mul (p : Fin m → ℕ) (s t : K) (x : Fin m → K) :
    weightedScale p (s * t) x = weightedScale p s (weightedScale p t x) := by
  ext i
  simp [mul_pow, mul_assoc]

/-- Scaling the zero vector yields the zero vector. -/
@[simp, grind =]
lemma weightedScale_zero_right (p : Fin m → ℕ) (t : K) :
    weightedScale p t (0 : Fin m → K) = 0 := by
  ext i
  simp

/-- When all coordinate weights are strictly positive, scaling by $0 \in K$ annihilates every
vector $x \in K^m$. -/
lemma weightedScale_zero_of_pos {p : Fin m → ℕ} (hp : ∀ i : Fin m, 0 < p i) (x : Fin m → K) :
    weightedScale p (0 : K) x = 0 := by
  ext i
  simp [(hp i).ne']

/-- An autonomous vector field $f \colon [m] \to K^m \to K$ is quasi-homogeneous of degree one with
respect to weights $p$ if $f_i(\tau_p(t, x)) = t^{p_i + 1} f_i(x)$ for all $t \in K$, $x \in K^m$,
and $i \in [m]$. -/
def IsQuasiHomogeneousDegOne (p : Fin m → ℕ) (f : Fin m → (Fin m → K) → K) : Prop :=
  ∀ (t : K) (x : Fin m → K) (i : Fin m), f i (weightedScale p t x) = t ^ (p i + 1) * f i x

/-- Definitional equality for `IsQuasiHomogeneousDegOne`. -/
lemma isQuasiHomogeneousDegOne_def (p : Fin m → ℕ) (f : Fin m → (Fin m → K) → K) :
    IsQuasiHomogeneousDegOne p f =
      ∀ (t : K) (x : Fin m → K) (i : Fin m),
        f i (weightedScale p t x) = t ^ (p i + 1) * f i x :=
  by rfl

@[grind =]
lemma isQuasiHomogeneousDegOne_iff {p : Fin m → ℕ} {f : Fin m → (Fin m → K) → K} :
    IsQuasiHomogeneousDegOne p f ↔
      ∀ (t : K) (x : Fin m → K) (i : Fin m),
        f i (weightedScale p t x) = t ^ (p i + 1) * f i x :=
  Iff.rfl

/-- Evaluating a $p$-weighted homogeneous polynomial $P \in K[x_0, \dots, x_{m-1}]$ of weighted
degree $d$ on $\tau_p(t, x)$ factors out $t^d$. -/
theorem eval_weightedScale_of_isWeightedHomogeneous {p : Fin m → ℕ}
    {P : MvPolynomial (Fin m) K} {d : ℕ} (hP : MvPolynomial.IsWeightedHomogeneous p P d)
    (t : K) (x : Fin m → K) :
    MvPolynomial.eval (weightedScale p t x) P = t ^ d * MvPolynomial.eval x P := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add Q R _ _ ihQ ihR =>
    simp [map_add, ihQ, ihR, mul_add]
  | monomial e c he =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, weightedScale_apply]
    have hprod :
        ∏ i ∈ e.support, (t ^ p i * x i) ^ e i =
          (∏ i ∈ e.support, t ^ (e i * p i)) * ∏ i ∈ e.support, x i ^ e i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm (p i)]
    rw [hprod, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ e.support, e i * p i = d := by
      rw [← he, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsum]
    ring

/-- If each polynomial component $F_i \in K[x_0, \dots, x_{m-1}]$ is $p$-weighted homogeneous of
weighted degree $p_i + 1$, then the induced polynomial vector field $x \mapsto F(x)$ satisfies
`IsQuasiHomogeneousDegOne p`. -/
theorem isQuasiHomogeneousDegOne_eval_of_isWeightedHomogeneous {p : Fin m → ℕ}
    {F : Fin m → MvPolynomial (Fin m) K}
    (hF : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F i) (p i + 1)) :
    IsQuasiHomogeneousDegOne p (fun i x ↦ MvPolynomial.eval x (F i)) :=
  fun t x i ↦ eval_weightedScale_of_isWeightedHomogeneous (hF i) t x

/-- Weighted Euler's polynomial identity over any commutative semiring $K$: for a $p$-weighted
homogeneous polynomial $P$ of degree $d$, $\sum_j p_j (X_j \partial_{X_j} P) = d P$ with scalar
multiplication in $K$. -/
theorem weightedEuler_mvPolynomial {p : Fin m → ℕ} {d : ℕ} {P : MvPolynomial (Fin m) K}
    (hP : MvPolynomial.IsWeightedHomogeneous p P d) :
    ∑ j : Fin m, (p j : K) • (MvPolynomial.X j * MvPolynomial.pderiv j P) = (d : K) • P := by
  simpa only [Nat.cast_smul_eq_nsmul] using hP.sum_weight_X_mul_pderiv

end CommSemiring

section NonAutonomousField

variable {m : ℕ} {K : Type*} [Field K]

/-- Non-autonomous $(p, r, s)$-quasi-homogeneity of a vector field $F \colon [m] \to K^m \to K \to
K$ over a field $K$: for every unit $t \in K^\times$, $x \in K^m$, $z \in K$, and $i \in [m]$,
$F_i(\tau_p(t, x), t^r z) = t^{s - r + p_i} F_i(x, z)$. -/
def IsNonAutQuasiHomogeneous (p : Fin m → ℕ) (r s : ℕ)
    (F : Fin m → (Fin m → K) → K → K) : Prop :=
  ∀ (t : Kˣ) (x : Fin m → K) (z : K) (i : Fin m),
    F i (weightedScale p (t : K) x) ((t : K) ^ r * z) =
      (t : K) ^ ((s : ℤ) - (r : ℤ) + (p i : ℤ)) * F i x z

/-- Definitional equality for `IsNonAutQuasiHomogeneous`. -/
lemma isNonAutQuasiHomogeneous_def (p : Fin m → ℕ) (r s : ℕ)
    (F : Fin m → (Fin m → K) → K → K) :
    IsNonAutQuasiHomogeneous p r s F =
      ∀ (t : Kˣ) (x : Fin m → K) (z : K) (i : Fin m),
        F i (weightedScale p (t : K) x) ((t : K) ^ r * z) =
          (t : K) ^ ((s : ℤ) - (r : ℤ) + (p i : ℤ)) * F i x z :=
  by rfl

@[grind =]
lemma isNonAutQuasiHomogeneous_iff {p : Fin m → ℕ} {r s : ℕ}
    {F : Fin m → (Fin m → K) → K → K} :
    IsNonAutQuasiHomogeneous p r s F ↔
      ∀ (t : Kˣ) (x : Fin m → K) (z : K) (i : Fin m),
        F i (weightedScale p (t : K) x) ((t : K) ^ r * z) =
          (t : K) ^ ((s : ℤ) - (r : ℤ) + (p i : ℤ)) * F i x z :=
  Iff.rfl

/-- When $s = r + 1$, the integer scaling exponent $(s : \mathbb{Z}) - (r : \mathbb{Z}) +
(p_i : \mathbb{Z})$ reduces to the natural-number power $(t : K)^{p_i + 1}$. -/
theorem IsNonAutQuasiHomogeneous.apply_of_eq_succ {p : Fin m → ℕ} {r s : ℕ}
    {F : Fin m → (Fin m → K) → K → K} (hF : IsNonAutQuasiHomogeneous p r s F)
    (hs : s = r + 1) (t : Kˣ) (x : Fin m → K) (z : K) (i : Fin m) :
    F i (weightedScale p (t : K) x) ((t : K) ^ r * z) = (t : K) ^ (p i + 1) * F i x z := by
  have hexp : (s : ℤ) - (r : ℤ) + (p i : ℤ) = ((p i + 1 : ℕ) : ℤ) := by omega
  rw [hF t x z i, hexp, zpow_natCast]

/-- Characterization of `IsNonAutQuasiHomogeneous p r (r + 1) F` with natural-number exponent
$p_i + 1$. -/
theorem isNonAutQuasiHomogeneous_succ_iff (p : Fin m → ℕ) (r : ℕ)
    (F : Fin m → (Fin m → K) → K → K) :
    IsNonAutQuasiHomogeneous p r (r + 1) F ↔
      ∀ (t : Kˣ) (x : Fin m → K) (z : K) (i : Fin m),
        F i (weightedScale p (t : K) x) ((t : K) ^ r * z) = (t : K) ^ (p i + 1) * F i x z := by
  rw [isNonAutQuasiHomogeneous_iff]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ forall_congr' fun z ↦
    forall_congr' fun i ↦ ?_
  have hexp : ((r + 1 : ℕ) : ℤ) - (r : ℤ) + (p i : ℤ) = ((p i + 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Every autonomous degree-one quasi-homogeneous vector field lifts to a non-autonomously
$(p, r, r + 1)$-quasi-homogeneous vector field independent of $z$. -/
theorem IsQuasiHomogeneousDegOne.isNonAutQuasiHomogeneous_const {p : Fin m → ℕ}
    {f : Fin m → (Fin m → K) → K} (hf : IsQuasiHomogeneousDegOne p f) (r : ℕ) :
    IsNonAutQuasiHomogeneous p r (r + 1) (fun i x _ ↦ f i x) := by
  rw [isNonAutQuasiHomogeneous_succ_iff]
  exact fun t x _ i ↦ hf (t : K) x i

/-- **Single-Face Newton Hyperplane Theorem**: if for every component $P_i \in K[x_0, \dots,
x_{m-1}, z]$ and every exponent $e$ in the support of $P_i$, the total $(p, r)$-weight lies on the
hyperplane $\sum_{k=0}^{m-1} p_k e_{\mathrm{inl}(k)} + r e_{\mathrm{inr}(())} = s - r + p_i$ in
$\mathbb{Z}$, then $(x, z) \mapsto P_i(x, z)$ satisfies `IsNonAutQuasiHomogeneous p r s`. -/
theorem isNonAutQuasiHomogeneous_of_newtonHyperplane {p : Fin m → ℕ} {r s : ℕ}
    {P : Fin m → MvPolynomial (Fin m ⊕ Unit) K}
    (hsupp : ∀ (i : Fin m), ∀ e ∈ (P i).support,
      (∑ k : Fin m, (p k : ℤ) * (e (.inl k) : ℤ)) + (r : ℤ) * (e (.inr ()) : ℤ) =
        (s : ℤ) - (r : ℤ) + (p i : ℤ)) :
    IsNonAutQuasiHomogeneous p r s
      (fun i x z ↦ MvPolynomial.eval (Sum.elim x (fun _ ↦ z)) (P i)) := by
  intro t x z i
  classical
  dsimp only
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hprod_eq : ∀ g : Fin m ⊕ Unit → K,
      ∏ v ∈ e.support, g v ^ e v =
        (∏ k : Fin m, g (.inl k) ^ e (.inl k)) * g (.inr ()) ^ e (.inr ()) := by
    intro g
    have huniv : ∏ v ∈ e.support, g v ^ e v = ∏ v : Fin m ⊕ Unit, g v ^ e v := by
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    rw [huniv, Fintype.prod_sum_type,
      Fintype.prod_unique (fun u : Unit ↦ g (.inr u) ^ e (.inr u)), PUnit.default_eq_unit]
  rw [hprod_eq, hprod_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, weightedScale_apply]
  have hx_scale :
      ∏ k : Fin m, ((t : K) ^ p k * x k) ^ e (.inl k) =
        (t : K) ^ (∑ k : Fin m, p k * e (.inl k)) * ∏ k : Fin m, x k ^ e (.inl k) := by
    calc
      ∏ k : Fin m, ((t : K) ^ p k * x k) ^ e (.inl k)
          = (∏ k : Fin m, (t : K) ^ (p k * e (.inl k))) * ∏ k : Fin m, x k ^ e (.inl k) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [mul_pow, ← pow_mul]
      _ = (t : K) ^ (∑ k : Fin m, p k * e (.inl k)) * ∏ k : Fin m, x k ^ e (.inl k) := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hz_scale :
      ((t : K) ^ r * z) ^ e (.inr ()) = (t : K) ^ (r * e (.inr ())) * z ^ e (.inr ()) := by
    rw [mul_pow, ← pow_mul]
  rw [hx_scale, hz_scale]
  have hexp_eq :
      (t : K) ^ (∑ k : Fin m, p k * e (.inl k)) * (t : K) ^ (r * e (.inr ())) =
        (t : K) ^ ((s : ℤ) - (r : ℤ) + (p i : ℤ)) := by
    rw [← pow_add, ← zpow_natCast]
    congr 1
    push_cast
    exact hsupp i e he
  calc
    (P i).coeff e *
        (((t : K) ^ (∑ k : Fin m, p k * e (.inl k)) * ∏ k : Fin m, x k ^ e (.inl k)) *
          ((t : K) ^ (r * e (.inr ())) * z ^ e (.inr ())))
        = ((t : K) ^ (∑ k : Fin m, p k * e (.inl k)) * (t : K) ^ (r * e (.inr ()))) *
            ((P i).coeff e * ((∏ k : Fin m, x k ^ e (.inl k)) * z ^ e (.inr ()))) := by ring
    _ = (t : K) ^ ((s : ℤ) - (r : ℤ) + (p i : ℤ)) *
          ((P i).coeff e * ((∏ k : Fin m, x k ^ e (.inl k)) * z ^ e (.inr ()))) := by
          rw [hexp_eq]

end NonAutonomousField

section KovalevskayaCommRing

variable {m : ℕ} {K : Type*} [CommRing K]

/-- A vector $\xi \in K^m$ lies in the $p$-indicial locus of $f$ if $\xi \neq 0$ and
$-p_i \xi_i = f_i(\xi)$ for all $i \in [m]$. -/
def IsIndicialLocus (p : Fin m → ℕ) (f : Fin m → (Fin m → K) → K) (ξ : Fin m → K) : Prop :=
  ξ ≠ 0 ∧ ∀ i : Fin m, -(p i : K) * ξ i = f i ξ

/-- Definitional equality for `IsIndicialLocus`. -/
lemma isIndicialLocus_def (p : Fin m → ℕ) (f : Fin m → (Fin m → K) → K) (ξ : Fin m → K) :
    IsIndicialLocus p f ξ = (ξ ≠ 0 ∧ ∀ i : Fin m, -(p i : K) * ξ i = f i ξ) :=
  by rfl

@[grind =]
lemma isIndicialLocus_iff {p : Fin m → ℕ} {f : Fin m → (Fin m → K) → K} {ξ : Fin m → K} :
    IsIndicialLocus p f ξ ↔ ξ ≠ 0 ∧ ∀ i : Fin m, -(p i : K) * ξ i = f i ξ :=
  Iff.rfl

/-- Every point of the indicial locus is nonzero. -/
lemma IsIndicialLocus.ne_zero {p : Fin m → ℕ} {f : Fin m → (Fin m → K) → K} {ξ : Fin m → K}
    (hξ : IsIndicialLocus p f ξ) : ξ ≠ 0 :=
  hξ.1

/-- Indicial balance equation $-p_i \xi_i = f_i(\xi)$ at an indicial point. -/
lemma IsIndicialLocus.eq {p : Fin m → ℕ} {f : Fin m → (Fin m → K) → K} {ξ : Fin m → K}
    (hξ : IsIndicialLocus p f ξ) (i : Fin m) : -(p i : K) * ξ i = f i ξ :=
  hξ.2 i

/-- The Kovalevskaya matrix $K(p, F, \xi) \in \mathrm{Mat}_{m \times m}(K)$ of a polynomial tuple
$F \colon [m] \to K[x_0, \dots, x_{m-1}]$ at $\xi \in K^m$, with $(i, j)$-entry
$(\partial_{x_j} F_i)(\xi) + p_i \delta_{ij}$. -/
noncomputable def kovalevskayaMatrix (p : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin m) K)
    (ξ : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦
    MvPolynomial.eval ξ (MvPolynomial.pderiv j (F i)) + if i = j then (p i : K) else 0

/-- Definitional equality for `kovalevskayaMatrix`. -/
lemma kovalevskayaMatrix_def (p : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin m) K)
    (ξ : Fin m → K) :
    kovalevskayaMatrix p F ξ =
      Matrix.of fun i j ↦
        MvPolynomial.eval ξ (MvPolynomial.pderiv j (F i)) + if i = j then (p i : K) else 0 :=
  by rfl

@[simp, grind =]
lemma kovalevskayaMatrix_apply (p : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin m) K)
    (ξ : Fin m → K) (i j : Fin m) :
    kovalevskayaMatrix p F ξ i j =
      MvPolynomial.eval ξ (MvPolynomial.pderiv j (F i)) + if i = j then (p i : K) else 0 :=
  by rfl

/-- **Universal $-1$ Kovalevskaya Exponent**: for any commutative ring $K$, if each $F_i \in
K[x_0, \dots, x_{m-1}]$ is $p$-weighted homogeneous of degree $p_i + 1$ and $-p_i \xi_i = F_i(\xi)$
for every $i \in [m]$, then $v_i := p_i \xi_i$ satisfies $K(p, F, \xi) v = (-1) \cdot v$. -/
theorem kovalevskayaMatrix_mulVec_weightedEuler {p : Fin m → ℕ}
    {F : Fin m → MvPolynomial (Fin m) K}
    (hF : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F i) (p i + 1))
    {ξ : Fin m → K} (hξ : ∀ i : Fin m, -(p i : K) * ξ i = MvPolynomial.eval ξ (F i)) :
    kovalevskayaMatrix p F ξ *ᵥ (fun i ↦ (p i : K) * ξ i) =
      (-1 : K) • (fun i ↦ (p i : K) * ξ i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, kovalevskayaMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  have heuler := congrArg (MvPolynomial.eval ξ) (weightedEuler_mvPolynomial (hF i))
  simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Nat.cast_add, Nat.cast_one] at heuler
  have hsum :
      ∑ j : Fin m, MvPolynomial.eval ξ (MvPolynomial.pderiv j (F i)) * ((p j : K) * ξ j) =
        ((p i : K) + 1) * (-(p i : K) * ξ i) := by
    rw [hξ i, ← heuler]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Specialization of `kovalevskayaMatrix_mulVec_weightedEuler` to points of `IsIndicialLocus`. -/
theorem kovalevskayaMatrix_mulVec_of_isIndicialLocus {p : Fin m → ℕ}
    {F : Fin m → MvPolynomial (Fin m) K}
    (hF : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F i) (p i + 1))
    {ξ : Fin m → K} (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F i)) ξ) :
    kovalevskayaMatrix p F ξ *ᵥ (fun i ↦ (p i : K) * ξ i) =
      (-1 : K) • (fun i ↦ (p i : K) * ξ i) :=
  kovalevskayaMatrix_mulVec_weightedEuler hF hξ.2

end KovalevskayaCommRing

section KovalevskayaDomain

variable {m : ℕ} {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

/-- Over a characteristic-zero integral domain, if all weights satisfy $p_i \ge 1$ and $\xi \neq 0$,
then the Euler radial vector $i \mapsto p_i \xi_i$ is nonzero. -/
theorem weightedEulerVec_ne_zero {p : Fin m → ℕ} (hp : ∀ i : Fin m, 1 ≤ p i)
    {ξ : Fin m → K} (hξ : ξ ≠ 0) :
    (fun i : Fin m ↦ (p i : K) * ξ i) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
  refine Function.ne_iff.mpr ⟨i, mul_ne_zero ?_ hi⟩
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hp i))

/-- Over a characteristic-zero integral domain, when all weights satisfy $p_i \ge 1$ and $\xi$ lies
in the $p$-indicial locus of a degree-one weighted homogeneous polynomial system $F$, $-1$ is a
root of the characteristic polynomial of `kovalevskayaMatrix p F ξ`. -/
theorem eval_neg_one_charpoly_kovalevskayaMatrix {p : Fin m → ℕ} (hp : ∀ i : Fin m, 1 ≤ p i)
    {F : Fin m → MvPolynomial (Fin m) K}
    (hF : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F i) (p i + 1))
    {ξ : Fin m → K} (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F i)) ξ) :
    (kovalevskayaMatrix p F ξ).charpoly.eval (-1 : K) = 0 := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i ↦ (p i : K) * ξ i, weightedEulerVec_ne_zero hp hξ.1, ?_⟩
  have hdiag :
      (Matrix.diagonal fun _ : Fin m ↦ (-1 : K)) *ᵥ (fun i ↦ (p i : K) * ξ i) =
        (-1 : K) • (fun i ↦ (p i : K) * ξ i) := by
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, hdiag,
    kovalevskayaMatrix_mulVec_of_isIndicialLocus hF hξ, sub_self]

/-- Over a characteristic-zero integral domain, $X + 1$ divides the characteristic polynomial of
`kovalevskayaMatrix p F ξ` at every indicial point $\xi$ when $p_i \ge 1$ for all $i$. -/
theorem X_add_one_dvd_charpoly_kovalevskayaMatrix {p : Fin m → ℕ} (hp : ∀ i : Fin m, 1 ≤ p i)
    {F : Fin m → MvPolynomial (Fin m) K}
    (hF : ∀ i : Fin m, MvPolynomial.IsWeightedHomogeneous p (F i) (p i + 1))
    {ξ : Fin m → K} (hξ : IsIndicialLocus p (fun i x ↦ MvPolynomial.eval x (F i)) ξ) :
    (Polynomial.X + 1 : Polynomial K) ∣ (kovalevskayaMatrix p F ξ).charpoly := by
  have hpoly : (Polynomial.X + 1 : Polynomial K) = Polynomial.X - Polynomial.C (-1 : K) := by
    simp [sub_neg_eq_add]
  rw [hpoly, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  exact eval_neg_one_charpoly_kovalevskayaMatrix hp hF hξ

end KovalevskayaDomain

section ComplexFDeriv

/-- Over any nontrivially normed field $K$, differentiating multivariate polynomial evaluation at
$x \in K^m$ along the $j$-th standard basis vector `Pi.single j 1` recovers $(\partial_{x_j} P)(x)$.
-/
theorem fderiv_eval_mvPolynomial_single {m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : MvPolynomial (Fin m) K) (x : Fin m → K) (j : Fin m) :
    fderiv K (fun y : Fin m → K ↦ MvPolynomial.eval y P) x (Pi.single j 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  rw [(P.hasFDerivAt_eval x).fderiv]
  simp [Pi.single_apply]

/-- **Complex Fréchet Derivative Bridge**: over $\mathbb{C}$, the $(i, j)$-entry of
`kovalevskayaMatrix p F ξ` agrees with the $\mathbb{C}$-Fréchet derivative of $x \mapsto F_i(x)$ at
$\xi$ applied to `Pi.single j 1`, plus $p_i \delta_{ij}$. -/
theorem kovalevskayaMatrix_eq_fderiv {m : ℕ} (p : Fin m → ℕ)
    (F : Fin m → MvPolynomial (Fin m) ℂ) (ξ : Fin m → ℂ) (i j : Fin m) :
    kovalevskayaMatrix p F ξ i j =
      fderiv ℂ (fun x : Fin m → ℂ ↦ MvPolynomial.eval x (F i)) ξ (Pi.single j 1) +
        if i = j then (p i : ℂ) else 0 := by
  rw [kovalevskayaMatrix_apply, fderiv_eval_mvPolynomial_single]

end ComplexFDeriv

section PainleveOneBenchmark

/-- The anisotropic weight vector $p = (2, 3)$ of the first Painlevé system $\dot{x}_0 = x_1$,
$\dot{x}_1 = 6 x_0^2 + z$. -/
def painleveOneWeights : Fin 2 → ℕ := ![2, 3]

/-- Definitional equality for `painleveOneWeights`. -/
lemma painleveOneWeights_def : painleveOneWeights = ![2, 3] := by rfl

@[simp, grind =]
lemma painleveOneWeights_zero : painleveOneWeights 0 = 2 := by rfl

@[simp, grind =]
lemma painleveOneWeights_one : painleveOneWeights 1 = 3 := by rfl

/-- The autonomous principal part $F^{\mathrm{aut}}(x_0, x_1) = (x_1, 6 x_0^2)$ of Painlevé I over
a commutative ring $K$. -/
noncomputable def painleveOneAut {K : Type*} [CommRing K] : Fin 2 → MvPolynomial (Fin 2) K :=
  ![MvPolynomial.X 1, MvPolynomial.C (6 : K) * MvPolynomial.X 0 ^ 2]

/-- Definitional equality for `painleveOneAut`. -/
lemma painleveOneAut_def {K : Type*} [CommRing K] :
    painleveOneAut (K := K) =
      ![MvPolynomial.X 1, MvPolynomial.C (6 : K) * MvPolynomial.X 0 ^ 2] :=
  by rfl

@[simp, grind =]
lemma painleveOneAut_zero {K : Type*} [CommRing K] :
    painleveOneAut (K := K) 0 = MvPolynomial.X 1 :=
  by rfl

@[simp, grind =]
lemma painleveOneAut_one {K : Type*} [CommRing K] :
    painleveOneAut (K := K) 1 = MvPolynomial.C (6 : K) * MvPolynomial.X 0 ^ 2 :=
  by rfl

/-- The canonical indicial balance point $\xi = (1, -2)$ of Painlevé I. -/
def painleveOneIndicial {K : Type*} [CommRing K] : Fin 2 → K := ![1, -2]

/-- Definitional equality for `painleveOneIndicial`. -/
lemma painleveOneIndicial_def {K : Type*} [CommRing K] :
    painleveOneIndicial (K := K) = ![1, -2] :=
  by rfl

@[simp, grind =]
lemma painleveOneIndicial_zero {K : Type*} [CommRing K] :
    painleveOneIndicial (K := K) 0 = 1 :=
  by rfl

@[simp, grind =]
lemma painleveOneIndicial_one {K : Type*} [CommRing K] :
    painleveOneIndicial (K := K) 1 = -2 :=
  by rfl

/-- Each component $F^{\mathrm{aut}}_i$ of `painleveOneAut` is $(2, 3)$-weighted homogeneous of
weighted degree $p_i + 1$. -/
theorem isWeightedHomogeneous_painleveOneAut {K : Type*} [CommRing K] (i : Fin 2) :
    MvPolynomial.IsWeightedHomogeneous painleveOneWeights
      (painleveOneAut (K := K) i) (painleveOneWeights i + 1) := by
  fin_cases i
  · simpa using MvPolynomial.isWeightedHomogeneous_X K painleveOneWeights (1 : Fin 2)
  · simpa using MvPolynomial.IsWeightedHomogeneous.C_mul
      ((MvPolynomial.isWeightedHomogeneous_X K painleveOneWeights (0 : Fin 2)).pow 2) (6 : K)

/-- Over any nontrivial commutative ring $K$, $\xi = (1, -2)$ belongs to the $(2, 3)$-indicial locus
of `painleveOneAut`. -/
theorem isIndicialLocus_painleveOne {K : Type*} [CommRing K] [Nontrivial K] :
    IsIndicialLocus painleveOneWeights
      (fun i x ↦ MvPolynomial.eval x (painleveOneAut (K := K) i)) painleveOneIndicial := by
  refine ⟨?_, fun i ↦ ?_⟩
  · intro h0
    have h1 : (1 : K) = 0 := by simpa using congrFun h0 0
    exact one_ne_zero h1
  · fin_cases i
    · simp
    · simp; ring

/-- Explicit $2 \times 2$ Kovalevskaya matrix $\begin{pmatrix} 2 & 1 \\ 12 & 3 \end{pmatrix}$ of
Painlevé I at $\xi = (1, -2)$. -/
theorem kovalevskayaMatrix_painleveOne_eq {K : Type*} [CommRing K] :
    kovalevskayaMatrix painleveOneWeights (painleveOneAut (K := K)) painleveOneIndicial =
      Matrix.of ![![2, 1], ![12, 3]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [kovalevskayaMatrix_apply]
  · simp [kovalevskayaMatrix_apply]
  · simp [kovalevskayaMatrix_apply, Derivation.leibniz, MvPolynomial.pderiv_X]; ring
  · simp [kovalevskayaMatrix_apply, Derivation.leibniz, MvPolynomial.pderiv_X]

/-- The characteristic polynomial of the Painlevé I Kovalevskaya matrix at $\xi = (1, -2)$ factors
into the universal Euler factor $X + 1$ and the resonant Kovalevskaya factor $X - 6$. -/
theorem charpoly_kovalevskayaMatrix_painleveOne {K : Type*} [CommRing K] :
    (kovalevskayaMatrix painleveOneWeights (painleveOneAut (K := K))
        painleveOneIndicial).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (6 : K)) := by
  nontriviality K
  rw [kovalevskayaMatrix_painleveOne_eq, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
    map_mul, map_ofNat, map_one]
  ring

/-- Non-autonomous Painlevé I polynomial vector field $P_0(x_0, x_1, z) = x_1$,
$P_1(x_0, x_1, z) = 6 x_0^2 + z$ in $K[x_0, x_1, z]$. -/
noncomputable def painleveOneNonAutPoly {K : Type*} [CommRing K] :
    Fin 2 → MvPolynomial (Fin 2 ⊕ Unit) K :=
  ![MvPolynomial.X (.inl 1),
    MvPolynomial.C (6 : K) * MvPolynomial.X (.inl 0) ^ 2 + MvPolynomial.X (.inr ())]

/-- Definitional equality for `painleveOneNonAutPoly`. -/
lemma painleveOneNonAutPoly_def {K : Type*} [CommRing K] :
    painleveOneNonAutPoly (K := K) =
      ![MvPolynomial.X (.inl 1),
        MvPolynomial.C (6 : K) * MvPolynomial.X (.inl 0) ^ 2 + MvPolynomial.X (.inr ())] :=
  by rfl

@[simp, grind =]
lemma painleveOneNonAutPoly_zero {K : Type*} [CommRing K] :
    painleveOneNonAutPoly (K := K) 0 = MvPolynomial.X (.inl 1) :=
  by rfl

@[simp, grind =]
lemma painleveOneNonAutPoly_one {K : Type*} [CommRing K] :
    painleveOneNonAutPoly (K := K) 1 =
      MvPolynomial.C (6 : K) * MvPolynomial.X (.inl 0) ^ 2 + MvPolynomial.X (.inr ()) :=
  by rfl

/-- Over any field $K$, the full non-autonomous Painlevé I polynomial vector field
$(x_1, 6 x_0^2 + z)$ satisfies the single-face Newton hyperplane condition for $(p, r, s) =
((2, 3), 4, 5)$ and is non-autonomously $((2, 3), 4, 5)$-quasi-homogeneous. -/
theorem isNonAutQuasiHomogeneous_painleveOne {K : Type*} [Field K] :
    IsNonAutQuasiHomogeneous painleveOneWeights 4 5
      (fun i x z ↦ MvPolynomial.eval (Sum.elim x (fun _ ↦ z))
        (painleveOneNonAutPoly (K := K) i)) := by
  classical
  refine isNonAutQuasiHomogeneous_of_newtonHyperplane fun i e he ↦ ?_
  fin_cases i
  · change e ∈ (painleveOneNonAutPoly (K := K) 0).support at he
    rw [painleveOneNonAutPoly_zero, MvPolynomial.support_X, Finset.mem_singleton] at he
    subst he
    simp [Fin.sum_univ_two]
  · change e ∈ (painleveOneNonAutPoly (K := K) 1).support at he
    rw [painleveOneNonAutPoly_one] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with he1 | he2
    · rw [MvPolynomial.C_mul_X_pow_eq_monomial] at he1
      have he1_sub := MvPolynomial.support_monomial_subset he1
      rw [Finset.mem_singleton] at he1_sub
      subst he1_sub
      simp [Fin.sum_univ_two]
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at he2
      subst he2
      simp

end PainleveOneBenchmark

end PaperLib.Dynamics
