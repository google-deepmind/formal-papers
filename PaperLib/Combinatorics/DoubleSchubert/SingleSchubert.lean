module

public import PaperLib.Combinatorics.DoubleSchubert.CauchyMolevSagan
public import PaperLib.Combinatorics.DoubleSchubert.DividedDiff
public import PaperLib.Combinatorics.DoubleSchubert.DominantPerm
public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm
public import PaperLib.Combinatorics.DoubleSchubert.Polynomial

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# Single Schubert Polynomials, Prefix Symmetric Polynomials, and Monk's Rule

Specializes double Schubert polynomials $\mathfrak{S}_u(x; y)$ at $y = 0$ to obtain single
Schubert polynomials $\mathfrak{S}_u(x) \in R[x]$ over any commutative ring $R$, proves their
divided-difference action, constant-term evaluation, free $R$-basis theorem, finite-level
staircase submodule basis theorem, prefix elementary and complete homogeneous symmetric polynomial
divided-difference laws, and Monk's multiplication rule.

## Main declarations

* Single Schubert polynomials & bases: `schubertPoly`, `schubertPoly_of_isDominant`,
  `map_schubertPoly`, `adjNatDivDiff_schubertPoly`, `divDiff_schubertPoly`,
  `evalZero_schubertPoly`, `evalZero_divDiff_schubertPoly`, `schubertPoly_linearIndependent`,
  `eq_sum_evalZero_divDiff_mul_schubertPoly`, `schubertPolyBasis`.
* Staircase submodule & monomials: `staircaseSubmodule`, `schubertPoly_mem_staircaseSubmodule`,
  `staircaseSchubertBasis`, `IsSingleMonomial`, `isSingleMonomial_schubertPoly_of_isDominant`.
* Prefix symmetric polynomials & Monk's rule: `esymmPrefixPoly`, `hsymmPrefixPoly`,
  `esymmPrefixPoly_succ_succ`, `hsymmPrefixPoly_succ_succ`, `adjNatDivDiff_esymmPrefixPoly_of_ne`,
  `adjNatDivDiff_esymmPrefixPoly_succ`, `adjNatDivDiff_hsymmPrefixPoly_of_ne`,
  `adjNatDivDiff_hsymmPrefixPoly_succ`, `monkPairs`, `esymmPrefixPoly_one_mul_schubertPoly`,
  `hsymmPrefixPoly_one_mul_schubertPoly`.

## References

* Dora Woodruff, *Single-SEM Schubert Polynomials*, arXiv:2503.03903 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section SingleSchubert
variable {R : Type*} [CommRing R]

variable (R) in
/-- The single Schubert polynomial $\mathfrak{S}_w(x) = \mathfrak{S}_w(x; 0) \in R[x]$. -/
noncomputable def schubertPoly (w : SymmInf) : MvPolynomial ℕ R :=
  evalCoeffZero R (doubleSchubert R w)

variable (R) in
lemma schubertPoly_def (w : SymmInf) :
    schubertPoly R w = evalCoeffZero R (doubleSchubert R w) := rfl

@[simp] theorem schubertPoly_one : schubertPoly R 1 = 1 := by
  rw [schubertPoly_def, doubleSchubert_one, map_one]

/-- Simple reflection Schubert polynomial: $\mathfrak{S}_{s_i}(x) = \sum_{r=0}^i x_r$. -/
theorem schubertPoly_simpleReflection (i : ℕ) :
    schubertPoly R (simpleReflection i) = ∑ r ∈ Finset.range (i + 1), MvPolynomial.X r := by
  rw [schubertPoly_def, doubleSchubert_simpleReflection, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- First simple reflection Schubert polynomial: $\mathfrak{S}_{s_0}(x) = x_0$. -/
theorem schubertPoly_simpleReflection_zero :
    schubertPoly R (simpleReflection 0) = MvPolynomial.X 0 := by
  rw [schubertPoly_simpleReflection, Finset.sum_range_one]

/-- Dominant single Schubert polynomial: $\mathfrak{S}_\mu(x) = x^{\mathfrak{c}(\mu)}$. -/
theorem schubertPoly_of_isDominant {μ : SymmInf} (hμ : IsDominant μ) :
    schubertPoly R μ = MvPolynomial.monomial (lehmerCode μ) 1 := by
  rw [schubertPoly_def, doubleSchubert_of_isDominant hμ, map_prod, codeDiagram_def,
    Finset.prod_biUnion]
  · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]; simp [Finset.prod_const]
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hij (congrArg Prod.fst (h1'.trans h2'.symm))

/-- Longest permutation Schubert polynomial:
$\mathfrak{S}_{w_0(n)}(x) = x^{\mathfrak{c}(w_0(n))}$. -/
theorem schubertPoly_longestPerm (n : ℕ) :
    schubertPoly R (longestPerm n) = MvPolynomial.monomial (lehmerCode (longestPerm n)) 1 :=
  schubertPoly_of_isDominant (isDominant_longestPerm n)

/-- Base change of `schubertPoly` under any ring homomorphism $\varphi : R \to S$. -/
theorem map_schubertPoly {S : Type*} [CommRing S] (φ : R →+* S) (w : SymmInf) :
    MvPolynomial.map φ (schubertPoly R w) = schubertPoly S w := by
  rw [schubertPoly_def, schubertPoly_def, ← map_doubleSchubert φ w, evalCoeffZero_def,
    evalCoeffZero_def, MvPolynomial.map_map, MvPolynomial.map_map]
  congr 1; exact MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Adjacent divided-difference action on single Schubert polynomials. -/
theorem adjNatDivDiff_schubertPoly (u : SymmInf) (i : ℕ) :
    adjNatDivDiff R i (schubertPoly R u) =
      if coxeterLength (u * simpleReflection i) < coxeterLength u then
        schubertPoly R (u * simpleReflection i)
      else 0 := by
  rw [schubertPoly_def, evalCoeffZero_def,
    ← map_adjNatDivDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R)), adjNatDivDiff_doubleSchubert]
  split_ifs <;> simp [schubertPoly_def, evalCoeffZero_def]

/-- General divided-difference action on single Schubert polynomials. -/
theorem divDiff_schubertPoly (u w : SymmInf) :
    divDiff R w (schubertPoly R u) =
      if coxeterLength (u * w⁻¹) + coxeterLength w = coxeterLength u then
        schubertPoly R (u * w⁻¹)
      else 0 := by
  rw [schubertPoly_def, evalCoeffZero_def, ← map_divDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R)),
    divDiff_doubleSchubert]; split_ifs <;> simp [schubertPoly_def, evalCoeffZero_def]

/-- Top self divided difference: $\partial^u(\mathfrak{S}_u(x)) = 1$. -/
@[simp] theorem divDiff_schubertPoly_self (u : SymmInf) :
    divDiff R u (schubertPoly R u) = 1 := by
  classical
  rw [schubertPoly_def, evalCoeffZero_def, ← map_divDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R)),
    divDiff_doubleSchubert_of_length_le le_rfl, ite_eq_left rfl, map_one]

/-- Vanishing of $\partial^w(\mathfrak{S}_u(x))$ when $\ell(u) \le \ell(w)$ and $u \neq w$. -/
theorem divDiff_schubertPoly_of_length_le_of_ne {u w : SymmInf}
    (h : coxeterLength u ≤ coxeterLength w) (hne : u ≠ w) :
    divDiff R w (schubertPoly R u) = 0 := by
  classical
  rw [schubertPoly_def, evalCoeffZero_def, ← map_divDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R)),
    divDiff_doubleSchubert_of_length_le h, ite_eq_right hne, map_zero]

/-- When $\ell(u) \le \ell(w)$, $\partial^w(\mathfrak{S}_u(x)) = \delta_{u, w}$. -/
theorem divDiff_schubertPoly_of_length_le (u w : SymmInf) [Decidable (u = w)]
    (h : coxeterLength u ≤ coxeterLength w) :
    divDiff R w (schubertPoly R u) = if u = w then 1 else 0 := by
  by_cases huw : u = w
  · subst huw; rw [ite_eq_left rfl, divDiff_schubertPoly_self]
  · rw [ite_eq_right huw, divDiff_schubertPoly_of_length_le_of_ne h huw]

private lemma evalZero_evalCoeffZero_eq_evalZero_evalDiag (P : DoublePoly R) :
    MvPolynomial.eval (fun _ ↦ (0 : R)) (evalCoeffZero R P) =
      MvPolynomial.eval (fun _ ↦ (0 : R)) (evalDiag R P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => rw [evalCoeffZero_C, evalDiag_C, MvPolynomial.eval_C]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X _ _ hp => simp only [map_mul, ← xPoly_def, evalCoeffZero_xPoly, evalDiag_xPoly, hp]

/-- Constant-term evaluation: $\mathfrak{S}_u(0) = \delta_{u, 1}$. -/
theorem evalZero_schubertPoly (u : SymmInf) [Decidable (u = 1)] :
    MvPolynomial.eval (fun _ ↦ (0 : R)) (schubertPoly R u) = if u = 1 then 1 else 0 := by
  rw [schubertPoly_def, evalZero_evalCoeffZero_eq_evalZero_evalDiag, evalDiag_doubleSchubert]
  split_ifs <;> simp

/-- Evaluation at $0$ of divided differences: $(\partial^w \mathfrak{S}_u)(0) = \delta_{u, w}$. -/
theorem evalZero_divDiff_schubertPoly (u w : SymmInf) [Decidable (u = w)] :
    MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R w (schubertPoly R u)) =
      if u = w then 1 else 0 := by
  rw [schubertPoly_def, evalCoeffZero_def, ← map_divDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R)),
    ← evalCoeffZero_def, evalZero_evalCoeffZero_eq_evalZero_evalDiag,
    evalDiag_divDiff_doubleSchubert]; split_ifs <;> simp

/-- Every single Schubert polynomial is nonzero over a nontrivial commutative ring. -/
theorem schubertPoly_ne_zero [Nontrivial R] (u : SymmInf) : schubertPoly R u ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (fun f ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R u f)) h0
  rw [map_zero, map_zero, evalZero_divDiff_schubertPoly, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-- Stability formula: for $u \in S_{n+1}$,
$\mathfrak{S}_u(x) = \partial^{u^{-1} w_0(n)}(\mathfrak{S}_{w_0(n)}(x))$. -/
theorem schubertPoly_eq_divDiff_longestPerm {n : ℕ} {u : SymmInf}
    (hu : u ∈ symmSubgroup (n + 1)) :
    schubertPoly R u = divDiff R (u⁻¹ * longestPerm n) (schubertPoly R (longestPerm n)) := by
  rw [schubertPoly_def, schubertPoly_def, doubleSchubert_longestPerm,
    doubleSchubert_eq_of_mem_symmSubgroup hu, evalCoeffZero_def,
    map_divDiff (MvPolynomial.eval fun _ : ℕ ↦ (0 : R))]

private lemma evalZero_divDiff_sum_schubertPoly (s : Finset SymmInf) (g : SymmInf → R)
    (v : SymmInf) [Decidable (v ∈ s)] :
    MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R v (∑ x ∈ s, g x • schubertPoly R x)) =
      if v ∈ s then g v else 0 := by
  classical
  rw [map_sum, map_sum]
  trans ∑ x ∈ s, if x = v then g x else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [LinearMap.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      evalZero_divDiff_schubertPoly]; split_ifs <;> simp
  · rw [Finset.sum_ite_eq' s v g]; by_cases hv : v ∈ s <;> simp [hv]

/-- The single Schubert polynomials $\{\mathfrak{S}_w(x) \mid w \in S_\infty\}$ are $R$-linearly
independent in $R[x]$. -/
theorem schubertPoly_linearIndependent : LinearIndependent R (schubertPoly R) := by
  classical
  rw [linearIndependent_iff']; intro s g hg v hv
  have hev := congrArg (fun f ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R v f)) hg
  rwa [evalZero_divDiff_sum_schubertPoly, ite_eq_left hv, map_zero, map_zero] at hev

private lemma evalCoeffZero_map_C (f : MvPolynomial ℕ R) :
    evalCoeffZero R (MvPolynomial.map MvPolynomial.C f) = f := by
  rw [evalCoeffZero_def, MvPolynomial.map_map]
  convert MvPolynomial.map_id f; exact RingHom.ext fun _ ↦ by simp

variable (R) in
/-- The free $R$-module basis $\{\mathfrak{S}_w(x) \mid w \in S_\infty\}$ of $R[x]$. -/
noncomputable def schubertPolyBasis : Module.Basis SymmInf R (MvPolynomial ℕ R) :=
  Module.Basis.mk schubertPoly_linearIndependent fun f _ ↦ by
    have hf := congrArg (evalCoeffZero R)
      (eq_sum_evalDiag_divDiff_mul_doubleSchubert (R := R) (MvPolynomial.map MvPolynomial.C f))
    rw [evalCoeffZero_map_C, map_sum] at hf; rw [hf]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [map_mul, evalCoeffZero_C, ← MvPolynomial.smul_eq_C_mul, ← schubertPoly_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

@[simp, grind =] theorem schubertPolyBasis_apply (w : SymmInf) :
    schubertPolyBasis R w = schubertPoly R w := by simp [schubertPolyBasis]

/-- Coordinate extraction in `schubertPolyBasis R`: the $w$-th coefficient of $f \in R[x]$ is
$(\partial^w f)(0)$. -/
@[simp, grind =] theorem schubertPolyBasis_repr_apply (f : MvPolynomial ℕ R) (w : SymmInf) :
    (schubertPolyBasis R).repr f w = MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R w f) := by
  classical
  have hf := ((schubertPolyBasis R).linearCombination_repr f).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf; simp_rw [schubertPolyBasis_apply] at hf
  have hev := congrArg (fun p ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R w p)) hf
  rw [evalZero_divDiff_sum_schubertPoly] at hev; rw [hev]; split_ifs with hw
  · rfl
  · exact Finsupp.notMem_support_iff.mp hw

/-- Canonical finite-support expansion of any $f \in R[x]$ in the single Schubert basis. -/
theorem eq_sum_evalZero_divDiff_mul_schubertPoly (f : MvPolynomial ℕ R) :
    f = ∑ w ∈ ((schubertPolyBasis R).repr f).support,
      MvPolynomial.C (MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R w f)) * schubertPoly R w := by
  conv_lhs => rw [← (schubertPolyBasis R).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [schubertPolyBasis_repr_apply, schubertPolyBasis_apply, MvPolynomial.smul_eq_C_mul]

end SingleSchubert

section StaircaseAndMonomials
variable {R : Type*} [CommRing R]

variable (R) in
/-- The finite-level staircase submodule of $R[x]$ spanned by monomials $x^m$ with
$m_i \le n - 1 - i$ for all $i \in \mathbb{N}$. -/
noncomputable def staircaseSubmodule (n : ℕ) : Submodule R (MvPolynomial ℕ R) :=
  Submodule.span R {f : MvPolynomial ℕ R |
    ∃ m : ℕ →₀ ℕ, (∀ i : ℕ, m i ≤ n - 1 - i) ∧ f = MvPolynomial.monomial m 1}

variable (R) in
lemma staircaseSubmodule_def (n : ℕ) : staircaseSubmodule R n = Submodule.span R
    {f : MvPolynomial ℕ R | ∃ m : ℕ →₀ ℕ,
      (∀ i : ℕ, m i ≤ n - 1 - i) ∧ f = MvPolynomial.monomial m 1} := rfl

/-- Monomial-support characterization of `staircaseSubmodule R n`. -/
theorem mem_staircaseSubmodule_iff {n : ℕ} {f : MvPolynomial ℕ R} :
    f ∈ staircaseSubmodule R n ↔ ∀ m ∈ f.support, ∀ i : ℕ, m i ≤ n - 1 - i := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem _ hg => obtain ⟨m, hm, rfl⟩ := hg; exact fun _ hm' ↦
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')) ▸ hm
    | zero => intro _ hm; simp at hm
    | add _ _ _ _ h₁ h₂ =>
      exact fun m hm ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h₁ m) (h₂ m)
    | smul _ _ _ hg => exact fun m hm ↦ hg m (MvPolynomial.support_smul hm)
  · rw [MvPolynomial.as_sum f]; refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [show MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hf m hm, rfl⟩)

/-- Every monomial with exponent vector bounded by $n - 1 - i$ belongs to `staircaseSubmodule R n`.
-/
theorem monomial_mem_staircaseSubmodule {n : ℕ} {m : ℕ →₀ ℕ} (hm : ∀ i : ℕ, m i ≤ n - 1 - i) :
    MvPolynomial.monomial m (1 : R) ∈ staircaseSubmodule R n := Submodule.subset_span ⟨m, hm, rfl⟩

/-- Monotonicity of staircase submodules: `staircaseSubmodule R m ≤ staircaseSubmodule R n`. -/
theorem staircaseSubmodule_mono {m n : ℕ} (h : m ≤ n) :
    staircaseSubmodule R m ≤ staircaseSubmodule R n := fun _ hf ↦
  mem_staircaseSubmodule_iff.mpr fun e he i ↦
    (mem_staircaseSubmodule_iff.mp hf e he i).trans (by omega)

private lemma adjNatDivDiff_X_pow_mul_X_pow_of_le (r : ℕ) {a b : ℕ} (hba : b ≤ a) :
    adjNatDivDiff R r ((MvPolynomial.X r : MvPolynomial ℕ R) ^ a * MvPolynomial.X (r + 1) ^ b) =
      ∑ k ∈ Finset.range (a - b), MvPolynomial.monomial
        (Finsupp.single r (b + k) + Finsupp.single (r + 1) (a - 1 - k)) 1 := by
  rw [adjNatDivDiff_eq_iff, map_mul, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hsum : ∑ k ∈ Finset.range (a - b), MvPolynomial.monomial
        (Finsupp.single r (b + k) + Finsupp.single (r + 1) (a - 1 - k)) (1 : R) =
      (MvPolynomial.X r * MvPolynomial.X (r + 1)) ^ b * ∑ k ∈ Finset.range (a - b),
        MvPolynomial.X r ^ k * MvPolynomial.X (r + 1) ^ (a - b - 1 - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < a - b := Finset.mem_range.mp hk
    rw [← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X_pow_eq_monomial,
      ← MvPolynomial.X_pow_eq_monomial, mul_pow, show a - 1 - k = b + (a - b - 1 - k) by omega,
      pow_add, pow_add]; ring
  rw [hsum, ← mul_assoc, mul_comm (MvPolynomial.X r - MvPolynomial.X (r + 1)), mul_assoc,
    mul_comm (MvPolynomial.X r - MvPolynomial.X (r + 1)), geom_sum₂_mul, mul_sub, mul_pow,
    mul_assoc, mul_comm (MvPolynomial.X (r + 1) ^ b), ← mul_assoc, ← pow_add, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hba]; ring

private lemma adjNatDivDiff_rename_swap (r : ℕ) (P : MvPolynomial ℕ R) :
    adjNatDivDiff R r (MvPolynomial.rename (Equiv.swap r (r + 1)) P) = -adjNatDivDiff R r P := by
  rw [adjNatDivDiff_eq_iff, MvPolynomial.rename_rename,
    show (Equiv.swap r (r + 1) ∘ Equiv.swap r (r + 1)) = id from funext (Equiv.swap_apply_self _ _),
    MvPolynomial.rename_id, AlgHom.id_apply, mul_neg, mul_adjNatDivDiff, neg_sub]

/-- Stability of `staircaseSubmodule R n` under `adjNatDivDiff R r` for $r + 1 < n$. -/
theorem adjNatDivDiff_mem_staircaseSubmodule {n r : ℕ} (hr : r + 1 < n) {f : MvPolynomial ℕ R}
    (hf : f ∈ staircaseSubmodule R n) : adjNatDivDiff R r f ∈ staircaseSubmodule R n := by
  induction hf using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨m, hm, rfl⟩ := hg; let m₀ : ℕ →₀ ℕ := (m.erase r).erase (r + 1)
    have hsplit : m = m₀ + Finsupp.single r (m r) + Finsupp.single (r + 1) (m (r + 1)) := by
      ext i; simp only [add_apply, m₀, Finsupp.erase_apply, Finsupp.single_apply]
      by_cases hi1 : i = r + 1; · subst i; simp
      · by_cases hir : i = r; · subst i; simp
        · simp [hi1, hir]
    have hswap0 : MvPolynomial.rename (Equiv.swap r (r + 1)) (MvPolynomial.monomial m₀ (1 : R)) =
        MvPolynomial.monomial m₀ 1 := by
      rw [MvPolynomial.rename_monomial]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : R)) ?_; ext i
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      by_cases hir : i = r; · subst i; simp [m₀, Equiv.swap_apply_left]
      · by_cases hi1 : i = r + 1; · subst i; simp [m₀, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hir hi1]
    have hmul : MvPolynomial.monomial m (1 : R) = MvPolynomial.monomial m₀ 1 *
        (MvPolynomial.X r ^ m r * MvPolynomial.X (r + 1) ^ m (r + 1)) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        ← add_assoc, ← hsplit]
    have hterm : ∀ {a b : ℕ}, a ≤ n - 1 - r → b ≤ a → MvPolynomial.monomial m₀ (1 : R) *
        adjNatDivDiff R r (MvPolynomial.X r ^ a * MvPolynomial.X (r + 1) ^ b) ∈
          staircaseSubmodule R n := fun {a b} ha hba ↦ by
      rw [adjNatDivDiff_X_pow_mul_X_pow_of_le r hba, Finset.mul_sum]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hklt : k < a - b := Finset.mem_range.mp hk
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
      refine monomial_mem_staircaseSubmodule fun i ↦ ?_
      simp only [add_apply, m₀, Finsupp.erase_apply, Finsupp.single_apply]
      by_cases hir : i = r; · subst i; simp; omega
      · by_cases hi1 : i = r + 1; · subst i; simp; omega
        · simpa [hir, hi1, Ne.symm hir, Ne.symm hi1] using hm i
    rw [hmul, adjNatDivDiff_mul_of_swap_eq r hswap0]
    rcases le_total (m (r + 1)) (m r) with hle | hle
    · exact hterm (hm r) hle
    · have hsw : (MvPolynomial.X r : MvPolynomial ℕ R) ^ m r * MvPolynomial.X (r + 1) ^ m (r + 1) =
          MvPolynomial.rename (Equiv.swap r (r + 1))
            (MvPolynomial.X r ^ m (r + 1) * MvPolynomial.X (r + 1) ^ m r) := by
        simp [map_mul, map_pow, mul_comm]
      rw [hsw, adjNatDivDiff_rename_swap, mul_neg]
      exact Submodule.neg_mem _ (hterm ((hm (r + 1)).trans (by omega)) hle)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ _ h

private lemma adjNatDivDiff_eq_zero_of_mem_staircaseSubmodule {n r : ℕ} (hr : ¬ r + 1 < n)
    {f : MvPolynomial ℕ R} (hf : f ∈ staircaseSubmodule R n) : adjNatDivDiff R r f = 0 :=
  adjNatDivDiff_eq_zero_of_notMem_vars
    (fun h ↦ by obtain ⟨m, hm, hmr⟩ := (MvPolynomial.mem_vars_iff_mem_support r).mp h
                have := mem_staircaseSubmodule_iff.mp hf m hm r
                have := Finsupp.mem_support_iff.mp hmr; omega)
    (fun h ↦ by obtain ⟨m, hm, hmr⟩ := (MvPolynomial.mem_vars_iff_mem_support (r + 1)).mp h
                have := mem_staircaseSubmodule_iff.mp hf m hm (r + 1)
                have := Finsupp.mem_support_iff.mp hmr; omega)

private lemma prod_adjNatDivDiff_staircase {n : ℕ} (L : List ℕ) :
    (∀ {f : MvPolynomial ℕ R}, f ∈ staircaseSubmodule R n → (∀ r ∈ L, r + 1 < n) →
      ((L.map (adjNatDivDiff R)).prod) f ∈ staircaseSubmodule R n) ∧
    (∀ {f : MvPolynomial ℕ R}, f ∈ staircaseSubmodule R n → (∃ r ∈ L, ¬ r + 1 < n) →
      ((L.map (adjNatDivDiff R)).prod) f = 0) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun hf _ ↦ by simpa using hf, fun _ ⟨_, hr, _⟩ ↦ by simp at hr⟩
  | append_singleton L j ih =>
    refine ⟨fun hf hL ↦ ?_, fun hf ⟨r, hr, hrn⟩ ↦ ?_⟩
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_apply_eq_comp]
      exact ih.1 (adjNatDivDiff_mem_staircaseSubmodule (hL j (by simp)) hf)
        (fun r hr ↦ hL r (List.mem_append_left [j] hr))
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_apply_eq_comp]
      by_cases hj : j + 1 < n
      · refine ih.2 (adjNatDivDiff_mem_staircaseSubmodule hj hf) ?_
        rcases List.mem_append.mp hr with h1 | h2
        · exact ⟨r, h1, hrn⟩
        · rw [List.mem_singleton] at h2; subst h2; exact absurd hj hrn
      · rw [adjNatDivDiff_eq_zero_of_mem_staircaseSubmodule hj hf, map_zero]

/-- If $f \in \mathrm{staircaseSubmodule}\,R\,n$ and $w \notin S_n$, then $\partial^w(f) = 0$. -/
theorem divDiff_eq_zero_of_mem_staircaseSubmodule_of_not_mem {n : ℕ} {f : MvPolynomial ℕ R}
    (hf : f ∈ staircaseSubmodule R n) {w : SymmInf} (hw : w ∉ symmSubgroup n) :
    divDiff R w f = 0 := by
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
  have hbad : ∃ r ∈ L, ¬ r + 1 < n := by
    by_contra hnot; push Not at hnot; exact hw (hprod ▸ wordProd_mem_symmSubgroup hnot)
  rw [divDiff_eq_prod_of_reduced hprod hlen]; exact (prod_adjNatDivDiff_staircase L).2 hf hbad

/-- Every single Schubert polynomial $\mathfrak{S}_u(x)$ ($u \in S_n$) belongs to
`staircaseSubmodule R n`. -/
theorem schubertPoly_mem_staircaseSubmodule {n : ℕ} {u : SymmInf} (hu : u ∈ symmSubgroup n) :
    schubertPoly R u ∈ staircaseSubmodule R n := by
  rcases n with _ | m
  · obtain rfl : u = 1 := by ext i; exact hu i (Nat.zero_le i)
    rw [schubertPoly_one, ← map_one MvPolynomial.C, ← MvPolynomial.monomial_zero']
    exact monomial_mem_staircaseSubmodule fun _ ↦ Nat.zero_le _
  · rw [schubertPoly_eq_divDiff_longestPerm hu]
    obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup
      (mul_mem (inv_mem hu) (longestPerm_mem_symmSubgroup m))
    rw [divDiff_eq_prod_of_reduced hprod hlen]
    refine (prod_adjNatDivDiff_staircase L).1 ?_ hbd
    rw [schubertPoly_longestPerm]; refine monomial_mem_staircaseSubmodule fun i ↦ ?_
    by_cases hi : i ≤ m
    · rw [lehmerCode_longestPerm_of_le hi]; omega
    · rw [lehmerCode_longestPerm_of_gt (by omega)]; exact Nat.zero_le _

variable (R) in
/-- The finite-level Schubert basis $\{\mathfrak{S}_u(x) \mid u \in S_n\}$ of
`staircaseSubmodule R n`. -/
noncomputable def staircaseSchubertBasis (n : ℕ) :
    Module.Basis (symmSubgroup n) R (staircaseSubmodule R n) := by
  refine Module.Basis.mk (v := fun u : symmSubgroup n ↦
      ⟨schubertPoly R u.val, schubertPoly_mem_staircaseSubmodule u.property⟩) ?_ ?_
  · rw [linearIndependent_iff']; intro s g hg u hu
    have hg' : ∑ v ∈ s, g v • (schubertPoly R ∘ Subtype.val) v = 0 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        Function.comp_apply] using congrArg Subtype.val hg
    exact (linearIndependent_iff'.mp (schubertPoly_linearIndependent.comp _ Subtype.val_injective))
      s g hg' u hu
  · intro ⟨f, hf⟩ _
    have hmem : ∀ w ∈ ((schubertPolyBasis R).repr f).support, w ∈ symmSubgroup n := fun w hw ↦ by
      by_contra hnot
      have h0 := divDiff_eq_zero_of_mem_staircaseSubmodule_of_not_mem hf hnot
      rw [Finsupp.mem_support_iff, schubertPolyBasis_repr_apply, h0, map_zero] at hw; exact hw rfl
    have heq : (⟨f, hf⟩ : staircaseSubmodule R n) =
        ∑ w ∈ ((schubertPolyBasis R).repr f).support.attach,
          (MvPolynomial.eval (fun _ ↦ (0 : R)) (divDiff R w.val f)) •
            (⟨schubertPoly R w.val, schubertPoly_mem_staircaseSubmodule (hmem w.val w.property)⟩ :
              staircaseSubmodule R n) := by
      apply Subtype.ext; rw [Submodule.coe_sum]; change f = _
      conv_lhs => rw [eq_sum_evalZero_divDiff_mul_schubertPoly f]
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.smul_eq_C_mul]
    rw [heq]; exact Submodule.sum_mem _ fun w _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w.val, hmem w.val w.property⟩, rfl⟩)

@[simp, grind =] theorem staircaseSchubertBasis_apply (n : ℕ) (u : symmSubgroup n) :
    (staircaseSchubertBasis R n u : MvPolynomial ℕ R) = schubertPoly R u.val := by
  simp [staircaseSchubertBasis]

/-- Predicate asserting that a polynomial $f \in R[x]$ is a single monic monomial $x^m$. -/
def IsSingleMonomial {S : Type*} [CommSemiring S] (f : MvPolynomial ℕ S) : Prop :=
  ∃ m : ℕ →₀ ℕ, f = MvPolynomial.monomial m 1

@[simp, grind =] theorem isSingleMonomial_iff {S : Type*} [CommSemiring S]
    {f : MvPolynomial ℕ S} : IsSingleMonomial f ↔ ∃ m : ℕ →₀ ℕ, f = MvPolynomial.monomial m 1 :=
  Iff.rfl

/-- Every dominant single Schubert polynomial is a single monic monomial. -/
theorem isSingleMonomial_schubertPoly_of_isDominant {μ : SymmInf} (hμ : IsDominant μ) :
    IsSingleMonomial (schubertPoly R μ) := ⟨lehmerCode μ, schubertPoly_of_isDominant hμ⟩

end StaircaseAndMonomials

section PrefixSymmetric
variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Degree-$d$ elementary symmetric polynomial $e^k_d(x) = e_d(x_0, \dots, x_{k-1})$ in $R[x]$. -/
noncomputable def esymmPrefixPoly (k d : ℕ) : MvPolynomial ℕ R :=
  MvPolynomial.aeval (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
    (MvPolynomial.esymm (Fin k) R d)

variable (R) in
/-- Degree-$d$ complete homogeneous symmetric polynomial $h^k_d(x) = h_d(x_0, \dots, x_{k-1})$. -/
noncomputable def hsymmPrefixPoly (k d : ℕ) : MvPolynomial ℕ R :=
  MvPolynomial.aeval (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
    (MvPolynomial.hsymm (Fin k) R d)

variable (R) in
lemma esymmPrefixPoly_def (k d : ℕ) :
    esymmPrefixPoly R k d = MvPolynomial.aeval
      (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
      (MvPolynomial.esymm (Fin k) R d) := rfl

variable (R) in
lemma hsymmPrefixPoly_def (k d : ℕ) :
    hsymmPrefixPoly R k d = MvPolynomial.aeval
      (fun i : Fin k ↦ (MvPolynomial.X i.val : MvPolynomial ℕ R))
      (MvPolynomial.hsymm (Fin k) R d) := rfl

@[simp] theorem esymmPrefixPoly_zero_right (k : ℕ) : esymmPrefixPoly R k 0 = 1 := by
  simp [esymmPrefixPoly_def]

@[simp] theorem hsymmPrefixPoly_zero_right (k : ℕ) : hsymmPrefixPoly R k 0 = 1 := by
  simp [hsymmPrefixPoly_def]

/-- Degree-$1$ elementary symmetric polynomial: $e^k_1(x) = \sum_{i=0}^{k-1} x_i$. -/
theorem esymmPrefixPoly_one_right (k : ℕ) :
    esymmPrefixPoly R k 1 = ∑ i ∈ Finset.range k, MvPolynomial.X i := by
  rw [esymmPrefixPoly_def, MvPolynomial.esymm_one, map_sum, ← Fin.sum_univ_eq_sum_range]; simp

/-- Degree-$1$ complete homogeneous symmetric polynomial: $h^k_1(x) = \sum_{i=0}^{k-1} x_i$. -/
theorem hsymmPrefixPoly_one_right (k : ℕ) :
    hsymmPrefixPoly R k 1 = ∑ i ∈ Finset.range k, MvPolynomial.X i := by
  rw [hsymmPrefixPoly_def, MvPolynomial.hsymm_one, map_sum, ← Fin.sum_univ_eq_sum_range]; simp

/-- For $d > k$, $e^k_d(x) = 0$. -/
theorem esymmPrefixPoly_of_gt {k d : ℕ} (hkd : k < d) : esymmPrefixPoly R k d = 0 := by
  rw [esymmPrefixPoly_def, MvPolynomial.esymm,
    Finset.powersetCard_eq_empty.mpr (by simpa using hkd), Finset.sum_empty, map_zero]

/-- Vanishing of $e^0_d(x)$ for $d \ge 1$. -/
theorem esymmPrefixPoly_zero_left {d : ℕ} (hd : 1 ≤ d) : esymmPrefixPoly R 0 d = 0 :=
  esymmPrefixPoly_of_gt hd

/-- Vanishing of $h^0_d(x)$ for $d \ge 1$. -/
theorem hsymmPrefixPoly_zero_left {d : ℕ} (hd : 1 ≤ d) : hsymmPrefixPoly R 0 d = 0 := by
  have : IsEmpty (Sym (Fin 0) d) := ⟨fun s ↦ by
    obtain ⟨x, -⟩ :=
        Multiset.card_pos_iff_exists_mem.mp (by rw [s.property]; omega); exact Fin.elim0 x⟩
  simp [hsymmPrefixPoly_def, MvPolynomial.hsymm]

/-- Top elementary symmetric polynomial: $e^k_k(x) = \prod_{i=0}^{k-1} x_i$. -/
theorem esymmPrefixPoly_self (k : ℕ) :
    esymmPrefixPoly R k k = ∏ i ∈ Finset.range k, MvPolynomial.X i := by
  rw [esymmPrefixPoly_def, MvPolynomial.esymm,
    show Finset.powersetCard k (Finset.univ : Finset (Fin k)) = {Finset.univ} by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card s (by simpa using h), fun h ↦ by simp [h]⟩,
    Finset.sum_singleton, map_prod, ← Fin.prod_univ_eq_prod_range]; simp

/-- Pascal recurrence $e^{k+1}_{d+1}(x) = e^k_{d+1}(x) + x_k e^k_d(x)$. -/
theorem esymmPrefixPoly_succ_succ (k d : ℕ) :
    esymmPrefixPoly R (k + 1) (d + 1) =
      esymmPrefixPoly R k (d + 1) + MvPolynomial.X k * esymmPrefixPoly R k d := by
  have huniv : (Finset.univ : Finset (Fin (k + 1))).val =
      Fin.last k ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.castSucc := by
    rw [Fin.univ_castSuccEmb, Finset.cons_val, Finset.map_val]; rfl
  rw [esymmPrefixPoly_def, esymmPrefixPoly_def, esymmPrefixPoly_def,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, huniv, Multiset.map_cons, Multiset.map_map,
    Fin.val_last, Multiset.esymm_cons]; rfl

/-- Pascal recurrence $h^{k+1}_{d+1}(x) = h^k_{d+1}(x) + x_k h^{k+1}_d(x)$. -/
theorem hsymmPrefixPoly_succ_succ (k d : ℕ) :
    hsymmPrefixPoly R (k + 1) (d + 1) =
      hsymmPrefixPoly R k (d + 1) + MvPolynomial.X k * hsymmPrefixPoly R (k + 1) d := by
  let a : MvPolynomial ℕ R := MvPolynomial.X k
  let F : PowerSeries (MvPolynomial ℕ R) := PowerSeries.mk fun n ↦ hsymmPrefixPoly R k n
  let G : PowerSeries (MvPolynomial ℕ R) := PowerSeries.mk fun n ↦ a ^ n
  have hprod : PowerSeries.mk (fun n ↦ hsymmPrefixPoly R (k + 1) n) = F * G := by
    simp only [hsymmPrefixPoly_def, F, G, a, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hG : G = 1 + PowerSeries.C a * PowerSeries.X * G := by
    ext n; cases n with
    | zero => simp [G]
    | succ n =>
      simp [G, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, pow_succ']
  have hrel : PowerSeries.mk (fun n ↦ hsymmPrefixPoly R (k + 1) n) =
      F + PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun n ↦ hsymmPrefixPoly R (k + 1) n) :=
    by
    conv_lhs => rw [hprod, hG]
    rw [mul_add, mul_one, hprod]; ring
  simpa only [PowerSeries.coeff_mk, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, F, a] using congrArg (PowerSeries.coeff (d + 1)) hrel

private lemma map_aeval_nat {S τ : Type*} [CommSemiring S] (φ : R →+* S)
    (g : τ → MvPolynomial ℕ R) (p : MvPolynomial τ R) :
    MvPolynomial.map φ (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.map φ (g j)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [map_add, hp, hq] | mul_X _ _ hp => simp [map_mul, hp]

private lemma rename_swap_aeval_fin {i k : ℕ} (hik : i + 1 < k) {p : MvPolynomial (Fin k) R}
    (hp : p.IsSymmetric) :
    MvPolynomial.rename (Equiv.swap i (i + 1))
        (MvPolynomial.aeval (fun j : Fin k ↦ (MvPolynomial.X j.val : MvPolynomial ℕ R)) p) =
      MvPolynomial.aeval (fun j : Fin k ↦ (MvPolynomial.X j.val : MvPolynomial ℕ R)) p := by
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hik⟩
  have hσ : ∀ j : Fin k, Equiv.swap i (i + 1) j.val = (σ j).val := fun j ↦ by
    simp only [σ, Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> simp_all
  have hren : ∀ q : MvPolynomial (Fin k) R, MvPolynomial.rename (Equiv.swap i (i + 1))
      (MvPolynomial.aeval (fun j : Fin k ↦ (MvPolynomial.X j.val : MvPolynomial ℕ R)) q) =
      MvPolynomial.aeval (fun j : Fin k ↦ (MvPolynomial.X (σ j).val : MvPolynomial ℕ R)) q := by
    intro q; induction q using MvPolynomial.induction_on with
    | C _ => simp | add _ _ h1 h2 => simp [map_add, h1, h2] | mul_X _ _ h1 => simp [map_mul, h1, hσ]
  rw [hren]
  exact (MvPolynomial.aeval_rename σ
    (fun j : Fin k ↦ (MvPolynomial.X j.val : MvPolynomial ℕ R)) p).symm.trans (by rw [hp σ])

/-- Base change of `esymmPrefixPoly` under any ring homomorphism $\varphi : R \to S$. -/
theorem map_esymmPrefixPoly {S : Type*} [CommSemiring S] (φ : R →+* S) (k d : ℕ) :
    MvPolynomial.map φ (esymmPrefixPoly R k d) = esymmPrefixPoly S k d := by
  rw [esymmPrefixPoly_def, esymmPrefixPoly_def, map_aeval_nat, MvPolynomial.map_esymm]; simp

/-- Base change of `hsymmPrefixPoly` under any ring homomorphism $\varphi : R \to S$. -/
theorem map_hsymmPrefixPoly {S : Type*} [CommSemiring S] (φ : R →+* S) (k d : ℕ) :
    MvPolynomial.map φ (hsymmPrefixPoly R k d) = hsymmPrefixPoly S k d := by
  rw [hsymmPrefixPoly_def, hsymmPrefixPoly_def, map_aeval_nat, MvPolynomial.map_hsymm]; simp

/-- Symmetry of $e^k_d(x)$ under swapping $x_i, x_{i+1}$ when $i + 1 < k$. -/
theorem rename_swap_esymmPrefixPoly_of_lt {i k : ℕ} (d : ℕ) (hik : i + 1 < k) :
    MvPolynomial.rename (Equiv.swap i (i + 1)) (esymmPrefixPoly R k d) = esymmPrefixPoly R k d :=
  rename_swap_aeval_fin hik (MvPolynomial.esymm_isSymmetric (Fin k) R d)

/-- Symmetry of $h^k_d(x)$ under swapping $x_i, x_{i+1}$ when $i + 1 < k$. -/
theorem rename_swap_hsymmPrefixPoly_of_lt {i k : ℕ} (d : ℕ) (hik : i + 1 < k) :
    MvPolynomial.rename (Equiv.swap i (i + 1)) (hsymmPrefixPoly R k d) = hsymmPrefixPoly R k d :=
  rename_swap_aeval_fin hik (MvPolynomial.hsymm_isSymmetric (Fin k) R d)

private lemma mem_vars_X_eq {i x : ℕ} (hx : x ∈ (MvPolynomial.X i : MvPolynomial ℕ R).vars) :
    x = i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ℕ R) 0, MvPolynomial.vars_0] at hx
    exact False.elim (Finset.notMem_empty x hx)
  · exact Finset.mem_singleton.mp (by rwa [MvPolynomial.vars_X] at hx)

/-- Every variable occurring in `esymmPrefixPoly R k d` has index $< k$. -/
theorem lt_of_mem_vars_esymmPrefixPoly {k d x : ℕ} (hx : x ∈ (esymmPrefixPoly R k d).vars) :
    x < k := by
  rw [esymmPrefixPoly_def, MvPolynomial.esymm, map_sum] at hx
  obtain ⟨_, -, hxt⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
  rw [map_prod] at hxt
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hxt)
  rw [MvPolynomial.aeval_X] at hxi; exact (mem_vars_X_eq hxi) ▸ i.isLt

/-- Every variable occurring in `hsymmPrefixPoly R k d` has index $< k$. -/
theorem lt_of_mem_vars_hsymmPrefixPoly {k d x : ℕ} (hx : x ∈ (hsymmPrefixPoly R k d).vars) :
    x < k := by
  rw [hsymmPrefixPoly_def, TauCeti.hsymm_eq_sum_piAntidiag, map_sum] at hx
  obtain ⟨_, -, hxγ⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
  rw [map_prod] at hxγ
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hxγ)
  rw [map_pow, MvPolynomial.aeval_X] at hxi
  exact (mem_vars_X_eq (MvPolynomial.vars_pow _ _ hxi)) ▸ i.isLt

end PrefixSymmetric

section PrefixSymmetricDivDiff
variable {R : Type*} [CommRing R]

/-- Adjacent divided difference $\partial^{s_i}(e^k_d(x))$ vanishes whenever $k \neq i + 1$. -/
theorem adjNatDivDiff_esymmPrefixPoly_of_ne {i k d : ℕ} (h : k ≠ i + 1) :
    adjNatDivDiff R i (esymmPrefixPoly R k d) = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact adjNatDivDiff_eq_zero_of_notMem_vars
      (fun hx ↦ by have := lt_of_mem_vars_esymmPrefixPoly hx; omega)
      (fun hx ↦ by have := lt_of_mem_vars_esymmPrefixPoly hx; omega)
  · exact (adjNatDivDiff_eq_zero_iff i).mpr (rename_swap_esymmPrefixPoly_of_lt d hgt)

/-- Adjacent divided difference law $\partial^{s_i}(e^{i+1}_{d+1}(x)) = e^i_d(x)$. -/
theorem adjNatDivDiff_esymmPrefixPoly_succ (i d : ℕ) :
    adjNatDivDiff R i (esymmPrefixPoly R (i + 1) (d + 1)) = esymmPrefixPoly R i d := by
  have hswap : MvPolynomial.rename (Equiv.swap i (i + 1)) (esymmPrefixPoly R i d) =
      esymmPrefixPoly R i d :=
    (adjNatDivDiff_eq_zero_iff i).mp (adjNatDivDiff_esymmPrefixPoly_of_ne (by omega))
  rw [esymmPrefixPoly_succ_succ, map_add, adjNatDivDiff_esymmPrefixPoly_of_ne (by omega), zero_add,
    mul_comm, adjNatDivDiff_mul_of_swap_eq i hswap, adjNatDivDiff_X_self, mul_one]

/-- Adjacent divided difference $\partial^{s_i}(h^k_d(x))$ vanishes whenever $k \neq i + 1$. -/
theorem adjNatDivDiff_hsymmPrefixPoly_of_ne {i k d : ℕ} (h : k ≠ i + 1) :
    adjNatDivDiff R i (hsymmPrefixPoly R k d) = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact adjNatDivDiff_eq_zero_of_notMem_vars
      (fun hx ↦ by have := lt_of_mem_vars_hsymmPrefixPoly hx; omega)
      (fun hx ↦ by have := lt_of_mem_vars_hsymmPrefixPoly hx; omega)
  · exact (adjNatDivDiff_eq_zero_iff i).mpr (rename_swap_hsymmPrefixPoly_of_lt d hgt)

/-- Adjacent divided difference law $\partial^{s_i}(h^{i+1}_{d+1}(x)) = h^{i+2}_d(x)$. -/
theorem adjNatDivDiff_hsymmPrefixPoly_succ (i d : ℕ) :
    adjNatDivDiff R i (hsymmPrefixPoly R (i + 1) (d + 1)) = hsymmPrefixPoly R (i + 2) d := by
  rw [adjNatDivDiff_eq_iff]
  have hrec : hsymmPrefixPoly R (i + 1) (d + 1) =
      hsymmPrefixPoly R (i + 2) (d + 1) - MvPolynomial.X (i + 1) * hsymmPrefixPoly R (i + 2) d := by
    have h := hsymmPrefixPoly_succ_succ (R := R) (i + 1) d; linear_combination -h
  have hren : MvPolynomial.rename (Equiv.swap i (i + 1)) (hsymmPrefixPoly R (i + 1) (d + 1)) =
      hsymmPrefixPoly R (i + 2) (d + 1) - MvPolynomial.X i * hsymmPrefixPoly R (i + 2) d := by
    rw [hrec, map_sub, map_mul, rename_swap_hsymmPrefixPoly_of_lt (d + 1) (by omega),
      rename_swap_hsymmPrefixPoly_of_lt d (by omega), MvPolynomial.rename_X, Equiv.swap_apply_right]
  rw [hren, hrec]; ring

/-- If $w \in S_n$ and $Q \in R[x]$ is invariant under every adjacent swap $s_i$ with $i + 1 < n$,
then $\partial^w(P Q) = \partial^w(P) Q$. -/
theorem divDiff_mul_of_forall_swap_eq {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    {Q : MvPolynomial ℕ R}
    (hQ : ∀ i : ℕ, i + 1 < n → MvPolynomial.rename (Equiv.swap i (i + 1)) Q = Q)
    (P : MvPolynomial ℕ R) : divDiff R w (P * Q) = divDiff R w P * Q := by
  obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [divDiff_eq_prod_of_reduced hprod hlen]
  suffices ∀ M : List ℕ, (∀ i ∈ M, i + 1 < n) →
      ((M.map (adjNatDivDiff R)).prod) (P * Q) = ((M.map (adjNatDivDiff R)).prod) P * Q from
    this L hbd
  intro M; induction M with
  | nil => intro _; simp
  | cons i M ih =>
    intro hM; simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun j hj ↦ hM j (List.mem_cons_of_mem i hj)), mul_comm _ Q,
      adjNatDivDiff_mul_of_swap_eq i (hQ i (hM i (List.mem_cons_self ..))), mul_comm]

end PrefixSymmetricDivDiff

section MonkRule
variable {R : Type*} [CommRing R]

/-- The finite set of Monk cover pairs $(i, q)$ with $i < k \le q$ and
$\ell(u t_{i, q}) = \ell(u) + 1$. -/
noncomputable def monkPairs (u : SymmInf) (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).biUnion fun i ↦ ((chevalleyCovers u i).filter (k ≤ ·)).image (i, ·)

lemma monkPairs_def (u : SymmInf) (k : ℕ) :
    monkPairs u k =
      (Finset.range k).biUnion fun i ↦ ((chevalleyCovers u i).filter (k ≤ ·)).image (i, ·) := rfl

@[simp, grind =] theorem mem_monkPairs_iff {u : SymmInf} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ monkPairs u k ↔
      p.1 < k ∧ k ≤ p.2 ∧ coxeterLength (u * swapPerm p.1 p.2) = coxeterLength u + 1 := by
  simp only [monkPairs_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, mem_chevalleyCovers_iff]
  exact ⟨fun ⟨_, hik, _, ⟨⟨_, hlen⟩, hkq⟩, hp⟩ ↦ hp ▸ ⟨hik, hkq, hlen⟩,
    fun ⟨hp1, hp2, hlen⟩ ↦ ⟨p.1, hp1, p.2, ⟨⟨by omega, hlen⟩, hp2⟩, rfl⟩⟩

/-- Single-variable Chevalley formula for single Schubert polynomials. -/
theorem X_mul_schubertPoly (u : SymmInf) (i : ℕ) :
    MvPolynomial.X i * schubertPoly R u =
      ∑ q ∈ chevalleyCovers u i,
        (if i < q then (1 : MvPolynomial ℕ R) else -1) * schubertPoly R (u * swapPerm i q) := by
  have h := congrArg (evalCoeffZero R) (X_sub_C_mul_doubleSchubert (R := R) u i 0)
  simp only [map_mul, map_add, map_sum, evalCoeffZero_xPoly, evalCoeffZero_yPoly,
    map_zero, sub_zero, zero_mul, zero_add, ← schubertPoly_def] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)

private lemma sum_biUnion_chevalley {M : Type*} [AddCommMonoid M] (u : SymmInf) (k : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ × ℕ → M) :
    ∑ p ∈ (Finset.range k).biUnion (fun i ↦ ((chevalleyCovers u i).filter P).image (i, ·)), f p =
      ∑ i ∈ Finset.range k, ∑ q ∈ (chevalleyCovers u i).filter P, f (i, q) := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hij (congrArg Prod.fst (h1'.trans h2'.symm))

/-- **Monk's rule**: $e^k_1(x) \mathfrak{S}_u(x) =
\sum_{(i, q) \in \mathrm{monkPairs}(u, k)} \mathfrak{S}_{u t_{i, q}}(x)$. -/
theorem esymmPrefixPoly_one_mul_schubertPoly (u : SymmInf) (k : ℕ) :
    esymmPrefixPoly R k 1 * schubertPoly R u =
      ∑ p ∈ monkPairs u k, schubertPoly R (u * swapPerm p.1 p.2) := by
  let g : ℕ × ℕ → MvPolynomial ℕ R := fun p ↦
    (if p.1 < p.2 then (1 : MvPolynomial ℕ R) else -1) * schubertPoly R (u * swapPerm p.1 p.2)
  rw [esymmPrefixPoly_one_right, Finset.sum_mul]; simp_rw [X_mul_schubertPoly]
  have hsplit : (∑ i ∈ Finset.range k, ∑ q ∈ chevalleyCovers u i, g (i, q)) =
      (∑ i ∈ Finset.range k, ∑ q ∈ (chevalleyCovers u i).filter (k ≤ ·),
        schubertPoly R (u * swapPerm i q)) +
      (∑ i ∈ Finset.range k, ∑ q ∈ (chevalleyCovers u i).filter (· < k), g (i, q)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [← Finset.sum_filter_add_sum_filter_not (chevalleyCovers u i) (k ≤ ·)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq ↦ by
        simp only [g, ite_eq_left (show i < q by have := (Finset.mem_filter.mp hq).2; omega),
          one_mul]) (Finset.sum_congr (by ext q; simp [not_le]) fun _ _ ↦ rfl)
  change (∑ i ∈ Finset.range k, ∑ q ∈ chevalleyCovers u i, g (i, q)) = _
  rw [hsplit, ← sum_biUnion_chevalley u k (k ≤ ·) (fun p ↦ schubertPoly R (u * swapPerm p.1 p.2)),
    ← monkPairs_def]
  let T : Finset (ℕ × ℕ) := (Finset.range k ×ˢ Finset.range k).filter fun p ↦
    p.1 ≠ p.2 ∧ coxeterLength (u * swapPerm p.1 p.2) = coxeterLength u + 1
  have hTeq : (Finset.range k).biUnion (fun i ↦ ((chevalleyCovers u i).filter (· < k)).image (i, ·))
      = T := by
    ext ⟨i, q⟩; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image, mem_chevalleyCovers_iff]
    exact ⟨fun ⟨_, hi', _, ⟨⟨hne, hlen⟩, hq'⟩, heq⟩ ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hi', hq'⟩, hne.symm, hlen⟩,
      fun ⟨⟨hi, hq⟩, hne, hlen⟩ ↦ ⟨i, hi, q, ⟨⟨hne.symm, hlen⟩, hq⟩, rfl⟩⟩
  have hswapT : ∀ {a b}, (a, b) ∈ T → (b, a) ∈ T := fun {a b} h ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, swapPerm_comm b a] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2⟩
  have hcancel : (∑ i ∈ Finset.range k, ∑ q ∈ (chevalleyCovers u i).filter (· < k), g (i, q)) = 0 :=
    by
    rw [← sum_biUnion_chevalley u k (· < k) g, hTeq,
      ← Finset.sum_filter_add_sum_filter_not T (fun p ↦ p.1 < p.2)]
    have hbij : ∑ p ∈ T.filter (fun p ↦ ¬ p.1 < p.2), g p =
        ∑ p ∈ T.filter (fun p ↦ p.1 < p.2), -g p :=
      Finset.sum_bij (fun p _ ↦ Prod.swap p) (fun ⟨a, b⟩ hp ↦ by
          obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hp
          have hne := (Finset.mem_filter.mp hT).2.1
          exact Finset.mem_filter.mpr
            ⟨hswapT hT, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun ⟨a, b⟩ hp ↦ by
          obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hp
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨hswapT hT, by omega⟩, rfl⟩)
        (fun ⟨a, b⟩ hp ↦ by
          obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hp
          have hne := (Finset.mem_filter.mp hT).2.1
          simp only [g, Prod.fst_swap, Prod.snd_swap, ite_eq_right hlt,
            ite_eq_left (show b < a by omega), swapPerm_comm b a, one_mul, neg_mul])
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  rw [hcancel, add_zero]

/-- Monk's rule stated for $h^k_1(x) = e^k_1(x)$. -/
theorem hsymmPrefixPoly_one_mul_schubertPoly (u : SymmInf) (k : ℕ) :
    hsymmPrefixPoly R k 1 * schubertPoly R u =
      ∑ p ∈ monkPairs u k, schubertPoly R (u * swapPerm p.1 p.2) := by
  rw [hsymmPrefixPoly_one_right, ← esymmPrefixPoly_one_right, esymmPrefixPoly_one_mul_schubertPoly]

end MonkRule

section Witnesses

/-- Concrete witness: $\mathfrak{S}_{s_1}(x) = x_0 + x_1$. -/
theorem schubertPoly_int_simpleReflection_one :
    schubertPoly ℤ (simpleReflection 1) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [schubertPoly_simpleReflection, Finset.sum_range_succ, Finset.sum_range_one]

/-- Concrete negative witness: $\mathfrak{S}_{s_1}(x)$ is not a single monic monomial. -/
theorem not_isSingleMonomial_schubertPoly_simpleReflection_one :
    ¬ IsSingleMonomial (schubertPoly ℤ (simpleReflection 1)) := by
  rintro ⟨m, hm⟩; rw [schubertPoly_int_simpleReflection_one] at hm
  have hne : Finsupp.single (0 : ℕ) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) 0; simp at this
  have h0 := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff (Finsupp.single 0 1)) hm
  have h1 := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff (Finsupp.single 1 1)) hm
  simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X,
    MvPolynomial.coeff_monomial, hne, hne.symm, ↓reduceIte, add_zero, zero_add] at h0 h1
  exact hne ((by simpa using h0 : Finsupp.single 0 1 = m).trans (by simpa using h1 : _ = m).symm)

/-- Concrete Monk-pair witness: $\mathrm{monkPairs}(1, 1) = \{(0, 1)\}$. -/
theorem monkPairs_one_one : monkPairs 1 1 = {(0, 1)} := by
  ext ⟨a, b⟩
  simp only [mem_monkPairs_iff, Finset.mem_singleton, Prod.mk.injEq, one_mul, coxeterLength_one,
    zero_add]
  refine ⟨fun ⟨ha, hb, hlen⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · obtain rfl : a = 0 := by omega
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff (by omega : 0 < b) 1).mp (by simpa)
    refine ⟨rfl, ?_⟩; by_contra hne
    exact hcov.2 1 (by omega) (by omega) ⟨by simp, by simpa using (show 1 < b by omega)⟩
  · subst ha hb; exact ⟨Nat.zero_lt_one, le_rfl, coxeterLength_simpleReflection 0⟩

end Witnesses

end Combinatorics.DoubleSchubert
