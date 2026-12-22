module

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import PaperLib.FieldTheory.IsAlgClosed.Projective
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Multiprojective Elimination, Hyperplane Intersection, and Algebraic Zero-Dimensional Points

This module develops four foundational results in projective algebraic geometry over fields and
algebraically closed fields:

1. **Multihomogeneous polynomials and multiprojective closed sets**: multihomogeneity
   `MvPolynomial.IsMultihomogeneous`, `MvPolynomial.multihomogeneousComponent`, coordinate-wise
   rescaling identities, vanishing on multiprojective points
   (`Projectivization.evalMultihomogeneousEqZero`), zero loci
   (`Projectivization.multiprojZeroLocus`), and `Projectivization.IsMultiprojClosed` with lattice
   and reindexing closure properties.
2. **Main theorem of elimination theory for multiprojective varieties**: over an algebraically
   closed field `K`, eliminating a single projective factor preserves `IsMultiprojClosed`
   (`Projectivization.isMultiprojClosed_image_comp_some`), deduced from universal closedness of
   `Proj.toSpecZero`, the Projective Nullstellensatz, and infinite-field multihomogeneity descent.
   By induction, projecting onto any subset of factors preserves `IsMultiprojClosed`, and every
   single-factor projection is a projective zero locus of homogeneous polynomials
   (`Projectivization.exists_isHomogeneous_zeroLocus_eq_image_eval`).
3. **Projective hyperplane intersection and finiteness criterion**: over an algebraically closed
   field `K`, any projective zero locus `Projectivization.zeroLocus p ⊆ ℙ^n(K)` disjoint from a
   coordinate hyperplane is finite (`Projectivization.finite_zeroLocus_of_subset_affineOpen`).
   Contrapositively, every infinite projective zero locus intersects every coordinate hyperplane
   and every hyperplane defined by a nonzero linear form
   (`Projectivization.exists_mem_zeroLocus_eval_linear_eq_zero_of_infinite`).
4. **Algebraicity of zero-dimensional points**: over a field extension `K / F` with `K`
   algebraically closed, every zero of a finite zero locus cut out by polynomials with
   `F`-algebraic coefficients has `F`-algebraic coordinates
   (`MvPolynomial.isAlgebraic_of_finite_zeroLocus`), with affine-chart and coordinate-ratio
   corollaries in projective space
   (`Projectivization.isAlgebraic_affineChart_of_finite_inter_affineOpen`).

## Main declarations

- `MvPolynomial.IsMultihomogeneous`, `MvPolynomial.multihomogeneousComponent`,
  `MvPolynomial.IsMultihomogeneous.eval_mul`, `MvPolynomial.sum_multihomogeneousComponent`.
- `Projectivization.evalMultihomogeneousEqZero`, `Projectivization.multiprojZeroLocus`,
  `Projectivization.IsMultiprojClosed`, `Projectivization.isMultiprojClosed_univ`,
  `Projectivization.isMultiprojClosed_empty`, `Projectivization.isMultiprojClosed_inter`,
  `Projectivization.isMultiprojClosed_sInter`, `Projectivization.isMultiprojClosed_iInter`,
  `Projectivization.isMultiprojClosed_preimage_comp`,
  `Projectivization.isMultiprojClosed_unit_iff_exists_zeroLocus`.
- `Projectivization.isMultiprojClosed_image_comp_some`,
  `Projectivization.isMultiprojClosed_image_comp_emb`,
  `Projectivization.exists_isHomogeneous_zeroLocus_eq_image_eval`.
- `Projectivization.finite_zeroLocus_of_subset_affineOpen`,
  `Projectivization.exists_mem_zeroLocus_rep_eq_zero_of_infinite`,
  `Projectivization.exists_mem_zeroLocus_eval_linear_eq_zero_of_infinite`.
- `MvPolynomial.isAlgebraic_of_finite_zeroLocus`,
  `Projectivization.isAlgebraic_affineChart_of_finite_inter_affineOpen`,
  `Projectivization.isAlgebraic_rep_div_of_finite_inter_affineOpen`.
- `Projectivization.exists_bidegree_one_one_elim_witness`,
  `Projectivization.exists_hyperplane_disjoint_finite_algebraic_witness`,
  `Projectivization.exists_not_isMultiprojClosed_witness`.

## References

* Ivan Frolov, *On triangulations with fixed areas*, arXiv:2311.05775 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

/-! ### Part 1: Multihomogeneous polynomials and multiprojective closed sets -/

namespace MvPolynomial

section Multihomogeneous

variable {R : Type*} [CommSemiring R] {ι : Type*} {κ : ι → Type*}

/-- The `d`-th multihomogeneous component of `p : MvPolynomial (Σ i, κ i) R`, keeping only
monomials whose block degree in block `i` equals `d i` for every `i : ι`. -/
noncomputable def multihomogeneousComponent (d : ι →₀ ℕ) (p : MvPolynomial (Σ i, κ i) R) :
    MvPolynomial (Σ i, κ i) R :=
  weightedHomogeneousComponent (fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) d p

/-- Unfolding equation for `MvPolynomial.multihomogeneousComponent`. -/
theorem multihomogeneousComponent_def (d : ι →₀ ℕ) (p : MvPolynomial (Σ i, κ i) R) :
    multihomogeneousComponent d p =
      weightedHomogeneousComponent (fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) d p := rfl

/-- Coefficient characterization of `MvPolynomial.multihomogeneousComponent`. -/
theorem coeff_multihomogeneousComponent [DecidableEq (ι →₀ ℕ)] (d : ι →₀ ℕ)
    (p : MvPolynomial (Σ i, κ i) R) (m : (Σ i, κ i) →₀ ℕ) :
    (multihomogeneousComponent d p).coeff m =
      if Finsupp.weight (fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) m = d then p.coeff m
      else 0 := by
  classical
  simpa [multihomogeneousComponent] using
    coeff_weightedHomogeneousComponent d p m (w := fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ))

/-- Every polynomial equals the finite sum of its multihomogeneous components. -/
theorem sum_multihomogeneousComponent (p : MvPolynomial (Σ i, κ i) R) :
    ∑ᶠ d : ι →₀ ℕ, multihomogeneousComponent d p = p :=
  sum_weightedHomogeneousComponent (fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) p

variable [∀ i, Fintype (κ i)]

/-- A polynomial `p : MvPolynomial (Σ i, κ i) R` is *multihomogeneous of multidegree `d : ι → ℕ`*
if every monomial `m ∈ p.support` has total degree `d i` in block `κ i` for every `i : ι`. -/
def IsMultihomogeneous (d : ι → ℕ) (p : MvPolynomial (Σ i, κ i) R) : Prop :=
  ∀ m ∈ p.support, ∀ i, (∑ j : κ i, m ⟨i, j⟩) = d i

/-- Unfolding equation for `MvPolynomial.IsMultihomogeneous`. -/
theorem isMultihomogeneous_def (d : ι → ℕ) (p : MvPolynomial (Σ i, κ i) R) :
    IsMultihomogeneous d p = ∀ m ∈ p.support, ∀ i, (∑ j : κ i, m ⟨i, j⟩) = d i := rfl

/-- Characterization of `MvPolynomial.IsMultihomogeneous` via nonzero coefficients. -/
theorem isMultihomogeneous_iff {d : ι → ℕ} {p : MvPolynomial (Σ i, κ i) R} :
    IsMultihomogeneous d p ↔ ∀ m, p.coeff m ≠ 0 → ∀ i, (∑ j : κ i, m ⟨i, j⟩) = d i := by
  simp only [IsMultihomogeneous, mem_support_iff]

/-- The zero polynomial is multihomogeneous of every multidegree `d`. -/
@[simp]
theorem isMultihomogeneous_zero (d : ι → ℕ) :
    IsMultihomogeneous d (0 : MvPolynomial (Σ i, κ i) R) := fun m hm ↦ by simp at hm

/-- Constant polynomials are multihomogeneous of multidegree `0`. -/
@[simp]
theorem isMultihomogeneous_C (r : R) :
    IsMultihomogeneous (0 : ι → ℕ) (C r : MvPolynomial (Σ i, κ i) R) := by
  classical
  intro m hm i
  rw [mem_support_iff, coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; simp
  · exact (hm rfl).elim

/-- The constant `1` is multihomogeneous of multidegree `0`. -/
@[simp]
theorem isMultihomogeneous_one :
    IsMultihomogeneous (0 : ι → ℕ) (1 : MvPolynomial (Σ i, κ i) R) := isMultihomogeneous_C 1

/-- The variable `X ⟨i, j⟩` is multihomogeneous of multidegree `Pi.single i 1`. -/
@[simp]
theorem isMultihomogeneous_X [DecidableEq ι] (i : ι) (j : κ i) :
    IsMultihomogeneous (Pi.single i 1) (X ⟨i, j⟩ : MvPolynomial (Σ i, κ i) R) := by
  classical
  intro m hm i'
  rw [mem_support_iff, coeff_X] at hm
  split_ifs at hm with h
  · subst h
    by_cases hi : i' = i
    · subst hi; simp [Finsupp.single_apply]
    · simp [hi]
  · exact (hm rfl).elim

/-- A monomial is multihomogeneous of multidegree `d` if its block exponent sums equal `d`. -/
theorem isMultihomogeneous_monomial {m : (Σ i, κ i) →₀ ℕ} {d : ι → ℕ}
    (hm : ∀ i, (∑ j : κ i, m ⟨i, j⟩) = d i) (r : R) :
    IsMultihomogeneous d (monomial m r) := fun _ hn i ↦
  (Finset.mem_singleton.mp (support_monomial_subset hn)) ▸ hm i

/-- The sum of two multihomogeneous polynomials of multidegree `d` has multidegree `d`. -/
theorem IsMultihomogeneous.add {d : ι → ℕ} {p q : MvPolynomial (Σ i, κ i) R}
    (hp : p.IsMultihomogeneous d) (hq : q.IsMultihomogeneous d) :
    (p + q).IsMultihomogeneous d := by
  classical
  exact fun m hm i ↦ (Finset.mem_union.mp (support_add hm)).elim
    (fun h ↦ hp m h i) (fun h ↦ hq m h i)

/-- A finite sum of multihomogeneous polynomials of multidegree `d` has multidegree `d`. -/
theorem IsMultihomogeneous.sum {α : Type*} {s : Finset α} {d : ι → ℕ}
    {f : α → MvPolynomial (Σ i, κ i) R} (hf : ∀ a ∈ s, (f a).IsMultihomogeneous d) :
    (∑ a ∈ s, f a).IsMultihomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Scaling by a constant preserves multihomogeneity of multidegree `d`. -/
theorem IsMultihomogeneous.C_mul {d : ι → ℕ} {p : MvPolynomial (Σ i, κ i) R}
    (hp : p.IsMultihomogeneous d) (r : R) : (C r * p).IsMultihomogeneous d := fun m hm i ↦ by
  rw [mem_support_iff, coeff_C_mul] at hm
  exact hp m (mem_support_iff.mpr (right_ne_zero_of_mul hm)) i

/-- Multiplying two multihomogeneous polynomials adds their multidegrees. -/
theorem IsMultihomogeneous.mul {d e : ι → ℕ} {p q : MvPolynomial (Σ i, κ i) R}
    (hp : p.IsMultihomogeneous d) (hq : q.IsMultihomogeneous e) :
    (p * q).IsMultihomogeneous (d + e) := by
  classical
  intro m hm i
  rw [mem_support_iff, coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← Finset.mem_antidiagonal.mp hab]
  simp [Finset.sum_add_distrib, hp a (mem_support_iff.mpr (left_ne_zero_of_mul hne)) i,
    hq b (mem_support_iff.mpr (right_ne_zero_of_mul hne)) i]

/-- Raising a multihomogeneous polynomial of multidegree `d` to power `k` gives `k • d`. -/
theorem IsMultihomogeneous.pow {d : ι → ℕ} {p : MvPolynomial (Σ i, κ i) R}
    (hp : p.IsMultihomogeneous d) (k : ℕ) : (p ^ k).IsMultihomogeneous (k • d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul hp

/-- Negation preserves multihomogeneity over a commutative ring. -/
theorem IsMultihomogeneous.neg {S : Type*} [CommRing S] {d : ι → ℕ}
    {p : MvPolynomial (Σ i, κ i) S} (hp : p.IsMultihomogeneous d) : (-p).IsMultihomogeneous d := by
  simpa using hp.C_mul (-1)

/-- Subtraction preserves multihomogeneity of the same multidegree over a commutative ring. -/
theorem IsMultihomogeneous.sub {S : Type*} [CommRing S] {d : ι → ℕ}
    {p q : MvPolynomial (Σ i, κ i) S} (hp : p.IsMultihomogeneous d) (hq : q.IsMultihomogeneous d) :
    (p - q).IsMultihomogeneous d := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

private lemma weight_sigma_single_eq (m : (Σ i, κ i) →₀ ℕ) (i : ι) :
    Finsupp.weight (fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) m i = ∑ j : κ i, m ⟨i, j⟩ := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finset.sum_add_distrib, hf, hg]
  | single x k =>
    rcases x with ⟨i₀, j₀⟩
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    by_cases hi : i₀ = i
    · subst hi; simp [Finsupp.single_apply]
    · simp [Ne.symm hi]

/-- Every `multihomogeneousComponent d p` is multihomogeneous of multidegree `d`. -/
theorem isMultihomogeneous_multihomogeneousComponent (d : ι →₀ ℕ)
    (p : MvPolynomial (Σ i, κ i) R) : (multihomogeneousComponent d p).IsMultihomogeneous d := by
  intro m hm i
  rw [← weight_sigma_single_eq, weightedHomogeneousComponent_isWeightedHomogeneous d p
    (w := fun x : Σ i, κ i ↦ Finsupp.single x.1 (1 : ℕ)) (mem_support_iff.mp hm)]

/-- Coordinate-wise scalar rescaling of a multihomogeneous polynomial pulls out `∏ i, c i ^ d i`. -/
theorem IsMultihomogeneous.eval_mul [Fintype ι] {d : ι → ℕ} {p : MvPolynomial (Σ i, κ i) R}
    (hp : p.IsMultihomogeneous d) (c : ι → R) (v : (Σ i, κ i) → R) :
    eval (fun x ↦ c x.1 * v x) p = (∏ i, c i ^ d i) * eval v p := by
  classical
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hfull : ∀ (f : (Σ i, κ i) → R),
      (∏ x ∈ m.support, f x ^ m x) = ∏ i : ι, ∏ j : κ i, f ⟨i, j⟩ ^ m ⟨i, j⟩ := fun f ↦ by
    change m.prod (fun x k ↦ f x ^ k) = _
    rw [Finsupp.prod_fintype m (fun x k ↦ f x ^ k) (fun _ ↦ pow_zero _), Fintype.prod_sigma]
  rw [hfull, hfull]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hp m hm]
  ring

private lemma isMultihomogeneous_rename_sigma {ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (f : ι' → ι) {d : ι' → ℕ} {p : MvPolynomial (Σ j : ι', κ (f j)) R}
    (hp : p.IsMultihomogeneous d) :
    (rename (fun x : Σ j : ι', κ (f j) ↦ (⟨f x.1, x.2⟩ : Σ i : ι, κ i)) p).IsMultihomogeneous
      (fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ι' ↦ f j = i), d j) := by
  classical
  let g : (Σ j : ι', κ (f j)) → (Σ i : ι, κ i) := fun x ↦ ⟨f x.1, x.2⟩
  intro m hm i
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero g p m (mem_support_iff.mp hm)
  have hmap : ∀ (w : (Σ j : ι', κ (f j)) →₀ ℕ), ∑ k : κ i, (w.mapDomain g) ⟨i, k⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : ι' ↦ f j = i), ∑ k : κ (f j), w ⟨j, k⟩ := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [Finsupp.mapDomain_add, Finset.sum_add_distrib, ha, hb]
    | single x n =>
      rcases x with ⟨j₀, k₀⟩
      rw [Finsupp.mapDomain_single]
      have hinner : ∀ j : ι', ∑ k : κ (f j),
          (Finsupp.single (⟨j₀, k₀⟩ : Σ j, κ (f j)) n) ⟨j, k⟩ = if j = j₀ then n else 0 := by
        intro j; by_cases hj : j = j₀
        · subst hj; simp [Finsupp.single_apply]
        · simp [hj]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : f j₀ = i
      · subst hj
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [g, hk])
          (fun h' ↦ (h' (Finset.mem_univ _)).elim)]
        simp [g]
      · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hj])
        have hne : g ⟨j₀, k₀⟩ ≠ ⟨i, k⟩ := fun heq ↦ hj (congrArg Sigma.fst heq)
        simp [hne]
  rw [hmap u]
  exact Finset.sum_congr rfl fun j _ ↦ hp u (mem_support_iff.mpr hu) j

end Multihomogeneous

end MvPolynomial

namespace Projectivization

section MultiprojClosed

variable {K : Type*} [Field K] {ι : Type*} {κ : ι → Type*}

/-- A polynomial `p : MvPolynomial (Σ i, κ i) K` vanishes at `P : (i : ι) → ℙ K (κ i → K)` if
`p` vanishes on every choice of line vectors `v i ∈ (P i).submodule`. -/
def evalMultihomogeneousEqZero (p : MvPolynomial (Σ i, κ i) K)
    (P : (i : ι) → ℙ K (κ i → K)) : Prop :=
  ∀ v : (i : ι) → κ i → K, (∀ i, v i ∈ (P i).submodule) →
    MvPolynomial.eval (fun x : Σ i, κ i ↦ v x.1 x.2) p = 0

/-- Unfolding equation for `Projectivization.evalMultihomogeneousEqZero`. -/
theorem evalMultihomogeneousEqZero_def (p : MvPolynomial (Σ i, κ i) K)
    (P : (i : ι) → ℙ K (κ i → K)) :
    evalMultihomogeneousEqZero p P = ∀ v : (i : ι) → κ i → K, (∀ i, v i ∈ (P i).submodule) →
      MvPolynomial.eval (fun x : Σ i, κ i ↦ v x.1 x.2) p = 0 := rfl

/-- The multiprojective zero locus of a set `S` of polynomials in `MvPolynomial (Σ i, κ i) K`. -/
def multiprojZeroLocus (S : Set (MvPolynomial (Σ i, κ i) K)) :
    Set ((i : ι) → ℙ K (κ i → K)) :=
  {P | ∀ p ∈ S, evalMultihomogeneousEqZero p P}

/-- Unfolding equation for `Projectivization.multiprojZeroLocus`. -/
theorem multiprojZeroLocus_def (S : Set (MvPolynomial (Σ i, κ i) K)) :
    multiprojZeroLocus S = {P | ∀ p ∈ S, evalMultihomogeneousEqZero p P} := rfl

/-- Membership in `Projectivization.multiprojZeroLocus`. -/
@[simp, grind =]
theorem mem_multiprojZeroLocus_iff {S : Set (MvPolynomial (Σ i, κ i) K)}
    {P : (i : ι) → ℙ K (κ i → K)} :
    P ∈ multiprojZeroLocus S ↔ ∀ p ∈ S, evalMultihomogeneousEqZero p P := Iff.rfl

private lemma submodule_eq_span_rep {V : Type*} [AddCommGroup V] [Module K V] (q : ℙ K V) :
    q.submodule = K ∙ q.rep := by
  conv_lhs => rw [← q.mk_rep, submodule_mk]

variable [∀ i, Fintype (κ i)]

/-- For a multihomogeneous polynomial `p` over finitely many factors, vanishing at `P` is
equivalent to vanishing at the representatives `fun x ↦ (P x.1).rep x.2`. -/
theorem evalMultihomogeneousEqZero_iff_eval_rep [Finite ι] {d : ι → ℕ}
    {p : MvPolynomial (Σ i, κ i) K} (hp : p.IsMultihomogeneous d)
    (P : (i : ι) → ℙ K (κ i → K)) :
    evalMultihomogeneousEqZero p P ↔
      MvPolynomial.eval (fun x : Σ i, κ i ↦ (P x.1).rep x.2) p = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ h (fun i ↦ (P i).rep) fun i ↦ by
      rw [submodule_eq_span_rep]; exact Submodule.mem_span_singleton_self _,
    fun h v hv ↦ ?_⟩
  choose c hc using fun i ↦ Submodule.mem_span_singleton.mp (submodule_eq_span_rep (P i) ▸ hv i)
  have hv_eq : (fun x : Σ i, κ i ↦ v x.1 x.2) = fun x ↦ c x.1 * (P x.1).rep x.2 :=
    funext fun ⟨i, j⟩ ↦ by simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (hc i) j).symm
  rw [hv_eq, hp.eval_mul c (fun x ↦ (P x.1).rep x.2), h, mul_zero]

/-- For a multihomogeneous polynomial `p` over finitely many factors, vanishing at
`fun i ↦ mk K (v i) (hv i)` is equivalent to `eval (fun x ↦ v x.1 x.2) p = 0`. -/
theorem evalMultihomogeneousEqZero_mk_iff [Finite ι] {d : ι → ℕ}
    {p : MvPolynomial (Σ i, κ i) K} (hp : p.IsMultihomogeneous d)
    (v : (i : ι) → κ i → K) (hv : ∀ i, v i ≠ 0) :
    evalMultihomogeneousEqZero p (fun i ↦ mk K (v i) (hv i)) ↔
      MvPolynomial.eval (fun x : Σ i, κ i ↦ v x.1 x.2) p = 0 := by
  have := Fintype.ofFinite ι
  rw [evalMultihomogeneousEqZero_iff_eval_rep hp]
  choose c hc using fun i ↦ exists_smul_eq_mk_rep K (v i) (hv i)
  have hfn : (fun x : Σ i, κ i ↦ (mk K (v x.1) (hv x.1)).rep x.2) =
      fun x ↦ (c x.1 : K) * v x.1 x.2 :=
    funext fun ⟨i, j⟩ ↦ by simpa [Units.smul_def, smul_eq_mul] using (congrFun (hc i) j).symm
  rw [hfn, hp.eval_mul (fun i ↦ (c i : K)) (fun x ↦ v x.1 x.2), mul_eq_zero]
  have hprod : (∏ i : ι, (c i : K) ^ d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (c i).ne_zero
  simp [hprod]

/-- A subset `Z` of `(i : ι) → ℙ K (κ i → K)` is *multiprojective Zariski-closed* if it is the
common zero locus of a set of multihomogeneous polynomials in `MvPolynomial (Σ i, κ i) K`. -/
def IsMultiprojClosed (Z : Set ((i : ι) → ℙ K (κ i → K))) : Prop :=
  ∃ S : Set (MvPolynomial (Σ i, κ i) K),
    (∀ p ∈ S, ∃ d, p.IsMultihomogeneous d) ∧ Z = multiprojZeroLocus S

/-- Unfolding equation for `Projectivization.IsMultiprojClosed`. -/
theorem isMultiprojClosed_def (Z : Set ((i : ι) → ℙ K (κ i → K))) :
    IsMultiprojClosed Z = ∃ S : Set (MvPolynomial (Σ i, κ i) K),
      (∀ p ∈ S, ∃ d, p.IsMultihomogeneous d) ∧ Z = multiprojZeroLocus S := rfl

/-- Characterization of `Projectivization.IsMultiprojClosed`. -/
theorem isMultiprojClosed_iff {Z : Set ((i : ι) → ℙ K (κ i → K))} :
    IsMultiprojClosed Z ↔ ∃ S : Set (MvPolynomial (Σ i, κ i) K),
      (∀ p ∈ S, ∃ d, p.IsMultihomogeneous d) ∧ Z = multiprojZeroLocus S := Iff.rfl

/-- The whole multiprojective space is multiprojective closed. -/
theorem isMultiprojClosed_univ :
    IsMultiprojClosed (Set.univ : Set ((i : ι) → ℙ K (κ i → K))) :=
  ⟨∅, fun _ h ↦ h.elim, by ext P; simp⟩

/-- The empty subset of a multiprojective space is multiprojective closed. -/
theorem isMultiprojClosed_empty :
    IsMultiprojClosed (∅ : Set ((i : ι) → ℙ K (κ i → K))) := by
  refine ⟨{1}, fun p hp ↦ ⟨0, (Set.mem_singleton_iff.mp hp) ▸ MvPolynomial.isMultihomogeneous_one⟩,
    ?_⟩
  ext P; simp only [Set.mem_empty_iff_false, mem_multiprojZeroLocus_iff, Set.mem_singleton_iff,
    forall_eq, false_iff]
  intro h; simpa using h 0 (fun _ ↦ Submodule.zero_mem _)

/-- Arbitrary intersections of multiprojective closed sets are multiprojective closed. -/
theorem isMultiprojClosed_sInter {𝒞 : Set (Set ((i : ι) → ℙ K (κ i → K)))}
    (h𝒞 : ∀ Z ∈ 𝒞, IsMultiprojClosed Z) : IsMultiprojClosed (⋂₀ 𝒞) := by
  classical
  choose S hShom hSeq using fun Z : 𝒞 ↦ h𝒞 Z.val Z.property
  refine ⟨⋃ Z : 𝒞, S Z, fun p hp ↦ let ⟨Z, hZ⟩ := Set.mem_iUnion.mp hp; hShom Z p hZ, ?_⟩
  ext P
  simp only [Set.mem_sInter, mem_multiprojZeroLocus_iff, Set.mem_iUnion, forall_exists_index]
  refine ⟨fun h p Z hp ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have hPZ : P ∈ Z.val := h Z.val Z.property
    rw [hSeq Z, mem_multiprojZeroLocus_iff] at hPZ; exact hPZ p hp
  · have hZeq : Z = multiprojZeroLocus (S ⟨Z, hZ⟩) := hSeq ⟨Z, hZ⟩
    rw [hZeq, mem_multiprojZeroLocus_iff]; exact fun p hp ↦ h p ⟨Z, hZ⟩ hp

/-- Indexed intersections of multiprojective closed sets are multiprojective closed. -/
theorem isMultiprojClosed_iInter {α : Type*} {Z : α → Set ((i : ι) → ℙ K (κ i → K))}
    (hZ : ∀ a, IsMultiprojClosed (Z a)) : IsMultiprojClosed (⋂ a, Z a) := by
  rw [← Set.sInter_range]; exact isMultiprojClosed_sInter fun _ ⟨a, ha⟩ ↦ ha ▸ hZ a

/-- Binary intersections of multiprojective closed sets are multiprojective closed. -/
theorem isMultiprojClosed_inter {Z₁ Z₂ : Set ((i : ι) → ℙ K (κ i → K))}
    (h₁ : IsMultiprojClosed Z₁) (h₂ : IsMultiprojClosed Z₂) : IsMultiprojClosed (Z₁ ∩ Z₂) := by
  rw [← Set.sInter_pair]; exact isMultiprojClosed_sInter fun _ h ↦ h.elim (· ▸ h₁) (· ▸ h₂)

/-- Pulling back a multiprojective closed set along a factor map `f : ι' → ι` preserves
`IsMultiprojClosed`. -/
theorem isMultiprojClosed_preimage_comp [Finite ι] {ι' : Type*} [Finite ι']
    (f : ι' → ι) {Z : Set ((i : ι') → ℙ K (κ (f i) → K))} (hZ : IsMultiprojClosed Z) :
    IsMultiprojClosed ((fun (P : (i : ι) → ℙ K (κ i → K)) (j : ι') ↦ P (f j)) ⁻¹' Z) := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite ι'
  obtain ⟨S, hShom, rfl⟩ := hZ
  let g : (Σ j : ι', κ (f j)) → (Σ i : ι, κ i) := fun x ↦ ⟨f x.1, x.2⟩
  refine ⟨MvPolynomial.rename g '' S, fun _ ⟨p, hp, hq⟩ ↦
    let ⟨_, hd⟩ := hShom p hp; ⟨_, hq ▸ MvPolynomial.isMultihomogeneous_rename_sigma f hd⟩, ?_⟩
  ext P
  simp only [Set.mem_preimage, mem_multiprojZeroLocus_iff, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h p hp v hv ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [MvPolynomial.eval_rename]; exact h p hp (fun j ↦ v (f j)) (fun j ↦ hv (f j))
  · obtain ⟨_, hd⟩ := hShom p hp
    rw [evalMultihomogeneousEqZero_iff_eval_rep hd]
    have h1 := h p hp (fun i ↦ (P i).rep) fun i ↦
      submodule_eq_span_rep (P i) ▸ Submodule.mem_span_singleton_self _
    rwa [MvPolynomial.eval_rename] at h1

/-- On a single factor `Unit`, `IsMultiprojClosed` is equivalent to being the projective zero locus
`Projectivization.zeroLocus` of a family of homogeneous polynomials. -/
theorem isMultiprojClosed_unit_iff_exists_zeroLocus {τ : Type*} [Fintype τ]
    {Z : Set (ℙ K (τ → K))} :
    IsMultiprojClosed (κ := fun _ : Unit ↦ τ) {P : Unit → ℙ K (τ → K) | P () ∈ Z} ↔
      ∃ (S : Set (MvPolynomial τ K)),
        (∀ p ∈ S, ∃ d, p.IsHomogeneous d) ∧ Z = zeroLocus (fun p : S ↦ p.val) := by
  let e : (Σ _ : Unit, τ) ≃ τ := Equiv.uniqueSigma (fun _ : Unit ↦ τ)
  have hhom : ∀ (p : MvPolynomial (Σ _ : Unit, τ) K) (d : ℕ),
      p.IsMultihomogeneous (fun _ ↦ d) ↔ (MvPolynomial.rename e p).IsHomogeneous d := fun p d ↦ by
    rw [MvPolynomial.isMultihomogeneous_iff]
    refine ⟨fun hp m hm ↦ ?_, fun hp m hm _ ↦ ?_⟩
    · obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero e p m hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa [Finsupp.mapDomain_equiv_apply, e] using hp u hu ()
    · have hw := hp (by rwa [MvPolynomial.coeff_rename_mapDomain e e.injective])
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
      simpa [Finsupp.mapDomain_equiv_apply, e] using hw
  constructor
  · rintro ⟨S, hShom, hZeq⟩
    refine ⟨MvPolynomial.rename e '' S, fun _ ⟨p, hp, hq⟩ ↦
      let ⟨d, hd⟩ := hShom p hp; ⟨d (), hq ▸ (hhom p (d ())).mp (by convert hd)⟩, ?_⟩
    ext q
    have hqmem : (fun _ : Unit ↦ q) ∈ {P : Unit → ℙ K (τ → K) | P () ∈ Z} ↔ q ∈ Z := Iff.rfl
    rw [← hqmem, hZeq, mem_multiprojZeroLocus_iff]
    simp only [mem_zeroLocus_iff, Subtype.forall, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun h p hp v hv ↦ by
        rw [MvPolynomial.eval_rename]; exact h p hp (fun _ ↦ v) (fun _ ↦ hv),
      fun h p hp v hv ↦ by
        have h1 := h p hp (v ()) (hv ()); rw [MvPolynomial.eval_rename] at h1
        exact (congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun ⟨⟨⟩, _⟩ ↦ rfl)).trans h1⟩
  · rintro ⟨S, hShom, rfl⟩
    refine ⟨MvPolynomial.rename e.symm '' S, fun _ ⟨p, hp, hq⟩ ↦
      let ⟨d, hd⟩ := hShom p hp
      ⟨fun _ ↦ d, hq ▸ (hhom _ d).mpr (by simpa [MvPolynomial.rename_rename] using hd)⟩, ?_⟩
    ext P
    simp only [Set.mem_ofPred_eq, mem_zeroLocus_iff, Subtype.forall, mem_multiprojZeroLocus_iff,
      Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h p hp v hv ↦ by rw [MvPolynomial.eval_rename]; exact h p hp (v ()) (hv ()),
      fun h p hp v hv ↦ by
        have h1 := h p hp (fun _ ↦ v) (fun _ ↦ hv); rw [MvPolynomial.eval_rename] at h1
        exact (congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun _ ↦ rfl)).symm.trans h1⟩

end MultiprojClosed

/-! ### Part 2: Main theorem of elimination theory for multiprojective varieties -/

section MultiprojectiveElimination

universe v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization

private noncomputable def sigmaOptionEquiv {ι : Type*} {τ : Type v} {κ : ι → Type v} :
    (Σ o : Option ι, Option.elim o τ κ) ≃ τ ⊕ (Σ i : ι, κ i) where
  toFun | ⟨none, t⟩ => Sum.inl t | ⟨some i, j⟩ => Sum.inr ⟨i, j⟩
  invFun | Sum.inl t => ⟨none, t⟩ | Sum.inr ⟨i, j⟩ => ⟨some i, j⟩
  left_inv x := by rcases x with ⟨_ | i, j⟩ <;> rfl
  right_inv y := by rcases y with t | ⟨i, j⟩ <;> rfl

private noncomputable def optionIterAlgEquiv (K : Type*) [CommRing K] (ι : Type*) (τ : Type v)
    (κ : ι → Type v) :
    MvPolynomial (Σ o : Option ι, Option.elim o τ κ) K ≃ₐ[K]
      MvPolynomial τ (MvPolynomial (Σ i : ι, κ i) K) :=
  (MvPolynomial.renameEquiv K sigmaOptionEquiv).trans (MvPolynomial.sumAlgEquiv K τ (Σ i : ι, κ i))

private lemma optionIterAlgEquiv_X_none {K : Type*} [CommRing K] {ι : Type*} {τ : Type v}
    {κ : ι → Type v} (t : τ) :
    optionIterAlgEquiv K ι τ κ (MvPolynomial.X ⟨none, t⟩) = MvPolynomial.X t := by
  simp [optionIterAlgEquiv, sigmaOptionEquiv]

private lemma optionIterAlgEquiv_X_some {K : Type*} [CommRing K] {ι : Type*} {τ : Type v}
    {κ : ι → Type v} (i : ι) (j : κ i) :
    optionIterAlgEquiv K ι τ κ (MvPolynomial.X ⟨some i, j⟩) =
      MvPolynomial.C (MvPolynomial.X ⟨i, j⟩) := by
  simp [optionIterAlgEquiv, sigmaOptionEquiv]

/-- `Fintype` instance for `Option.elim o τ κ` given `[Fintype τ]` and `[∀ i, Fintype (κ i)]`. -/
instance instFintypeOptionElim {ι : Type*} {τ : Type v} [Fintype τ]
    {κ : ι → Type v} [∀ i, Fintype (κ i)] : ∀ o : Option ι, Fintype (Option.elim o τ κ)
  | none => inferInstanceAs (Fintype τ)
  | some i => inferInstanceAs (Fintype (κ i))

private lemma isHomogeneous_optionIterAlgEquiv {K : Type*} [CommRing K] {ι : Type*} [Finite ι]
    {τ : Type v} [Fintype τ] {κ : ι → Type v} [∀ i, Fintype (κ i)]
    {d : Option ι → ℕ} {p : MvPolynomial (Σ o : Option ι, Option.elim o τ κ) K}
    (hp : p.IsMultihomogeneous (κ := fun o ↦ Option.elim o τ κ) d) :
    (optionIterAlgEquiv K ι τ κ p).IsHomogeneous (d none) := by
  classical
  have := Fintype.ofFinite ι
  let φ := optionIterAlgEquiv K ι τ κ
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
    Fintype.prod_sigma, Fintype.prod_option]
  have hC : φ (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (MvPolynomial.C (p.coeff m)) := by
    simp [φ, optionIterAlgEquiv]
  have hnone : (∏ t : Option.elim none τ κ, φ (MvPolynomial.X ⟨none, t⟩ ^ m ⟨none, t⟩)) =
      ∏ t : τ, (MvPolynomial.X t : MvPolynomial τ (MvPolynomial (Σ i, κ i) K)) ^ m ⟨none, t⟩ :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [map_pow]; exact congrArg (· ^ m ⟨none, t⟩) (optionIterAlgEquiv_X_none t)
  have hsome :
      (∏ i : ι, ∏ j : Option.elim (some i) τ κ, φ (MvPolynomial.X ⟨some i, j⟩ ^ m ⟨some i, j⟩)) =
        MvPolynomial.C
          (∏ i : ι, ∏ j : κ i, MvPolynomial.X (⟨i, j⟩ : Σ i, κ i) ^ m ⟨some i, j⟩) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_pow]; exact congrArg (· ^ m ⟨some i, j⟩) (optionIterAlgEquiv_X_some i j)
  rw [hC, hnone, hsome, ← mul_assoc, mul_comm (MvPolynomial.C _), mul_assoc]
  have hleft : (∏ t : τ, (MvPolynomial.X t : MvPolynomial τ (MvPolynomial (Σ i, κ i) K)) ^
      m ⟨none, t⟩).IsHomogeneous (d none) := by
    have hdeg : ∑ t : τ, m ⟨none, t⟩ = d none := hp m hm none
    rw [← hdeg]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun t : τ ↦ (MvPolynomial.X t : MvPolynomial τ (MvPolynomial (Σ i, κ i) K)) ^ m ⟨none, t⟩)
      (fun t ↦ m ⟨none, t⟩)
      (fun t _ ↦ by simpa using (MvPolynomial.isHomogeneous_X _ t).pow (m ⟨none, t⟩))
  have hright : (MvPolynomial.C (MvPolynomial.C (p.coeff m)) *
      (MvPolynomial.C (∏ i : ι, ∏ j : κ i, MvPolynomial.X (⟨i, j⟩ : Σ i, κ i) ^ m ⟨some i, j⟩) :
        MvPolynomial τ (MvPolynomial (Σ i, κ i) K))).IsHomogeneous 0 := by
    simpa only [add_zero] using
      (MvPolynomial.isHomogeneous_C τ _).mul (MvPolynomial.isHomogeneous_C τ _)
  simpa only [add_zero] using hleft.mul hright

private lemma eval_map_eval_optionIterAlgEquiv {K : Type*} [CommRing K] {ι : Type*}
    {τ : Type v} {κ : ι → Type v} (u : τ → K) (w : (Σ i : ι, κ i) → K)
    (p : MvPolynomial (Σ o : Option ι, Option.elim o τ κ) K) :
    MvPolynomial.eval u (MvPolynomial.map (MvPolynomial.eval w) (optionIterAlgEquiv K ι τ κ p)) =
      MvPolynomial.eval (fun x ↦ match x with | ⟨none, t⟩ => u t | ⟨some i, j⟩ => w ⟨i, j⟩) p := by
  let lhs : MvPolynomial (Σ o : Option ι, Option.elim o τ κ) K →+* K := (MvPolynomial.eval u).comp
    ((MvPolynomial.map (MvPolynomial.eval w)).comp (optionIterAlgEquiv K ι τ κ).toRingHom)
  let rhs : MvPolynomial (Σ o : Option ι, Option.elim o τ κ) K →+* K := MvPolynomial.eval
    (fun x ↦ match x with | ⟨none, t⟩ => u t | ⟨some i, j⟩ => w ⟨i, j⟩)
  suffices lhs = rhs from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r; simp [lhs, rhs, optionIterAlgEquiv]
  · rintro ⟨_ | i, j⟩
    · dsimp only [Option.elim_none] at j
      rw [show lhs (MvPolynomial.X ⟨none, j⟩) = _ from rfl]
      simp [lhs, rhs, optionIterAlgEquiv_X_none]
    · dsimp only [Option.elim_some] at j
      rw [show lhs (MvPolynomial.X ⟨some i, j⟩) = _ from rfl]
      simp [lhs, rhs, optionIterAlgEquiv_X_some]

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma toSpecZero_base_apply_asIdeal {A : Type*} [CommRing A] {τ : Type*}
    (x : Proj (MvPolynomial.homogeneousSubmodule τ A)) (a : A) :
    algebraMap A (MvPolynomial.homogeneousSubmodule τ A 0) a ∈
        (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule τ A) x).asIdeal ↔
      MvPolynomial.C a ∈ x.asHomogeneousIdeal := by
  let r : MvPolynomial.homogeneousSubmodule τ A 0 := algebraMap A _ a
  rw [← not_iff_not]
  have h2 : r ∉ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule τ A) x).asIdeal ↔
      x ∈ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule τ A) ⁻¹ᵁ PrimeSpectrum.basicOpen r :=
    Iff.rfl
  rw [h2, Proj.toSpecZero_preimage_basicOpen]
  change (r : MvPolynomial τ A) ∉ x.asHomogeneousIdeal ↔ _
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]

private lemma eval_multihomogeneousComponent_eq_zero_of_forall_units {K : Type*} [Field K]
    [Infinite K] {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    {f : MvPolynomial (Σ i, κ i) K} {v : (Σ i, κ i) → K}
    (h : ∀ c : ι → Kˣ, MvPolynomial.eval (fun x ↦ (c x.1 : K) * v x) f = 0) (d : ι →₀ ℕ) :
    MvPolynomial.eval v (MvPolynomial.multihomogeneousComponent d f) = 0 := by
  classical
  have := Fintype.ofFinite ι; have := fun i ↦ Fintype.ofFinite (κ i)
  have hs : (Function.support fun e ↦ MvPolynomial.multihomogeneousComponent e f).Finite :=
    MvPolynomial.weightedHomogeneousComponent_finsupp f
  let P : MvPolynomial ι K := ∑ e ∈ hs.toFinset,
    MvPolynomial.monomial e (MvPolynomial.eval v (MvPolynomial.multihomogeneousComponent e f))
  have hP0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.univ \ {0})
      (fun _ ↦ Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0)) fun t ht ↦ ?_
    let c : ι → Kˣ := fun i ↦ Units.mk0 (t i) (ht i (Set.mem_univ i)).2
    have hev := h c
    rw [← MvPolynomial.sum_multihomogeneousComponent f, finsum_eq_sum _ hs, map_sum] at hev
    rw [map_zero, ← hev]
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [(MvPolynomial.isMultihomogeneous_multihomogeneousComponent e f).eval_mul
      (fun i ↦ (c i : K)) v, mul_comm, Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _)]
    rfl
  by_cases hd : d ∈ hs.toFinset
  · have hc := congrArg (fun q : MvPolynomial ι K ↦ q.coeff d) hP0
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single d (fun b _ hbd ↦ by simp [hbd.symm])
      (fun hnot ↦ (hnot hd).elim)] at hc
    simpa using hc
  · have h0 : MvPolynomial.multihomogeneousComponent d f = 0 :=
      by_contra fun hne ↦ hd (hs.mem_toFinset.mpr hne)
    simp [h0]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Main Theorem of Elimination Theory (single-factor elimination)**: over an algebraically
closed field `K`, eliminating one finite projective factor sends every multiprojective closed
subset of `(o : Option ι) → ℙ K (Option.elim o τ κ → K)` to a multiprojective closed subset of
`(i : ι) → ℙ K (κ i → K)`. In particular this covers fiber `τ = Fin (m + 1)` (`ℙ^m(K)`). -/
theorem isMultiprojClosed_image_comp_some {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Finite ι] {τ : Type v} [Fintype τ] {κ : ι → Type v} [∀ i, Fintype (κ i)]
    {Z : Set ((o : Option ι) → ℙ K (Option.elim o τ κ → K))}
    (hZ : IsMultiprojClosed (κ := fun o ↦ Option.elim o τ κ) Z) :
    IsMultiprojClosed (κ := κ)
      (((fun Q i ↦ Q (some i)) :
        ((o : Option ι) → ℙ K (Option.elim o τ κ → K)) → (i : ι) → ℙ K (κ i → K)) '' Z) := by
  classical
  have := Fintype.ofFinite ι
  let proj : ((o : Option ι) → ℙ K (Option.elim o τ κ → K)) → (i : ι) → ℙ K (κ i → K) :=
    fun Q i ↦ Q (some i)
  change IsMultiprojClosed (κ := κ) (proj '' Z)
  by_cases hτ : Nonempty τ
  · obtain ⟨S, hShom, rfl⟩ := hZ
    let A := MvPolynomial (Σ i : ι, κ i) K
    let B := MvPolynomial τ A
    let 𝒜 := MvPolynomial.homogeneousSubmodule τ A
    let φ := optionIterAlgEquiv K ι τ κ
    have h0int : Algebra.IsIntegral A (𝒜 0) :=
      Algebra.isIntegral_of_surjective fun x ↦ ⟨x.val.coeff 0, Subtype.ext <| by
        rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous τ).mpr
            ((MvPolynomial.mem_homogeneousSubmodule 0 x.val).mp x.property))).symm⟩
    let π := Proj.toSpecCoeff 𝒜
    let V : Set (Proj 𝒜) := ProjectiveSpectrum.zeroLocus 𝒜 (φ '' S)
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (π '' V)).mp
      ((Scheme.Hom.isClosedMap π) V (ProjectiveSpectrum.isClosed_zeroLocus 𝒜 (φ '' S)))
    have hπ_ideal : ∀ x : Proj 𝒜,
        (π x).asIdeal = x.asHomogeneousIdeal.toIdeal.comap MvPolynomial.C := fun x ↦ by
      ext a
      have hf : π x = PrimeSpectrum.comap (algebraMap A (𝒜 0)) (Proj.toSpecZero 𝒜 x) := by
        change (Proj.toSpecCoeff 𝒜) x = _; rw [Proj.toSpecCoeff_def]; rfl
      rw [hf]; exact toSpecZero_base_apply_asIdeal x a
    have hJ_zero : ∀ w : (Σ i : ι, κ i) → K, (∀ f ∈ J, MvPolynomial.eval w f = 0) ↔
        ∃ u : τ → K, u ≠ 0 ∧ ∀ p ∈ S, MvPolynomial.eval (fun x ↦ match x with
          | ⟨none, t⟩ => u t | ⟨some i, j⟩ => w ⟨i, j⟩) p = 0 := by
      intro w
      let p_w : PrimeSpectrum A := ⟨RingHom.ker (MvPolynomial.eval w), RingHom.ker_isPrime _⟩
      have hpw : (∀ f ∈ J, MvPolynomial.eval w f = 0) ↔
          p_w ∈ PrimeSpectrum.zeroLocus (J : Set A) := by
        simp only [PrimeSpectrum.mem_zeroLocus, Set.subset_def, SetLike.mem_coe]; rfl
      rw [hpw, ← hJ]
      let ψ : B →+* MvPolynomial τ K := MvPolynomial.map (MvPolynomial.eval w)
      have hψ_surj : Function.Surjective ψ :=
        MvPolynomial.map_surjective _ (fun k ↦ ⟨MvPolynomial.C k, MvPolynomial.eval_C k⟩)
      let I_w : Ideal (MvPolynomial τ K) := Ideal.span (ψ '' (φ '' S))
      have hex_iff : (∃ u : τ → K, u ≠ 0 ∧ ∀ p ∈ S, MvPolynomial.eval (fun x ↦ match x with
            | ⟨none, t⟩ => u t | ⟨some i, j⟩ => w ⟨i, j⟩) p = 0) ↔
          ∃ u ∈ MvPolynomial.zeroLocus K I_w, u ≠ 0 := by
        simp only [I_w, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MvPolynomial.aeval_eq_eval]
        exact exists_congr fun u ↦
          ⟨fun ⟨hu, h⟩ ↦ ⟨fun p hp ↦ (eval_map_eval_optionIterAlgEquiv u w p).trans (h p hp), hu⟩,
           fun ⟨h, hu⟩ ↦
            ⟨hu, fun p hp ↦ (eval_map_eval_optionIterAlgEquiv u w p).symm.trans (h p hp)⟩⟩
      rw [hex_iff, MvPolynomial.exists_ne_zero_mem_zeroLocus_iff_not_le_radical I_w]
      constructor
      · rintro ⟨x, hxV, hπx⟩ hle
        have hker : RingHom.ker ψ ≤ x.asHomogeneousIdeal.toIdeal := fun b hb ↦ by
          rw [b.as_sum]; refine x.asHomogeneousIdeal.toIdeal.sum_mem fun m _ ↦ ?_
          have hcm : MvPolynomial.eval w (b.coeff m) = 0 := by
            have h0 := congrArg (fun q : MvPolynomial τ K ↦ q.coeff m) hb
            rwa [MvPolynomial.coeff_map] at h0
          have hCmem : MvPolynomial.C (b.coeff m) ∈ x.asHomogeneousIdeal := by
            have h1 : b.coeff m ∈ (π x).asIdeal := by rw [hπx]; exact hcm
            rw [hπ_ideal x] at h1; exact h1
          rw [MvPolynomial.monomial_eq]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ hCmem
        refine x.not_irrelevant_le ?_
        rw [← toIdeal_le_toIdeal_iff, MvPolynomial.toIdeal_irrelevant_homogeneousSubmodule,
          MvPolynomial.idealOfVars, Ideal.span_le, Set.range_subset_iff]
        intro t
        obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hle (Ideal.subset_span ⟨t, rfl⟩))
        have hmap_span : I_w = (Ideal.span (φ '' S)).map ψ := by rw [Ideal.map_span]
        rw [hmap_span] at hn
        have hcomap : (MvPolynomial.X t : B) ^ n ∈ ((Ideal.span (φ '' S)).map ψ).comap ψ := by
          rw [Ideal.mem_comap, map_pow,
            show ψ (MvPolynomial.X t) = MvPolynomial.X t from MvPolynomial.map_X _ t]
          exact hn
        rw [Ideal.comap_map_of_surjective ψ hψ_surj] at hcomap
        exact x.isPrime.mem_of_pow_mem n ((sup_le (Ideal.span_le.mpr hxV) hker) hcomap)
      · intro hnotle
        have hIw_hom : I_w.IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K) :=
          Ideal.homogeneous_span _ _ fun _ ⟨_, ⟨p, hp, rfl⟩, hq⟩ ↦
            let ⟨d, hd⟩ := hShom p hp; ⟨d none, hq ▸ (isHomogeneous_optionIterAlgEquiv hd).map _⟩
        rw [Ideal.IsHomogeneous.radical_eq hIw_hom] at hnotle
        have hexQ : ∃ Q : Ideal (MvPolynomial τ K),
            Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K) ∧ I_w ≤ Q ∧ Q.IsPrime ∧
              ¬ MvPolynomial.idealOfVars τ K ≤ Q := by
          by_contra! hall; exact hnotle (le_sInf fun Q ⟨h1, h2, h3⟩ ↦ hall Q h1 h2 h3)
        obtain ⟨Q, hQhom, hIQ, hQp, hQirr⟩ := hexQ
        have hPB_hom : (Q.comap ψ).IsHomogeneous 𝒜 := fun n b hb ↦ by
          change ψ (GradedRing.proj 𝒜 n b) ∈ Q
          have hproj : GradedRing.proj 𝒜 n b = MvPolynomial.homogeneousComponent n b :=
            MvPolynomial.decomposition.decompose'_apply b n
          have hmap : ψ (MvPolynomial.homogeneousComponent n b) =
              MvPolynomial.homogeneousComponent n (ψ b) := by
            ext m
            change (MvPolynomial.map (MvPolynomial.eval w) _).coeff m =
              (MvPolynomial.homogeneousComponent n
                (MvPolynomial.map (MvPolynomial.eval w) b)).coeff m
            rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent,
              MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
            split_ifs <;> simp
          rw [hproj, hmap]; exact MvPolynomial.homogeneousComponent_mem_of_mem hQhom hb n
        have hPB_irr : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⟨Q.comap ψ, hPB_hom⟩ := fun hle ↦
          hQirr <| by
            rw [MvPolynomial.idealOfVars, Ideal.span_le, Set.range_subset_iff]; intro t
            have ht : (MvPolynomial.X t : B) ∈ Q.comap ψ := hle <| by
              rw [← HomogeneousIdeal.mem_iff, MvPolynomial.toIdeal_irrelevant_homogeneousSubmodule]
              exact Ideal.subset_span ⟨t, rfl⟩
            exact (MvPolynomial.map_X (MvPolynomial.eval w) t) ▸ ht
        let x : Proj 𝒜 := ⟨⟨Q.comap ψ, hPB_hom⟩, hQp.comap ψ, hPB_irr⟩
        refine ⟨x, fun b hb ↦ hIQ (Ideal.subset_span ⟨b, hb, rfl⟩), PrimeSpectrum.ext <| by
          rw [hπ_ideal x]; ext a
          have hmem : a ∈ x.asHomogeneousIdeal.toIdeal.comap MvPolynomial.C ↔
              MvPolynomial.C (MvPolynomial.eval w a) ∈ Q := by
            change ψ (MvPolynomial.C a) ∈ Q ↔ _; rw [MvPolynomial.map_C]
          rw [hmem]
          change MvPolynomial.C (MvPolynomial.eval w a) ∈ Q ↔ MvPolynomial.eval w a = 0
          exact ⟨fun hCa ↦ by_contra fun hne ↦ hQp.ne_top
            (Ideal.eq_top_of_isUnit_mem Q hCa ((Ne.isUnit hne).map MvPolynomial.C)),
            fun h0 ↦ by simp [h0]⟩⟩
    let S' : Set A := {q | ∃ f ∈ J, ∃ d : ι →₀ ℕ, q = MvPolynomial.multihomogeneousComponent d f}
    refine ⟨S', fun _ ⟨f, _, d, hq⟩ ↦
      ⟨d, hq ▸ MvPolynomial.isMultihomogeneous_multihomogeneousComponent d f⟩, ?_⟩
    ext P; simp only [Set.mem_image, mem_multiprojZeroLocus_iff]
    constructor
    · rintro ⟨Q, hQS, rfl⟩ _ ⟨f, hfJ, d, rfl⟩
      rw [evalMultihomogeneousEqZero_iff_eval_rep (κ := κ)
        (MvPolynomial.isMultihomogeneous_multihomogeneousComponent d f)]
      refine eval_multihomogeneousComponent_eq_zero_of_forall_units (fun c ↦
        (hJ_zero _).mpr ⟨(Q none).rep, (Q none).rep_ne_zero, fun p hp ↦ ?_⟩ f hfJ) d
      obtain ⟨dp, hdp⟩ := hShom p hp
      let cOpt : Option ι → K := fun | none => 1 | some i => (c i : K)
      have hmul := hdp.eval_mul cOpt (fun x ↦ (Q x.1).rep x.2)
      rw [(evalMultihomogeneousEqZero_iff_eval_rep hdp Q).mp (hQS p hp), mul_zero] at hmul
      refine (congrArg (fun g ↦ MvPolynomial.eval g p) ?_).trans hmul
      funext x; rcases x with ⟨_ | i, j⟩
      · simp [cOpt]
      · rfl
    · intro hPS
      have hwJ : ∀ f ∈ J, MvPolynomial.eval (fun x : Σ i, κ i ↦ (P x.1).rep x.2) f = 0 := by
        intro f hfJ
        have hfin : (Function.support fun d : ι →₀ ℕ ↦
            MvPolynomial.multihomogeneousComponent d f).Finite :=
          MvPolynomial.weightedHomogeneousComponent_finsupp f
        rw [← MvPolynomial.sum_multihomogeneousComponent f, finsum_eq_sum _ hfin, map_sum]
        exact Finset.sum_eq_zero fun d _ ↦ (evalMultihomogeneousEqZero_iff_eval_rep (κ := κ)
          (MvPolynomial.isMultihomogeneous_multihomogeneousComponent d f) P).mp
          (hPS _ ⟨f, hfJ, d, rfl⟩)
      obtain ⟨u, hu0, huS⟩ := (hJ_zero _).mp hwJ
      let v : (o : Option ι) → Option.elim o τ κ → K | none => u | some i => (P i).rep
      have hv : ∀ o, v o ≠ 0 | none => hu0 | some i => (P i).rep_ne_zero
      refine ⟨fun o ↦ mk K (v o) (hv o), fun p hp ↦ ?_, funext fun i ↦ (P i).mk_rep⟩
      obtain ⟨_, hdp⟩ := hShom p hp
      rw [evalMultihomogeneousEqZero_mk_iff hdp]
      refine (congrArg (fun g ↦ MvPolynomial.eval g p) ?_).trans (huS p hp)
      funext x; rcases x with ⟨_ | i, _⟩ <;> rfl
  · rw [not_nonempty_iff] at hτ
    have hZempty : Z = ∅ := Set.eq_empty_of_forall_notMem fun Q _ ↦ by
      have : IsEmpty (ℙ K (Option.elim none τ κ → K)) := by
        change IsEmpty (ℙ K (τ → K)); infer_instance
      exact isEmptyElim (Q none)
    rw [hZempty, Set.image_empty]; exact isMultiprojClosed_empty

private lemma isMultiprojClosed_image_equiv {K : Type*} [Field K]
    {α β : Type*} [Finite α] {κ : α → Type*} [∀ a, Fintype (κ a)]
    {κ' : β → Type*} [∀ b, Fintype (κ' b)]
    (e : β ≃ α) (hκ : ∀ b, κ' b ≃ κ (e b))
    {W : Set ((a : α) → ℙ K (κ a → K))} (hW : IsMultiprojClosed W) :
    IsMultiprojClosed (κ := κ')
      ((fun P b ↦ Projectivization.map (LinearEquiv.funCongrLeft K K (hκ b)).toLinearMap
        (LinearEquiv.funCongrLeft K K (hκ b)).injective (P (e b))) '' W) := by
  classical
  have : Finite β := Finite.of_equiv α e.symm
  obtain ⟨S, hShom, rfl⟩ := hW
  let σe : (Σ b : β, κ' b) ≃ (Σ a : α, κ a) :=
    (Equiv.sigmaCongrRight hκ).trans (Equiv.sigmaCongrLeft e)
  have hhom : ∀ {p : MvPolynomial (Σ a : α, κ a) K} {d : α → ℕ}, p.IsMultihomogeneous d →
      (MvPolynomial.rename σe.symm p).IsMultihomogeneous (κ := κ') (d ∘ e) :=
    fun {p d} hd m hm b ↦ by
      have hne : (MvPolynomial.rename σe.symm p).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
      let n : (Σ a : α, κ a) →₀ ℕ := Finsupp.mapDomain σe m
      have hm_eq : m = Finsupp.mapDomain σe.symm n := by
        dsimp only [n]; rw [← Finsupp.mapDomain_comp]
        change m = Finsupp.mapDomain (fun x ↦ σe.symm (σe x)) m; simp
      have hn : n ∈ p.support := by
        rw [hm_eq, MvPolynomial.coeff_rename_mapDomain _ σe.symm.injective] at hne
        exact Finsupp.mem_support_iff.mpr hne
      have hsum : ∑ j : κ' b, m ⟨b, j⟩ = ∑ j : κ (e b), n ⟨e b, j⟩ :=
        Fintype.sum_equiv (hκ b) _ _ fun j ↦ by
          rw [show (⟨e b, hκ b j⟩ : Σ a, κ a) = σe ⟨b, j⟩ from rfl]
          simp [n, ← Finsupp.equivMapDomain_eq_mapDomain]
      exact hsum.trans (hd n hn (e b))
  let emb : ∀ b, (κ (e b) → K) ≃ₗ[K] (κ' b → K) := fun b ↦ LinearEquiv.funCongrLeft K K (hκ b)
  let mapP : ((a : α) → ℙ K (κ a → K)) → ((b : β) → ℙ K (κ' b → K)) :=
    fun P b ↦ Projectivization.map (emb b).toLinearMap (emb b).injective (P (e b))
  have hmk_eq : ∀ P : (a : α) → ℙ K (κ a → K),
      mapP P = fun b ↦ mk K (fun j : κ' b ↦ (P (e b)).rep (hκ b j))
        (fun h0 ↦ (P (e b)).rep_ne_zero (funext fun k ↦ by
          simpa using congrFun h0 ((hκ b).symm k))) := by
    intro P; funext b
    conv_lhs => dsimp only [mapP]; rw [← (P (e b)).mk_rep, map_mk]
    rfl
  have hev_eq : ∀ P : (a : α) → ℙ K (κ a → K),
      ((fun x : Σ b : β, κ' b ↦ (P (e x.1)).rep (hκ x.1 x.2)) ∘ σe.symm) =
        fun x : Σ a : α, κ a ↦ (P x.1).rep x.2 := fun P ↦ funext fun x ↦ by
    have haux : ∀ y : Σ b : β, κ' b, σe.symm x = y →
        (P (e y.1)).rep (hκ y.1 y.2) = (P x.1).rep x.2 := fun ⟨b, j⟩ hσ ↦ by
      have hx : x = ⟨e b, hκ b j⟩ := by have := congrArg σe hσ; rwa [σe.apply_symm_apply] at this
      subst hx; rfl
    exact haux (σe.symm x) rfl
  change IsMultiprojClosed (κ := κ') (mapP '' multiprojZeroLocus S)
  refine ⟨MvPolynomial.rename σe.symm '' S, fun _ ⟨p, hp, hq⟩ ↦
    let ⟨d, hd⟩ := hShom p hp; ⟨d ∘ e, hq ▸ hhom hd⟩, ?_⟩
  ext Q; simp only [Set.mem_image, mem_multiprojZeroLocus_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨P, hPS, rfl⟩ p hp; obtain ⟨_, hd⟩ := hShom p hp
    rw [hmk_eq P, evalMultihomogeneousEqZero_mk_iff (hhom hd), MvPolynomial.eval_rename, hev_eq P]
    exact (evalMultihomogeneousEqZero_iff_eval_rep hd P).mp (hPS p hp)
  · intro hQ
    let invEquiv : ∀ a, κ a ≃ κ' (e.symm a) := fun a ↦
      (Equiv.cast (congrArg κ (e.apply_symm_apply a).symm)).trans (hκ (e.symm a)).symm
    let invMap : ∀ a, (κ' (e.symm a) → K) ≃ₗ[K] (κ a → K) := fun a ↦
      LinearEquiv.funCongrLeft K K (invEquiv a)
    let P : (a : α) → ℙ K (κ a → K) :=
      fun a ↦ Projectivization.map (invMap a).toLinearMap (invMap a).injective (Q (e.symm a))
    have hmapP : mapP P = Q := funext fun b ↦ by
      dsimp only [mapP, P]
      conv_lhs => rw [← (Q (e.symm (e b))).mk_rep, map_mk, map_mk]
      conv_rhs => rw [← (Q b).mk_rep]
      have hcomp : ∀ (b' : β) (hb' : b' = b) (h1 : e b' = e b), (fun j : κ' b ↦
          (Q b').rep ((hκ b').symm (Equiv.cast (congrArg κ h1.symm) (hκ b j)))) = (Q b).rep := by
        rintro _ rfl _; funext j; simp
      exact (mk_eq_mk_iff K _ _ _ _).mpr ⟨1, by
        rw [one_smul]; exact (hcomp _ (e.symm_apply_apply b) (e.apply_symm_apply (e b))).symm⟩
    refine ⟨P, fun p hp ↦ ?_, hmapP⟩
    obtain ⟨_, hd⟩ := hShom p hp
    have hQp := hQ p hp
    rw [← hmapP, hmk_eq P, evalMultihomogeneousEqZero_mk_iff (hhom hd), MvPolynomial.eval_rename,
      hev_eq P] at hQp
    exact (evalMultihomogeneousEqZero_iff_eval_rep hd P).mpr hQp

/-- **Main Theorem of Elimination Theory (projection onto any subset of factors)**: over an
algebraically closed field `K`, for any finite factor set `ι` and injection `e : ι' ↪ ι`,
projecting a multiprojective closed set onto the `ι'`-factors gives a multiprojective closed set. -/
theorem isMultiprojClosed_image_comp_emb {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Finite ι] {κ : ι → Type v} [∀ i, Fintype (κ i)]
    {ι' : Type*} (e : ι' ↪ ι) {Z : Set ((i : ι) → ℙ K (κ i → K))} (hZ : IsMultiprojClosed Z) :
    IsMultiprojClosed (κ := fun j ↦ κ (e j)) ((fun P j ↦ P (e j)) '' Z) := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofInjective e e.injective
  suffices h : ∀ n : ℕ, ∀ {α : Type _} [Fintype α] {γ : α → Type v} [∀ a, Fintype (γ a)]
      {β : Type _} [Fintype β] (f : β ↪ α) (W : Set ((a : α) → ℙ K (γ a → K))),
      IsMultiprojClosed W → Fintype.card α - Fintype.card β = n →
      IsMultiprojClosed (κ := fun b ↦ γ (f b)) ((fun P b ↦ P (f b)) '' W) from
    h (Fintype.card ι - Fintype.card ι') e Z hZ rfl
  have hmap_refl : ∀ {τ : Type v} (q : ℙ K (τ → K)),
      Projectivization.map (LinearEquiv.funCongrLeft K K (Equiv.refl τ)).toLinearMap
        (LinearEquiv.funCongrLeft K K (Equiv.refl τ)).injective q = q := fun q ↦ by
    conv_lhs => rw [← q.mk_rep, map_mk]; exact q.mk_rep
  intro n; induction n with
  | zero =>
    intro α _ γ _ β _ f W hW hcard
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, le_antisymm (Fintype.card_le_of_injective f f.injective)
        (Nat.sub_eq_zero_iff_le.mp hcard)⟩
    have hres : IsMultiprojClosed (κ := fun b ↦ γ (f b))
        ((fun P b ↦ Projectivization.map
          (LinearEquiv.funCongrLeft K K (Equiv.refl (γ (f b)))).toLinearMap
          (LinearEquiv.funCongrLeft K K (Equiv.refl (γ (f b)))).injective (P (f b))) '' W) :=
      isMultiprojClosed_image_equiv (Equiv.ofBijective f hbij) (fun _ ↦ Equiv.refl _) hW
    have heq_set : (fun P b ↦ P (f b)) '' W =
        (fun P b ↦ Projectivization.map
          (LinearEquiv.funCongrLeft K K (Equiv.refl (γ (f b)))).toLinearMap
          (LinearEquiv.funCongrLeft K K (Equiv.refl (γ (f b)))).injective (P (f b))) '' W := by
      congr 1; funext P b; exact (hmap_refl (P (f b))).symm
    rw [heq_set]; exact hres
  | succ k ih =>
    intro α _ γ _ β _ f W hW hcard
    have hnot_surj : ¬ Function.Surjective f := fun hsurj ↦
      by have := Fintype.card_le_of_surjective f hsurj; omega
    simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
    obtain ⟨a₀, ha₀⟩ := hnot_surj
    let α' := {a : α // a ≠ a₀}
    let eqv : Option α' ≃ α := Equiv.optionSubtypeNe a₀
    let hκ : ∀ o : Option α', Option.elim o (γ a₀) (fun a : α' ↦ γ a.val) ≃ γ (eqv o)
      | none => Equiv.refl _ | some _ => Equiv.refl _
    let f' : β ↪ α' :=
      ⟨fun b ↦ ⟨f b, fun h ↦ ha₀ b h⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩
    have hcard' : Fintype.card α' - Fintype.card β = k := by simp [α']; omega
    have hstep : IsMultiprojClosed (κ := fun b ↦ γ (f b))
        ((fun Q b ↦ Q (f' b)) ''
          (((fun Q a ↦ Q (some a)) :
            ((o : Option α') → ℙ K (Option.elim o (γ a₀) (fun a : α' ↦ γ a.val) → K)) →
              (a : α') → ℙ K (γ a.val → K)) ''
            ((fun P o ↦ Projectivization.map (LinearEquiv.funCongrLeft K K (hκ o)).toLinearMap
              (LinearEquiv.funCongrLeft K K (hκ o)).injective (P (eqv o))) '' W))) :=
      ih f' _ (isMultiprojClosed_image_comp_some (isMultiprojClosed_image_equiv eqv hκ hW)) hcard'
    have heq_img : (fun P b ↦ P (f b)) '' W =
        (fun Q b ↦ Q (f' b)) ''
          (((fun Q a ↦ Q (some a)) :
            ((o : Option α') → ℙ K (Option.elim o (γ a₀) (fun a : α' ↦ γ a.val) → K)) →
              (a : α') → ℙ K (γ a.val → K)) ''
            ((fun P o ↦ Projectivization.map (LinearEquiv.funCongrLeft K K (hκ o)).toLinearMap
              (LinearEquiv.funCongrLeft K K (hκ o)).injective (P (eqv o))) '' W)) := by
      ext R; simp only [Set.mem_image]
      exact ⟨fun ⟨P, hPW, hPR⟩ ↦ ⟨fun a ↦ P a.val,
          ⟨_, ⟨P, hPW, rfl⟩, funext fun a ↦ hmap_refl (P a.val)⟩, hPR⟩,
        fun ⟨_, ⟨_, ⟨P, hPW, rfl⟩, rfl⟩, hPR⟩ ↦
          ⟨P, hPW, hPR ▸ funext fun b ↦ (hmap_refl (P (f b))).symm⟩⟩
    rw [heq_img]; exact hstep

/-- **Main Theorem of Elimination Theory (projection onto a single projective factor)**: over an
algebraically closed field `K`, the image of any multiprojective closed set under evaluation at
`i₀ : ι` is the projective zero locus of a family of homogeneous polynomials. -/
theorem exists_isHomogeneous_zeroLocus_eq_image_eval {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Finite ι] {κ : ι → Type v} [∀ i, Fintype (κ i)]
    (i₀ : ι) {Z : Set ((i : ι) → ℙ K (κ i → K))} (hZ : IsMultiprojClosed Z) :
    ∃ (S : Set (MvPolynomial (κ i₀) K)), (∀ p ∈ S, ∃ d, p.IsHomogeneous d) ∧
      (fun P : (i : ι) → ℙ K (κ i → K) ↦ P i₀) '' Z =
        Projectivization.zeroLocus (fun p : S ↦ p.val) := by
  have h1 : IsMultiprojClosed (κ := fun _ : Unit ↦ κ i₀) ((fun P (_ : Unit) ↦ P i₀) '' Z) :=
    isMultiprojClosed_image_comp_emb ⟨fun _ : Unit ↦ i₀, fun _ _ _ ↦ rfl⟩ hZ
  have h2 : {P : Unit → ℙ K (κ i₀ → K) | P () ∈ (fun P ↦ P i₀) '' Z} =
      (fun P (_ : Unit) ↦ P i₀) '' Z := by
    ext Q; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨P, hPZ, hP⟩ ↦ ⟨P, hPZ, funext fun _ ↦ hP⟩,
      fun ⟨P, hPZ, hP⟩ ↦ ⟨P, hPZ, congrFun hP ()⟩⟩
  exact isMultiprojClosed_unit_iff_exists_zeroLocus.mp (h2.symm ▸ h1)

end MultiprojectiveElimination

/-! ### Part 3: Projective hyperplane intersection and finiteness criterion -/

section HyperplaneIntersection

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Projective hyperplane intersection finiteness criterion**: over an algebraically closed field
`K`, if `zeroLocus p ⊆ affineOpen j` for a homogeneous family
`p : α → MvPolynomial (Fin (n + 1)) K`, then `zeroLocus p` is finite. -/
theorem finite_zeroLocus_of_subset_affineOpen {K α : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {p : α → MvPolynomial (Fin (n + 1)) K} (hp : ∀ a, ∃ d, (p a).IsHomogeneous d)
    {j : Fin (n + 1)} (hsub : zeroLocus p ⊆ affineOpen j) :
    (zeroLocus p).Finite := by
  classical
  let d : α → ℕ := fun a ↦ (hp a).choose
  have hpd : ∀ a, (p a).IsHomogeneous (d a) := fun a ↦ (hp a).choose_spec
  let I : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.span (Set.range p)
  have hI_hom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
    Ideal.homogeneous_span _ _ fun _ ⟨a, ha⟩ ↦ ⟨d a, ha ▸ hpd a⟩
  let J : Ideal (MvPolynomial (Fin (n + 1)) K) := I ⊔ Ideal.span {X j}
  have hJ_zero : MvPolynomial.zeroLocus K J ⊆ {0} := fun v hv ↦ by_contra fun hv0 ↦ by
    have hvne : v ≠ 0 := Set.notMem_singleton_iff.mp hv0
    have hvp : mk K v hvne ∈ zeroLocus p := (mk_mem_zeroLocus_iff hpd v hvne).mpr fun a ↦
      hv (p a) (Ideal.mem_sup_left (Ideal.subset_span ⟨a, rfl⟩))
    exact ((mk_mem_affineOpen_iff j v hvne).mp (hsub hvp)) (by
      simpa using hv (X j) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton (X j)))))
  have hpow := ((MvPolynomial.projective_nullstellensatz_tfae (K := K) J).out 1 4).mp hJ_zero
  let I_aff : Ideal (MvPolynomial (Fin n) K) := I.map (TauCeti.dehomogenize j).toRingHom
  have hred : ∀ r : Fin n, ∃ (m : ℕ) (g : MvPolynomial (Fin n) K),
      0 < m ∧ X r ^ m - g ∈ I_aff ∧ g.totalDegree < m := fun r ↦ by
    obtain ⟨m, hmpos, hmJ⟩ := hpow (j.succAbove r)
    obtain ⟨a, haI, b, hbXj, hab⟩ := Submodule.mem_sup.mp hmJ
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hbXj
    have hcomp := congrArg (homogeneousComponent m) hab
    have hX_hom : (X (j.succAbove r) ^ m : MvPolynomial (Fin (n + 1)) K).IsHomogeneous m := by
      simpa using (isHomogeneous_X K (j.succAbove r)).pow m
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule m _).mpr hX_hom), map_add,
      mul_comm (X j) h, (isHomogeneous_X K j).homogeneousComponent_mul_right h m] at hcomp
    have hhm1 : 1 ≤ m := hmpos
    simp only [hhm1, ↓reduceIte] at hcomp
    have hdehom := congrArg (TauCeti.dehomogenize j) hcomp
    simp only [map_add, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same, mul_one] at hdehom
    let g := TauCeti.dehomogenize j (homogeneousComponent (m - 1) h)
    refine ⟨m, g, hmpos, ?_, ?_⟩
    · rw [show X r ^ m - g = TauCeti.dehomogenize j (homogeneousComponent m a) by
        rw [← hdehom]; ring]
      exact Ideal.mem_map_of_mem _ (homogeneousComponent_mem_of_mem hI_hom haI m)
    · have hg_le : g.totalDegree ≤ (homogeneousComponent (m - 1) h).totalDegree :=
        TauCeti.totalDegree_dehomogenize_le j _
      have hh_le : (homogeneousComponent (m - 1) h).totalDegree ≤ m - 1 :=
        (homogeneousComponent_isHomogeneous (m - 1) h).totalDegree_le
      omega
  let degBound : Fin n → ℕ := fun r ↦ (hred r).choose
  let redPoly : Fin n → MvPolynomial (Fin n) K := fun r ↦ (hred r).choose_spec.choose
  have hred_mem : ∀ r, X r ^ degBound r - redPoly r ∈ I_aff :=
    fun r ↦ (hred r).choose_spec.choose_spec.2.1
  have hred_deg : ∀ r, (redPoly r).totalDegree < degBound r :=
    fun r ↦ (hred r).choose_spec.choose_spec.2.2
  let mkQ := Ideal.Quotient.mkₐ K I_aff
  let B : Set (Fin n →₀ ℕ) := {s | ∀ r, s r < degBound r}
  have hB_fin : B.Finite := by
    let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
    have hsubB : e '' B ⊆ Set.pi Set.univ fun r ↦ Set.Iio (degBound r) := by
      rintro _ ⟨s, hs, rfl⟩ r _; exact hs r
    exact ((Set.Finite.pi fun r ↦ Set.finite_lt_nat (degBound r)).subset hsubB).of_finite_image
      e.injective.injOn
  let S_gen : Set (MvPolynomial (Fin n) K ⧸ I_aff) := (fun s ↦ mkQ (monomial s 1)) '' B
  have hspan_top : Submodule.span K S_gen = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I_aff q
    suffices h : ∀ D : ℕ, ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ D →
        mkQ f ∈ Submodule.span K S_gen from h f.totalDegree f le_rfl
    intro D; induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro f hfD; rw [f.as_sum, map_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [show monomial s (f.coeff s) = f.coeff s • monomial s (1 : K) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hsB : s ∈ B
      · exact Submodule.subset_span ⟨s, hsB, rfl⟩
      · simp only [B, Set.mem_ofPred_eq, not_forall, not_lt] at hsB
        obtain ⟨r, hr⟩ := hsB
        let s' := s - Finsupp.single r (degBound r)
        have hs_eq : s = s' + Finsupp.single r (degBound r) := by
          ext k
          by_cases hk : k = r
          · subst hk; simp [s', Nat.sub_add_cancel hr]
          · simp [s', hk]
        have hmon : (monomial s 1 : MvPolynomial (Fin n) K) = monomial s' 1 * X r ^ degBound r := by
          rw [hs_eq, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
        have hmk : mkQ (X r ^ degBound r) = mkQ (redPoly r) := by
          rw [← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hred_mem r)
        rw [hmon, map_mul, hmk, ← map_mul]
        have hdeg_lt : (monomial s' (1 : K) * redPoly r).totalDegree < D := by
          have h1 : s.degree ≤ D := (le_totalDegree hs).trans hfD
          have h2 : s'.degree + degBound r = s.degree := by
            conv_rhs => rw [hs_eq, map_add, Finsupp.degree_single]
          have h3 : (monomial s' (1 : K) * redPoly r).totalDegree ≤
              (monomial s' (1 : K)).totalDegree + (redPoly r).totalDegree :=
            totalDegree_mul _ _
          have h4 : (monomial s' (1 : K)).totalDegree ≤ s'.degree := totalDegree_monomial_le s' 1
          have h5 := hred_deg r; omega
        exact ih _ hdeg_lt _ le_rfl
  have : FiniteDimensional K (MvPolynomial (Fin n) K ⧸ I_aff) :=
    Module.finite_def.mpr (hspan_top ▸ Submodule.fg_span (hB_fin.image _))
  have himg_sub : (affineChart j) '' (zeroLocus p) ⊆ MvPolynomial.zeroLocus K I_aff := by
    rintro _ ⟨q, hq, rfl⟩ g hg
    have hsp : I_aff = Ideal.span (Set.range fun a ↦ TauCeti.dehomogenize j (p a)) := by
      change Ideal.map (TauCeti.dehomogenize j).toRingHom (Ideal.span (Set.range p)) = _
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [hsp] at hg
    have hker : Ideal.span (Set.range fun a ↦ TauCeti.dehomogenize j (p a)) ≤
        RingHom.ker (eval (affineChart j q)) := by
      rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
      exact (mem_zeroLocus_iff_eval_affineChart hpd (hsub hq)).mp hq a
    exact hker hg
  exact ((MvPolynomial.finite_zeroLocus_of_finiteDimensional I_aff).subset himg_sub).of_finite_image
    ((affineChart j).injOn.mono (by simpa only [affineChart_source] using hsub))

/-- Contrapositive of `finite_zeroLocus_of_subset_affineOpen`: over an algebraically closed field
`K`, every infinite projective zero locus intersects every coordinate hyperplane `q.rep j = 0`. -/
theorem exists_mem_zeroLocus_rep_eq_zero_of_infinite {K α : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {p : α → MvPolynomial (Fin (n + 1)) K} (hp : ∀ a, ∃ d, (p a).IsHomogeneous d)
    (hinf : (zeroLocus p).Infinite) (j : Fin (n + 1)) :
    ∃ q ∈ zeroLocus p, q.rep j = 0 := by
  by_contra! hall
  exact hinf (finite_zeroLocus_of_subset_affineOpen hp fun q hq ↦
    (mem_affineOpen_iff j q).mpr (hall q hq))

/-- **Hyperplane intersection criterion (general linear hyperplane)**: over an algebraically closed
field `K`, every infinite projective zero locus intersects every hyperplane `∑ i, c i * X i = 0`
for `c ≠ 0`. -/
theorem exists_mem_zeroLocus_eval_linear_eq_zero_of_infinite {K α : Type*} [Field K]
    [IsAlgClosed K] {n : ℕ} {p : α → MvPolynomial (Fin (n + 1)) K}
    (hp : ∀ a, ∃ d, (p a).IsHomogeneous d) (hinf : (zeroLocus p).Infinite)
    {c : Fin (n + 1) → K} (hc : c ≠ 0) :
    ∃ q ∈ zeroLocus p, ∑ i, c i * q.rep i = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hc
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun v r ↦ if r = j then ∑ s, c s * v s else v r
      invFun := fun w r ↦
        if r = j then (c j)⁻¹ * (w j - ∑ s ∈ Finset.univ.erase j, c s * w s) else w r
      map_add' := fun u v ↦ funext fun r ↦ by
        by_cases hr : r = j <;> simp [hr, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ funext fun r ↦ by
        by_cases hr : r = j
        · simp only [hr, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hr]
      left_inv := fun v ↦ funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hrest : ∑ s ∈ Finset.univ.erase r,
              c s * (if s = r then c r * v r + ∑ t ∈ Finset.univ.erase r, c t * v t else v s) =
              ∑ s ∈ Finset.univ.erase r, c s * v s :=
            Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1]
          rw [hrest, add_sub_cancel_right]; field_simp [hj]
        · simp [hr]
      right_inv := fun w ↦ funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]; simp only [↓reduceIte]
          have hrest : ∑ s ∈ Finset.univ.erase r,
              c s * (if s = r then (c r)⁻¹ * (w r - ∑ t ∈ Finset.univ.erase r, c t * w t)
                else w s) =
              ∑ s ∈ Finset.univ.erase r, c s * w s :=
            Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1]
          rw [hrest]; field_simp [hj]; ring
        · simp [hr] }
  let q_fam : α → MvPolynomial (Fin (n + 1)) K :=
    fun a ↦ aeval (LinearMap.toMatrix' e.symm.toLinearMap).toMvPolynomial (p a)
  have hq_hom : ∀ a, ∃ d, (q_fam a).IsHomogeneous d := fun a ↦ by
    obtain ⟨d, hd⟩ := hp a
    refine ⟨d, ?_⟩
    have hlin : ∀ k, ((LinearMap.toMatrix' e.symm.toLinearMap).toMvPolynomial k).IsHomogeneous 1 :=
      fun k ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦ by
        rw [← C_mul_X_eq_monomial]; simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K l)
    change (aeval (LinearMap.toMatrix' e.symm.toLinearMap).toMvPolynomial (p a)).IsHomogeneous d
    rw [MvPolynomial.aeval_def]
    simpa using hd.eval₂ (algebraMap K (MvPolynomial (Fin (n + 1)) K)) _
      (fun r ↦ by simpa [MvPolynomial.algebraMap_eq] using isHomogeneous_C (Fin (n + 1)) r) hlin
  have hpre : Projectivization.map e.symm.toLinearMap e.symm.injective ⁻¹' zeroLocus p =
      zeroLocus q_fam := preimage_map_zeroLocus e.symm.toLinearMap e.symm.injective p
  have hq_inf : (zeroLocus q_fam).Infinite := by
    rw [← hpre]
    have himg : (Projectivization.map e.toLinearMap e.injective) '' zeroLocus p ⊆
        Projectivization.map e.symm.toLinearMap e.symm.injective ⁻¹' zeroLocus p := by
      rintro _ ⟨q, hq, rfl⟩; simp only [Set.mem_preimage]
      have hinv : Projectivization.map e.symm.toLinearMap e.symm.injective
          (Projectivization.map e.toLinearMap e.injective q) = q := by
        conv_lhs => rw [← q.mk_rep, map_mk, map_mk]; simp
      rwa [hinv]
    exact (hinf.image (Projectivization.map_injective e.toLinearMap e.injective).injOn).mono himg
  obtain ⟨y, hyZ, hyj⟩ := exists_mem_zeroLocus_rep_eq_zero_of_infinite hq_hom hq_inf j
  let q := Projectivization.map e.symm.toLinearMap e.symm.injective y
  have hqZ : q ∈ zeroLocus p := by
    change y ∈ Projectivization.map e.symm.toLinearMap e.symm.injective ⁻¹' zeroLocus p
    rwa [hpre]
  refine ⟨q, hqZ, ?_⟩
  have hmkq : q = mk K (e.symm.toLinearMap y.rep) (by simp [y.rep_ne_zero]) := by
    dsimp only [q]; conv_lhs => rw [← y.mk_rep, map_mk]
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (e.symm.toLinearMap y.rep) (by simp [y.rep_ne_zero])
  rw [← hmkq] at hu
  have hsum : ∑ i, c i * q.rep i = (u : K) * (e (e.symm y.rep)) j := by
    rw [← hu, show (e (e.symm y.rep)) j = ∑ i, c i * (e.symm y.rep) i by simp [e], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Units.smul_def, smul_eq_mul]; ring
  rw [hsum, e.apply_symm_apply, hyj, mul_zero]

end HyperplaneIntersection

end Projectivization

/-! ### Part 4: Algebraicity of zero-dimensional affine and projective points -/

section ZeroDimensionalAlgebraic

open MvPolynomial

/-- **Algebraicity of zero-dimensional affine points**: over a field extension `K / F` with `K`
algebraically closed and finite `σ`, if every `p ∈ S` has `F`-algebraic coefficients and the
common affine zero locus is finite, then every coordinate of every common zero is algebraic over
`F`. -/
theorem MvPolynomial.isAlgebraic_of_finite_zeroLocus {F K σ : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed K] [Finite σ] {S : Set (MvPolynomial σ K)}
    (hS : ∀ p ∈ S, ∀ m, IsAlgebraic F (p.coeff m))
    (hfin : {x : σ → K | ∀ p ∈ S, eval x p = 0}.Finite)
    {x : σ → K} (hx : ∀ p ∈ S, eval x p = 0) (i : σ) :
    IsAlgebraic F (x i) := by
  classical
  have := Fintype.ofFinite σ
  let E := algebraicClosure F K
  have hE_closed : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  let ιE : E →+* K := (algebraicClosure F K).val
  let liftPoly : ∀ p ∈ S, MvPolynomial σ E := fun p hp ↦
    ∑ m ∈ p.support, monomial m ⟨p.coeff m, mem_algebraicClosure_iff.mpr (hS p hp m)⟩
  have hmap_lift : ∀ p (hp : p ∈ S), MvPolynomial.map ιE (liftPoly p hp) = p := fun p hp ↦ by
    ext m; simp only [liftPoly, map_sum, MvPolynomial.map_monomial, coeff_sum, coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h hm).elim)]; simp [ιE]
    · rw [Finset.sum_eq_zero fun _ hb ↦ by simp [show m ≠ _ from fun h ↦ hm (h.symm ▸ hb)]]
      exact (notMem_support_iff.mp hm).symm
  let I_E : Ideal (MvPolynomial σ E) := Ideal.span {q | ∃ p, ∃ hp : p ∈ S, q = liftPoly p hp}
  have hE_fin : (MvPolynomial.zeroLocus E I_E).Finite := by
    have hinj : Function.Injective (fun y : σ → E ↦ (ιE ∘ y : σ → K)) := by
      intro y₁ y₂ h; funext s; exact Subtype.val_injective (congrFun h s)
    have hsub : (fun y : σ → E ↦ (ιE ∘ y : σ → K)) '' MvPolynomial.zeroLocus E I_E ⊆
        {z : σ → K | ∀ p ∈ S, eval z p = 0} := by
      rintro _ ⟨y, hy, rfl⟩ p hp
      have h0 : eval y (liftPoly p hp) = 0 := by
        simpa using hy (liftPoly p hp) (Ideal.subset_span ⟨p, hp, rfl⟩)
      have h1 : eval (ιE ∘ y) (MvPolynomial.map ιE (liftPoly p hp)) =
          ιE (eval y (liftPoly p hp)) := by
        rw [eval_map, ← eval₂_id, hom_eval₂, RingHom.comp_id]
        rfl
      rw [← hmap_lift p hp, h1, h0, map_zero]
    exact (hfin.subset hsub).of_finite_image hinj.injOn
  have : FiniteDimensional E (MvPolynomial σ E ⧸ I_E) :=
    (MvPolynomial.finiteDimensional_quotient_iff_finite_zeroLocus I_E).mpr hE_fin
  let q_i : MvPolynomial σ E ⧸ I_E := Ideal.Quotient.mkₐ E I_E (X i)
  let P : Polynomial E := minpoly E q_i
  have hP_ne : P ≠ 0 := (minpoly.monic (IsIntegral.of_finite E q_i)).ne_zero
  have hP_mem : Polynomial.aeval (X i : MvPolynomial σ E) P ∈ I_E := by
    have hcomm : Ideal.Quotient.mkₐ E I_E (Polynomial.aeval (X i : MvPolynomial σ E) P) =
        Polynomial.aeval q_i P :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ E I_E) (X i) P).symm
    rw [minpoly.aeval E q_i] at hcomm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcomm
  have hker_E : I_E ≤ RingHom.ker (eval₂Hom ιE x) := Ideal.span_le.mpr fun _ ⟨p, hp, hq⟩ ↦ by
    subst hq; change eval₂ ιE x (liftPoly p hp) = 0
    rw [← eval_map, hmap_lift p hp]; exact hx p hp
  have hpoly_eval : Polynomial.aeval (x i) P = 0 := by
    let lhs : Polynomial E →+* K :=
      (eval₂Hom ιE x).comp (Polynomial.aeval (X i : MvPolynomial σ E)).toRingHom
    let rhs : Polynomial E →+* K := (Polynomial.aeval (x i)).toRingHom
    have hcomp : lhs = rhs := by
      apply Polynomial.ringHom_ext
      · intro e
        simp [lhs, rhs, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rfl
      · simp [lhs, rhs]
    have hz : lhs P = 0 := hker_E hP_mem
    rwa [hcomp] at hz
  exact isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := F) (A := E) (x i)
    (isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, hpoly_eval⟩))

namespace Projectivization

/-- **Algebraicity of zero-dimensional projective chart coordinates**: if a homogeneous family
`p : α → MvPolynomial (Fin (n + 1)) K` has `F`-algebraic coefficients and finite intersection with
`affineOpen j`, then every `q ∈ zeroLocus p ∩ affineOpen j` has `F`-algebraic chart coordinates. -/
theorem isAlgebraic_affineChart_of_finite_inter_affineOpen {F K α : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed K] {n : ℕ} {p : α → MvPolynomial (Fin (n + 1)) K}
    (hp : ∀ a, ∃ d, (p a).IsHomogeneous d) (halg : ∀ a m, IsAlgebraic F ((p a).coeff m))
    {j : Fin (n + 1)} (hfin : (zeroLocus p ∩ affineOpen j).Finite)
    {q : ℙ K (Fin (n + 1) → K)} (hqZ : q ∈ zeroLocus p) (hqU : q ∈ affineOpen j) (r : Fin n) :
    IsAlgebraic F (affineChart j q r) := by
  classical
  have hpd : ∀ a, (p a).IsHomogeneous (hp a).choose := fun a ↦ (hp a).choose_spec
  let S : Set (MvPolynomial (Fin n) K) := Set.range fun a ↦ TauCeti.dehomogenize j (p a)
  have hS_alg : ∀ f ∈ S, ∀ m, IsAlgebraic F (f.coeff m) := by
    rintro _ ⟨a, rfl⟩ m; dsimp only; rw [(p a).as_sum, map_sum, coeff_sum]
    exact mem_algebraicClosure_iff.mp (sum_mem fun s _ ↦ by
      rw [TauCeti.dehomogenize_monomial, coeff_monomial]
      split_ifs
      · exact mem_algebraicClosure_iff.mpr (halg a s)
      · exact zero_mem _)
  have hzero_eq : {z : Fin n → K | ∀ f ∈ S, eval z f = 0} =
      affineChart j '' (zeroLocus p ∩ affineOpen j) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, S, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun hz ↦ ⟨(affineChart j).symm z,
        ⟨by rw [affineChart_symm_apply]; exact (mk_insertNth_mem_zeroLocus_iff hpd j z).mpr hz,
         by rw [affineChart_symm_apply]; simp⟩,
        (affineChart j).right_inv (by rw [affineChart_target]; exact Set.mem_univ z)⟩,
      fun ⟨_, ⟨hq'Z, hq'U⟩, hq'⟩ a ↦ hq' ▸ (mem_zeroLocus_iff_eval_affineChart hpd hq'U).mp hq'Z a⟩
  exact MvPolynomial.isAlgebraic_of_finite_zeroLocus hS_alg (hzero_eq ▸ hfin.image _)
    (fun _ ⟨a, ha⟩ ↦ ha ▸ (mem_zeroLocus_iff_eval_affineChart hpd hqU).mp hqZ a) r

/-- **Algebraicity of coordinate ratios for zero-dimensional projective points**: under the
hypotheses of `isAlgebraic_affineChart_of_finite_inter_affineOpen`, every homogeneous coordinate
ratio `q.rep k / q.rep j` is algebraic over `F`. -/
theorem isAlgebraic_rep_div_of_finite_inter_affineOpen {F K α : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed K] {n : ℕ} {p : α → MvPolynomial (Fin (n + 1)) K}
    (hp : ∀ a, ∃ d, (p a).IsHomogeneous d) (halg : ∀ a m, IsAlgebraic F ((p a).coeff m))
    {j : Fin (n + 1)} (hfin : (zeroLocus p ∩ affineOpen j).Finite)
    {q : ℙ K (Fin (n + 1) → K)} (hqZ : q ∈ zeroLocus p) (hqU : q ∈ affineOpen j)
    (k : Fin (n + 1)) :
    IsAlgebraic F (q.rep k / q.rep j) := by
  refine Fin.succAboveCases j ?_ (fun r ↦ ?_) k
  · rw [div_self ((mem_affineOpen_iff j q).mp hqU)]; exact isAlgebraic_one
  · rw [show q.rep (j.succAbove r) / q.rep j = affineChart j q r by
      conv_rhs => rw [← q.mk_rep, affineChart_mk]]
    exact isAlgebraic_affineChart_of_finite_inter_affineOpen hp halg hfin hqZ hqU r

end Projectivization

end ZeroDimensionalAlgebraic

/-! ### Part 5: Concrete `[Nontrivial]` non-vacuity and separation witnesses -/

namespace Projectivization

/-- Concrete witness for bidegree `(1, 1)` elimination on `ℙ¹ × ℙ¹`: the diagonal hypersurface
`X₀ Y₁ - X₁ Y₀ = 0` is nonempty and `IsMultiprojClosed`, and its projection is
`IsMultiprojClosed`. -/
theorem exists_bidegree_one_one_elim_witness {K : Type*} [Field K] [IsAlgClosed K] :
    ∃ (Z : Set ((o : Option Unit) → ℙ K (Option.elim o (Fin 2) (fun _ ↦ Fin 2) → K))),
      IsMultiprojClosed (κ := fun o ↦ Option.elim o (Fin 2) (fun _ ↦ Fin 2)) Z ∧
      Z.Nonempty ∧
      IsMultiprojClosed (κ := fun _ : Unit ↦ Fin 2)
        (((fun Q i ↦ Q (some i)) :
          ((o : Option Unit) → ℙ K (Option.elim o (Fin 2) (fun _ ↦ Fin 2) → K)) →
            (i : Unit) → ℙ K (Fin 2 → K)) '' Z) := by
  let κ0 : Option Unit → Type := fun o ↦ Option.elim o (Fin 2) (fun _ ↦ Fin 2)
  let p : MvPolynomial (Σ o : Option Unit, κ0 o) K :=
    MvPolynomial.X ⟨none, (0 : Fin 2)⟩ * MvPolynomial.X ⟨some (), (1 : Fin 2)⟩ -
    MvPolynomial.X ⟨none, (1 : Fin 2)⟩ * MvPolynomial.X ⟨some (), (0 : Fin 2)⟩
  have hdeg : (Pi.single (none : Option Unit) (1 : ℕ) + Pi.single (some ()) 1 : Option Unit → ℕ) =
      fun _ ↦ 1 := funext fun o ↦ by cases o <;> simp
  have hp : p.IsMultihomogeneous (κ := κ0) (fun _ ↦ 1) := by
    have h1 := (MvPolynomial.isMultihomogeneous_X (R := K) (κ := κ0) none (0 : Fin 2)).mul
      (MvPolynomial.isMultihomogeneous_X (R := K) (κ := κ0) (some ()) (1 : Fin 2))
    have h2 := (MvPolynomial.isMultihomogeneous_X (R := K) (κ := κ0) none (1 : Fin 2)).mul
      (MvPolynomial.isMultihomogeneous_X (R := K) (κ := κ0) (some ()) (0 : Fin 2))
    rw [hdeg] at h1 h2; exact h1.sub h2
  let Z : Set ((o : Option Unit) → ℙ K (κ0 o → K)) := multiprojZeroLocus (κ := κ0) {p}
  have hZ : IsMultiprojClosed (κ := κ0) Z := ⟨{p}, fun q hq ↦ ⟨fun _ ↦ 1, hq ▸ hp⟩, rfl⟩
  have hv : (![1, 0] : Fin 2 → K) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  let v0 : (o : Option Unit) → κ0 o → K | none => ![1, 0] | some () => ![1, 0]
  have hv0 : ∀ o, v0 o ≠ 0 | none => hv | some () => hv
  refine ⟨Z, hZ, ⟨fun o ↦ mk K (v0 o) (hv0 o), ?_⟩, isMultiprojClosed_image_comp_some hZ⟩
  rw [mem_multiprojZeroLocus_iff]; rintro _ rfl
  rw [evalMultihomogeneousEqZero_mk_iff hp]; simp [p, v0]

/-- Concrete witness for hyperplane disjointness and zero-dimensional algebraicity: in `ℙ¹(K)` over
`K / F` (`K` algebraically closed), `X₁² - 2 X₀² = 0` cuts out a nonempty finite subset of
`affineOpen 0` with `F`-algebraic affine coordinates. -/
theorem exists_hyperplane_disjoint_finite_algebraic_witness {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed K] :
    ∃ (p : Unit → MvPolynomial (Fin 2) K),
      (∀ u, ∃ d, (p u).IsHomogeneous d) ∧
      zeroLocus p ⊆ affineOpen (0 : Fin 2) ∧
      (zeroLocus p).Finite ∧
      (zeroLocus p).Nonempty ∧
      ∀ q ∈ zeroLocus p, IsAlgebraic F (affineChart (0 : Fin 2) q (0 : Fin 1)) := by
  let p : Unit → MvPolynomial (Fin 2) K :=
    fun _ ↦ MvPolynomial.X 1 ^ 2 - MvPolynomial.C (2 : K) * MvPolynomial.X 0 ^ 2
  have hpd : ∀ u : Unit, (p u).IsHomogeneous 2 := fun _ ↦
    ((MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow 2).sub
      ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow 2 |>.C_mul 2)
  have hp : ∀ u, ∃ d, (p u).IsHomogeneous d := fun u ↦ ⟨2, hpd u⟩
  have hsub : zeroLocus p ⊆ affineOpen (0 : Fin 2) :=
    fun q hq ↦ (mem_affineOpen_iff _ q).mpr fun h0 ↦ by
      have hev := (mem_zeroLocus_iff_eval_rep hpd q).mp hq ()
      simp only [p, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, h0,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
        sq_eq_zero_iff] at hev
      exact q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
  have hfin := finite_zeroLocus_of_subset_affineOpen hp hsub
  have hne : (zeroLocus p).Nonempty := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 2)
    have hv : (![1, r] : Fin 2 → K) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp at h0
    exact ⟨mk K ![1, r] hv, (mk_mem_zeroLocus_iff hpd _ hv).mpr fun _ ↦ by simp [p, hr]⟩
  have halg : ∀ u m, IsAlgebraic F ((p u).coeff m) := fun _ m ↦ by
    have hX : ∀ k : Fin 2, IsAlgebraic F (((MvPolynomial.X (R := K) k) ^ 2).coeff m) := fun k ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
    have h2 : IsAlgebraic F (2 : K) := by
      simpa only [map_ofNat] using (isAlgebraic_algebraMap (R := F) (A := K) (2 : F))
    simp only [p, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul]
    exact mem_algebraicClosure_iff.mp (sub_mem (mem_algebraicClosure_iff.mpr (hX 1))
      (mul_mem (mem_algebraicClosure_iff.mpr h2) (mem_algebraicClosure_iff.mpr (hX 0))))
  exact ⟨p, hp, hsub, hfin, hne, fun q hq ↦ isAlgebraic_affineChart_of_finite_inter_affineOpen
    hp halg (hfin.subset Set.inter_subset_left) hq (hsub hq) (0 : Fin 1)⟩

/-- Negative witness for `IsMultiprojClosed`: over an algebraically closed field `K`, `affineOpen 0`
in `ℙ¹(K)` is not `IsMultiprojClosed`. -/
theorem exists_not_isMultiprojClosed_witness {K : Type*} [Field K] [IsAlgClosed K] :
    ∃ Z : Set (Unit → ℙ K (Fin 2 → K)), ¬ IsMultiprojClosed Z := by
  let U : Set (ℙ K (Fin 2 → K)) := affineOpen (0 : Fin 2)
  refine ⟨{P | P () ∈ U}, fun hclosed ↦ ?_⟩
  obtain ⟨S, hShom, hUeq⟩ := isMultiprojClosed_unit_iff_exists_zeroLocus.mp hclosed
  have hfin : U.Finite := hUeq ▸ finite_zeroLocus_of_subset_affineOpen
    (fun p : S ↦ hShom p.val p.property) (by rw [← hUeq])
  have hinj : Function.Injective (fun t : K ↦ (affineChart (0 : Fin 2)).symm (fun _ ↦ t)) :=
    fun _ _ h ↦ by simpa using congrArg (fun x ↦ affineChart (0 : Fin 2) x (0 : Fin 1)) h
  have hsub : Set.range (fun t : K ↦ (affineChart (0 : Fin 2)).symm (fun _ ↦ t)) ⊆ U := by
    rintro _ ⟨t, rfl⟩; dsimp only; rw [affineChart_symm_apply]; simp [U]
  exact ((Set.infinite_range_of_injective hinj).mono hsub) hfin

end Projectivization
