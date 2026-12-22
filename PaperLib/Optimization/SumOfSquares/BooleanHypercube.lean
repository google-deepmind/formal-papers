module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum

import PaperLib.Optimization.Qubo.Basic
import PaperLib.Optimization.SumOfSquares.MatrixPutinar
import PaperLib.Optimization.SumOfSquares.ProductQuadraticModule
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Sum-of-Squares Certificates on the Boolean Hypercube

Reusable sum-of-squares (SOS) infrastructure on `{0, 1}^σ`:
1. `hammingWeightPoly`: evaluation, degree `≤ 1`, `rename` invariance, `IsBoundedDegreeSOS`.
2. `IsHypercubeIdealSOS` & `IsConstrainedHypercubeSOS`: signed-multiplier characterization,
   explicit Hamming-weight certificates, Markov–Lukács lifting from `[0, |σ|]`, cone closure.
3. `symmetrizePoly`: Reynolds symmetrization,
   `IsConstrainedHypercubeSOS.symmetrize_of_perm_invariant`, and Hamming-slice transitivity
   `exists_perm_of_isBinaryVec_of_sum_eq`.
4. Lee–PWY16 Lemma 4.4 `isHypercubeIdealSOS_fallingFactorial_hammingWeight` & `Fin 2` witnesses.
5. Boolean complement involution `complementSubst`: degree preservation, ideal invariance,
   and Hamming-weight complement lifting.

## Main declarations

`IsBoundedDegreeSOS.pow`, `IsUniBoundedSOS.pow`, `hammingWeightPoly`,
`totalDegree_le_two_mul_iff_exists_isBoundedDegreeSOS_sub`, `IsHypercubeIdealSOS`,
`isHypercubeIdealSOS_iff_exists_pos_neg`, `IsHypercubeIdealSOS.mul`,
`isHypercubeIdealSOS_aeval_hammingWeight_of_mem_intervalSOSCone`, `constrainedHalfDeg`,
`IsConstrainedHypercubeSOS`, `isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty`,
`symmetrizePoly`, `IsConstrainedHypercubeSOS.symmetrize_of_perm_invariant`,
`exists_perm_of_isBinaryVec_of_sum_eq`, `isHypercubeIdealSOS_fallingFactorial_hammingWeight`,
`complementSubst`, `complementSubst_involutive`, `complementSubst_hammingWeightPoly`,
`IsBoundedDegreeSOS.complementSubst`, `IsHypercubeIdealSOS.complementSubst`,
`IsHypercubeIdealSOS.aeval_hammingWeight_comp_card_sub`
(in `Optimization.SumOfSquares`).

## References

* Adam Kurpisz, Aaron Potechin, Elias Wirth, *SoS Certification for Symmetric Quadratic
  Functions and Its Connection to Constrained Boolean Hypercube Optimization*, arXiv:2107.04100
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Polynomial

namespace Optimization.SumOfSquares

/-! ### Bounded-degree SOS product closure and degree helpers -/

section Helpers

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := (totalDegree_finsetSum s f).trans (Finset.sup_le hf)

private lemma totalDegree_X_sq_sub_X_le {σ : Type*} (i : σ) :
    (X i ^ 2 - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X_pow]) (by simp [totalDegree_X]))

/-- Bounded-degree sums of squares are closed under natural-number powers. -/
theorem IsBoundedDegreeSOS.pow {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) (m : ℕ) : IsBoundedDegreeSOS (m * d) (p ^ m) := by
  induction m with
  | zero => rw [Nat.zero_mul, pow_zero]; exact isBoundedDegreeSOS_one 0
  | succ m ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hp

/-- Degree-bounded univariate sums of squares are closed under natural-number powers. -/
theorem IsUniBoundedSOS.pow {k : ℕ} {s : ℝ[X]} (hs : IsUniBoundedSOS k s) (m : ℕ) :
    IsUniBoundedSOS (m * k) (s ^ m) := by
  induction m with
  | zero => rw [Nat.zero_mul, pow_zero]; exact IsUniBoundedSOS.one 0
  | succ m ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hs

end Helpers

/-! ### Hamming-weight polynomial and univariate composition -/

section HammingWeight

/-- The Hamming-weight linear polynomial `∑ i : σ, X i` in `MvPolynomial σ ℝ`. -/
noncomputable def hammingWeightPoly (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ := ∑ i : σ, X i

/-- Definitional formula for `Optimization.SumOfSquares.hammingWeightPoly`. -/
lemma hammingWeightPoly_def (σ : Type*) [Fintype σ] : hammingWeightPoly σ = ∑ i : σ, X i := rfl

/-- Evaluating `hammingWeightPoly σ` at `x : σ → ℝ` returns `∑ i : σ, x i`. -/
@[simp, grind =] lemma eval_hammingWeightPoly {σ : Type*} [Fintype σ] (x : σ → ℝ) :
    eval x (hammingWeightPoly σ) = ∑ i : σ, x i := by rw [hammingWeightPoly_def, map_sum]; simp

/-- The Hamming-weight polynomial `hammingWeightPoly σ` has total degree at most `1`. -/
theorem totalDegree_hammingWeightPoly_le (σ : Type*) [Fintype σ] :
    (hammingWeightPoly σ).totalDegree ≤ 1 :=
  totalDegree_finset_sum_le Finset.univ (fun i : σ ↦ (X i : MvPolynomial σ ℝ))
    fun i _ ↦ by simp [totalDegree_X]

/-- Variable bijection invariance of `hammingWeightPoly`. -/
theorem rename_hammingWeightPoly {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ) :
    rename e (hammingWeightPoly σ) = hammingWeightPoly τ := by
  rw [hammingWeightPoly_def, hammingWeightPoly_def, map_sum]; simp_rw [rename_X]
  exact Equiv.sum_comp e fun j : τ ↦ (X j : MvPolynomial τ ℝ)

/-- Evaluating `Polynomial.aeval (hammingWeightPoly σ) p` at `x` equals `p.eval (∑ i, x i)`. -/
@[simp] theorem eval_aeval_hammingWeightPoly {σ : Type*} [Fintype σ] (p : ℝ[X]) (x : σ → ℝ) :
    eval x (Polynomial.aeval (hammingWeightPoly σ) p) = p.eval (∑ i : σ, x i) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_hammingWeightPoly]
  have hid : (eval x : MvPolynomial σ ℝ →+* ℝ).comp (algebraMap ℝ (MvPolynomial σ ℝ)) =
      RingHom.id ℝ := by ext r; simp
  rw [hid]; rfl

/-- Composing `p : ℝ[X]` with `hammingWeightPoly σ` has total degree at most `p.natDegree`. -/
theorem totalDegree_aeval_hammingWeightPoly_le {σ : Type*} [Fintype σ] (p : ℝ[X]) :
    (Polynomial.aeval (hammingWeightPoly σ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finset_sum_le (Finset.range (p.natDegree + 1)) _ fun i hi ↦ ?_
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (totalDegree_smul_le _ _).trans <| (totalDegree_pow _ i).trans <|
    (Nat.mul_le_mul_left i (totalDegree_hammingWeightPoly_le σ)).trans (by simpa using hi_le)

/-- Renaming variables along `e : σ ≃ τ` commutes with `Polynomial.aeval (hammingWeightPoly ·)`. -/
theorem rename_aeval_hammingWeightPoly {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (p : ℝ[X]) :
    rename e (Polynomial.aeval (hammingWeightPoly σ) p) =
      Polynomial.aeval (hammingWeightPoly τ) p := by
  rw [← Polynomial.aeval_algHom_apply (rename e) (hammingWeightPoly σ) p,
    rename_hammingWeightPoly e]

/-- Composing `IsUniBoundedSOS k s` with `hammingWeightPoly σ` preserves `IsBoundedDegreeSOS k`. -/
theorem aeval_hammingWeightPoly_isBoundedDegreeSOS {σ : Type*} [Fintype σ] {k : ℕ} {s : ℝ[X]}
    (hs : IsUniBoundedSOS k s) :
    IsBoundedDegreeSOS k (Polynomial.aeval (hammingWeightPoly σ) s) := by
  obtain ⟨m, f, hf, rfl⟩ := isUniBoundedSOS_iff.mp hs
  exact ⟨m, fun j ↦ Polynomial.aeval (hammingWeightPoly σ) (f j),
    fun j ↦ (totalDegree_aeval_hammingWeightPoly_le (f j)).trans (hf j),
    by simp only [map_sum, map_pow]⟩

end HammingWeight

/-! ### Hypercube ideal and constrained hypercube SOS cones -/

section HypercubeCones

variable {σ : Type*}

private lemma exists_add_degree_le_of_degree_le_two_mul (d : ℕ) :
    ∀ n : ℕ, ∀ m : σ →₀ ℕ, m.degree = n → n ≤ 2 * d →
      ∃ α β : σ →₀ ℕ, α + β = m ∧ α.degree ≤ d ∧ β.degree ≤ d := by
  intro n; induction n with
  | zero =>
    intro m hm _
    have hm0 : m = 0 := by
      ext i; by_contra hi
      exact hi <| Nat.eq_zero_of_le_zero <| hm ▸ Finset.single_le_sum (f := fun j ↦ m j)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    exact ⟨0, 0, by simp [hm0], by simp, by simp⟩
  | succ n ih =>
    intro m hm hnd
    have hne : m ≠ 0 := fun h ↦ by rw [h, map_zero] at hm; exact Nat.succ_ne_zero n hm.symm
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hne
    have h1 : Finsupp.single x 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
    let m' : σ →₀ ℕ := m - Finsupp.single x 1
    have hm_eq : m' + Finsupp.single x 1 = m := tsub_add_cancel_of_le h1
    have hdeg_eq : m'.degree + 1 = m.degree := by rw [← hm_eq, map_add, Finsupp.degree_single]
    obtain ⟨α, β, hsum, hα, hβ⟩ := ih m' (by omega) (by omega)
    have hlt : α.degree + β.degree < 2 * d := by rw [← map_add, hsum]; omega
    rcases Nat.lt_or_ge α.degree d with hαlt | hαge
    · refine ⟨α + Finsupp.single x 1, β, by rw [add_right_comm, hsum, hm_eq], ?_, hβ⟩
      rw [map_add, Finsupp.degree_single]; omega
    · refine ⟨α, β + Finsupp.single x 1, by rw [← add_assoc, hsum, hm_eq], hα, ?_⟩
      rw [map_add, Finsupp.degree_single]; omega

/-- Every polynomial of total degree at most `2 * d` decomposes as a difference of two
bounded-degree sums of squares of half-degree at most `d`, and conversely. -/
theorem totalDegree_le_two_mul_iff_exists_isBoundedDegreeSOS_sub {d : ℕ} {r : MvPolynomial σ ℝ} :
    r.totalDegree ≤ 2 * d ↔
      ∃ s₁ s₂ : MvPolynomial σ ℝ,
        IsBoundedDegreeSOS d s₁ ∧ IsBoundedDegreeSOS d s₂ ∧ r = s₁ - s₂ := by
  classical
  constructor
  · intro hr
    have hterm : ∀ m ∈ r.support, ∃ s₁ s₂ : MvPolynomial σ ℝ,
        IsBoundedDegreeSOS d s₁ ∧ IsBoundedDegreeSOS d s₂ ∧
          monomial m (r.coeff m) = s₁ - s₂ := fun m hm ↦ by
      obtain ⟨α, β, hsum, hα, hβ⟩ :=
        exists_add_degree_le_of_degree_le_two_mul d m.degree m rfl ((le_totalDegree hm).trans hr)
      let c : ℝ := r.coeff m
      let u : MvPolynomial σ ℝ := C (c / 2) * monomial α 1
      let v : MvPolynomial σ ℝ := C (1 / 2 : ℝ) * monomial β 1
      have hu : u.totalDegree ≤ d := (totalDegree_mul _ _).trans <| by
        rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le α 1).trans hα
      have hv : v.totalDegree ≤ d := (totalDegree_mul _ _).trans <| by
        rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le β 1).trans hβ
      refine ⟨(u + v) ^ 2, (u - v) ^ 2,
        isBoundedDegreeSOS_sq ((totalDegree_add u v).trans (max_le hu hv)),
        isBoundedDegreeSOS_sq ((totalDegree_sub u v).trans (max_le hu hv)), ?_⟩
      rw [show (u + v) ^ 2 - (u - v) ^ 2 = 4 * u * v by ring,
        show 4 * u * v = C (4 * (c / 2) * (1 / 2)) * (monomial α 1 * monomial β 1) by
          simp only [u, v, ← map_ofNat C 4, map_mul]; ring,
        show (4 * (c / 2) * (1 / 2) : ℝ) = c by ring, monomial_mul_monomial, mul_one, hsum,
        C_mul_monomial, mul_one]
    choose s₁ s₂ hs₁ hs₂ heq using fun m (hm : m ∈ r.support) ↦ hterm m hm
    refine ⟨∑ m ∈ r.support.attach, s₁ m.val m.property,
      ∑ m ∈ r.support.attach, s₂ m.val m.property,
      IsBoundedDegreeSOS.sum (fun m _ ↦ hs₁ m.val m.property),
      IsBoundedDegreeSOS.sum (fun m _ ↦ hs₂ m.val m.property), ?_⟩
    rw [← Finset.sum_sub_distrib]
    exact r.as_sum.trans <| (Finset.sum_attach _ _).symm.trans <|
      Finset.sum_congr rfl fun m _ ↦ heq m.val m.property
  · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    exact (totalDegree_sub s₁ s₂).trans (max_le hs₁.totalDegree_le hs₂.totalDegree_le)

section ConstrainedHypercube

/-- Half-degree threshold `d + max 1 ((G.sup totalDegree + 1) / 2)` absorbing both `d + 1`
hypercube ideal terms and products `s g * g` for `g ∈ G` with `deg(s g) ≤ 2 * d`. -/
noncomputable def constrainedHalfDeg (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) : ℕ :=
  d + max 1 ((G.sup MvPolynomial.totalDegree + 1) / 2)

/-- Definitional formula for `Optimization.SumOfSquares.constrainedHalfDeg`. -/
lemma constrainedHalfDeg_def (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    constrainedHalfDeg G d = d + max 1 ((G.sup MvPolynomial.totalDegree + 1) / 2) := rfl

/-- On an empty constraint set, `constrainedHalfDeg ∅ d` simplifies to `d + 1`. -/
@[simp] lemma constrainedHalfDeg_empty (d : ℕ) :
    constrainedHalfDeg (∅ : Finset (MvPolynomial σ ℝ)) d = d + 1 := by simp [constrainedHalfDeg_def]

/-- `d + 1 ≤ constrainedHalfDeg G d` for every finite constraint family `G`. -/
theorem add_one_le_constrainedHalfDeg (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    d + 1 ≤ constrainedHalfDeg G d := Nat.add_le_add_left (le_max_left _ _) d

/-- `constrainedHalfDeg G` is monotone in the degree order `d`. -/
theorem constrainedHalfDeg_mono_deg (G : Finset (MvPolynomial σ ℝ)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    constrainedHalfDeg G d₁ ≤ constrainedHalfDeg G d₂ := Nat.add_le_add_right hd _

/-- `constrainedHalfDeg · d` is monotone under generator-set inclusion. -/
theorem constrainedHalfDeg_mono_subset {G₁ G₂ : Finset (MvPolynomial σ ℝ)} (hG : G₁ ⊆ G₂) (d : ℕ) :
    constrainedHalfDeg G₁ d ≤ constrainedHalfDeg G₂ d :=
  Nat.add_le_add_left (max_le_max_left 1 (Nat.div_le_div_right
    (Nat.add_le_add_right (Finset.sup_mono hG) 1))) d

section ConeDefs

variable [Fintype σ]

/-- Degree-`d` *hypercube ideal SOS cone*: `f = s₀ + ∑ i, r i * (X i ^ 2 - X i)` with
`IsBoundedDegreeSOS (d + 1) s₀` and `(r i).totalDegree ≤ 2 * d`. -/
def IsHypercubeIdealSOS (d : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS (d + 1) s₀ ∧ (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
      f = s₀ + ∑ i : σ, r i * (X i ^ 2 - X i)

/-- Definitional formula for `Optimization.SumOfSquares.IsHypercubeIdealSOS`. -/
lemma isHypercubeIdealSOS_def (d : ℕ) (f : MvPolynomial σ ℝ) : IsHypercubeIdealSOS d f =
    (∃ (s₀ : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ), IsBoundedDegreeSOS (d + 1) s₀ ∧
      (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧ f = s₀ + ∑ i : σ, r i * (X i ^ 2 - X i)) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsHypercubeIdealSOS`. -/
@[simp, grind =] lemma isHypercubeIdealSOS_iff {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsHypercubeIdealSOS d f ↔ ∃ (s₀ : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
      IsBoundedDegreeSOS (d + 1) s₀ ∧ (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
        f = s₀ + ∑ i : σ, r i * (X i ^ 2 - X i) := Iff.rfl

/-- Exact signed-multiplier characterization of `IsHypercubeIdealSOS d f`. -/
theorem isHypercubeIdealSOS_iff_exists_pos_neg {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsHypercubeIdealSOS d f ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (sPos sNeg : σ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS (d + 1) s₀ ∧ (∀ i : σ, IsBoundedDegreeSOS d (sPos i)) ∧
        (∀ i : σ, IsBoundedDegreeSOS d (sNeg i)) ∧
        f = s₀ + ∑ i : σ, (sPos i * (X i ^ 2 - X i) + sNeg i * (-(X i ^ 2 - X i))) := by
  constructor
  · intro hf
    obtain ⟨s₀, r, hs₀, hr, rfl⟩ := isHypercubeIdealSOS_iff.mp hf
    choose sPos sNeg hsPos hsNeg hEq using fun i : σ ↦
      totalDegree_le_two_mul_iff_exists_isBoundedDegreeSOS_sub.mp (hr i)
    exact ⟨s₀, sPos, sNeg, hs₀, hsPos, hsNeg,
      congrArg (s₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hEq i]; ring)⟩
  · rintro ⟨s₀, sPos, sNeg, hs₀, hsPos, hsNeg, rfl⟩
    refine isHypercubeIdealSOS_iff.mpr ⟨s₀, fun i ↦ sPos i - sNeg i, hs₀, fun i ↦ ?_,
      congrArg (s₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)⟩
    exact totalDegree_le_two_mul_iff_exists_isBoundedDegreeSOS_sub.mpr
      ⟨sPos i, sNeg i, hsPos i, hsNeg i, rfl⟩

/-- Degree-`d` *constrained hypercube SOS cone* over `G`:
`f = s₀ + ∑ g ∈ G, s g * g + ∑ i, r i * (X i ^ 2 - X i)` with
`IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀`, `∀ g ∈ G, IsBoundedDegreeSOS d (s g)`, and
`∀ i, (r i).totalDegree ≤ 2 * d`. -/
def IsConstrainedHypercubeSOS (G : Finset (MvPolynomial σ ℝ)) (d : ℕ)
    (f : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ)
      (r : σ → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀ ∧
    (∀ g ∈ G, IsBoundedDegreeSOS d (s g)) ∧ (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
    f = s₀ + ∑ g ∈ G, s g * g + ∑ i : σ, r i * (X i ^ 2 - X i)

/-- Definitional formula for `Optimization.SumOfSquares.IsConstrainedHypercubeSOS`. -/
lemma isConstrainedHypercubeSOS_def (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) (f : MvPolynomial σ ℝ) :
    IsConstrainedHypercubeSOS G d f = (∃ (s₀ : MvPolynomial σ ℝ)
      (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
      IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀ ∧ (∀ g ∈ G, IsBoundedDegreeSOS d (s g)) ∧
      (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
      f = s₀ + ∑ g ∈ G, s g * g + ∑ i : σ, r i * (X i ^ 2 - X i)) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsConstrainedHypercubeSOS`. -/
@[simp, grind =] lemma isConstrainedHypercubeSOS_iff {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f : MvPolynomial σ ℝ} : IsConstrainedHypercubeSOS G d f ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ)
          (r : σ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀ ∧ (∀ g ∈ G, IsBoundedDegreeSOS d (s g)) ∧
        (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
        f = s₀ + ∑ g ∈ G, s g * g + ∑ i : σ, r i * (X i ^ 2 - X i) := Iff.rfl

/-- For `G = ∅`, `IsConstrainedHypercubeSOS ∅ d` coincides with `IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty {d : ℕ} {f : MvPolynomial σ ℝ} :
    IsHypercubeIdealSOS d f ↔ IsConstrainedHypercubeSOS ∅ d f := by
  constructor
  · intro hf; obtain ⟨s₀, r, hs₀, hr, rfl⟩ := isHypercubeIdealSOS_iff.mp hf
    exact isConstrainedHypercubeSOS_iff.mpr ⟨s₀, 0, r, by simpa only [constrainedHalfDeg_empty],
      fun _ hg ↦ False.elim (by simp at hg), hr, by simp⟩
  · intro hf; obtain ⟨s₀, _, r, hs₀, -, hr, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
    rw [constrainedHalfDeg_empty] at hs₀
    exact isHypercubeIdealSOS_iff.mpr ⟨s₀, r, hs₀, hr, by simp⟩

/-- Soundness: every `f ∈ IsConstrainedHypercubeSOS G d` is nonnegative on binary vectors where
all `g ∈ G` are nonnegative. -/
theorem IsConstrainedHypercubeSOS.eval_nonneg {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsConstrainedHypercubeSOS G d f) {x : σ → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) (hG : ∀ g ∈ G, 0 ≤ eval x g) : 0 ≤ eval x f := by
  obtain ⟨s₀, s, r, hs₀, hs, -, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
  have hideal : eval x (∑ i : σ, r i * (X i ^ 2 - X i)) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hx.sq_eq i]
  have hloc : 0 ≤ eval x (∑ g ∈ G, s g * g) := by
    rw [map_sum]; exact Finset.sum_nonneg fun g hg ↦ by
      rw [map_mul]; exact mul_nonneg ((hs g hg).eval_nonneg x) (hG g hg)
  rw [map_add, map_add, hideal, add_zero]; exact add_nonneg (hs₀.eval_nonneg x) hloc

/-- Every `f ∈ IsConstrainedHypercubeSOS G d` has total degree at most `2 * constrainedHalfDeg G d`.
-/
theorem IsConstrainedHypercubeSOS.totalDegree_le {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsConstrainedHypercubeSOS G d f) :
    f.totalDegree ≤ 2 * constrainedHalfDeg G d := by
  obtain ⟨s₀, s, r, hs₀, hs, hr, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
  have hloc : (∑ g ∈ G, s g * g).totalDegree ≤ 2 * constrainedHalfDeg G d := by
    refine totalDegree_finset_sum_le G _ fun g hg ↦ ?_
    have := (hs g hg).totalDegree_le
    have hsup : g.totalDegree ≤ G.sup MvPolynomial.totalDegree := Finset.le_sup hg
    have : (G.sup MvPolynomial.totalDegree + 1) / 2 ≤
        max 1 ((G.sup MvPolynomial.totalDegree + 1) / 2) := le_max_right _ _
    exact (totalDegree_mul _ _).trans (by rw [constrainedHalfDeg_def]; omega)
  have hquad : (∑ i : σ, r i * (X i ^ 2 - X i)).totalDegree ≤ 2 * constrainedHalfDeg G d :=
    totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ (totalDegree_mul _ _).trans (by
      have := hr i; have := totalDegree_X_sq_sub_X_le i
      have := add_one_le_constrainedHalfDeg G d; omega)
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hs₀.totalDegree_le hloc)) hquad)

/-- Bounded-degree SOS polynomials of half-degree `constrainedHalfDeg G d` belong to
`IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_of_isBoundedDegreeSOS {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {s₀ : MvPolynomial σ ℝ} (hs₀ : IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀) :
    IsConstrainedHypercubeSOS G d s₀ :=
  isConstrainedHypercubeSOS_iff.mpr ⟨s₀, 0, 0, hs₀, fun _ _ ↦ isBoundedDegreeSOS_zero d,
    fun _ ↦ by simp, by simp⟩

/-- Every generator `g ∈ G` belongs to `IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_of_mem {G : Finset (MvPolynomial σ ℝ)} (d : ℕ)
    {g : MvPolynomial σ ℝ} (hg : g ∈ G) : IsConstrainedHypercubeSOS G d g := by
  classical
  refine isConstrainedHypercubeSOS_iff.mpr ⟨0, fun h ↦ if h = g then 1 else 0, 0,
    isBoundedDegreeSOS_zero _, fun h _ ↦ ?_, fun _ ↦ by simp, ?_⟩
  · dsimp only; split_ifs; exacts [isBoundedDegreeSOS_one d, isBoundedDegreeSOS_zero d]
  · rw [zero_add, Finset.sum_eq_single g] <;> simp_all

/-- Zero belongs to `IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_zero (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    IsConstrainedHypercubeSOS G d (0 : MvPolynomial σ ℝ) :=
  isConstrainedHypercubeSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_zero _)

/-- Every nonnegative constant polynomial belongs to `IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_C_of_nonneg (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) {c : ℝ}
    (hc : 0 ≤ c) : IsConstrainedHypercubeSOS G d (C c : MvPolynomial σ ℝ) :=
  isConstrainedHypercubeSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_C _ hc)

/-- The constant polynomial `1` belongs to `IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_one (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    IsConstrainedHypercubeSOS G d (1 : MvPolynomial σ ℝ) :=
  isConstrainedHypercubeSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_one _)

/-- `IsConstrainedHypercubeSOS G d` is closed under addition. -/
theorem IsConstrainedHypercubeSOS.add {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {f₁ f₂ : MvPolynomial σ ℝ} (hf₁ : IsConstrainedHypercubeSOS G d f₁)
    (hf₂ : IsConstrainedHypercubeSOS G d f₂) : IsConstrainedHypercubeSOS G d (f₁ + f₂) := by
  obtain ⟨s₀₁, s₁, r₁, hs₀₁, hs₁, hr₁, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf₁
  obtain ⟨s₀₂, s₂, r₂, hs₀₂, hs₂, hr₂, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf₂
  refine isConstrainedHypercubeSOS_iff.mpr ⟨s₀₁ + s₀₂, s₁ + s₂, r₁ + r₂, hs₀₁.add hs₀₂,
    fun g hg ↦ (hs₁ g hg).add (hs₂ g hg),
    fun i ↦ (totalDegree_add _ _).trans (max_le (hr₁ i) (hr₂ i)), ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- `IsConstrainedHypercubeSOS G d` is closed under nonnegative real scalar multiplication. -/
theorem IsConstrainedHypercubeSOS.smul {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {c : ℝ}
    (hc : 0 ≤ c) {f : MvPolynomial σ ℝ} (hf : IsConstrainedHypercubeSOS G d f) :
    IsConstrainedHypercubeSOS G d (c • f) := by
  obtain ⟨s₀, s, r, hs₀, hs, hr, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
  refine isConstrainedHypercubeSOS_iff.mpr ⟨c • s₀, fun g ↦ c • s g, fun i ↦ c • r i, hs₀.smul hc,
    fun g hg ↦ (hs g hg).smul hc, fun i ↦ (totalDegree_smul_le _ _).trans (hr i), ?_⟩
  rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  exact congrArg₂ (· + ·) (congrArg (c • s₀ + ·)
    (Finset.sum_congr rfl fun g _ ↦ (smul_mul_assoc c (s g) g).symm))
    (Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc c (r i) _).symm)

/-- `IsConstrainedHypercubeSOS G d` is closed under finite sums. -/
theorem IsConstrainedHypercubeSOS.sum {ι : Type*} {G : Finset (MvPolynomial σ ℝ)} {d : ℕ}
    {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ k ∈ s, IsConstrainedHypercubeSOS G d (f k)) :
    IsConstrainedHypercubeSOS G d (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isConstrainedHypercubeSOS_zero G d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Monotonicity of `IsConstrainedHypercubeSOS` in `G` and `d`. -/
theorem IsConstrainedHypercubeSOS.mono {G₁ G₂ : Finset (MvPolynomial σ ℝ)} {d₁ d₂ : ℕ}
    (hG : G₁ ⊆ G₂) (hd : d₁ ≤ d₂) {f : MvPolynomial σ ℝ}
    (hf : IsConstrainedHypercubeSOS G₁ d₁ f) : IsConstrainedHypercubeSOS G₂ d₂ f := by
  classical
  obtain ⟨s₀, s, r, hs₀, hs, hr, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
  have hdeg : constrainedHalfDeg G₁ d₁ ≤ constrainedHalfDeg G₂ d₂ :=
    (constrainedHalfDeg_mono_subset hG d₁).trans (constrainedHalfDeg_mono_deg G₂ hd)
  refine isConstrainedHypercubeSOS_iff.mpr ⟨s₀, fun g ↦ if g ∈ G₁ then s g else 0, r,
    hs₀.mono hdeg, fun g _ ↦ ?_, fun i ↦ (hr i).trans (by omega), ?_⟩
  · dsimp only; split_ifs with hg; exacts [(hs g hg).mono hd, isBoundedDegreeSOS_zero d₂]
  · refine congrArg (· + _) (congrArg (s₀ + ·) ?_)
    calc
      ∑ g ∈ G₁, s g * g = ∑ g ∈ G₁, (if g ∈ G₁ then s g else 0) * g :=
          Finset.sum_congr rfl fun g hg ↦ by simp [hg]
      _ = ∑ g ∈ G₂, (if g ∈ G₁ then s g else 0) * g :=
          Finset.sum_subset hG fun g _ hg ↦ by simp [hg]

/-- Multiplying `f ∈ IsConstrainedHypercubeSOS G d₁` by `q ∈ IsBoundedDegreeSOS d₂` lands in
`IsConstrainedHypercubeSOS G (d₁ + d₂)`. -/
theorem IsConstrainedHypercubeSOS.mul_isBoundedDegreeSOS {G : Finset (MvPolynomial σ ℝ)}
    {d₁ d₂ : ℕ} {f q : MvPolynomial σ ℝ} (hf : IsConstrainedHypercubeSOS G d₁ f)
    (hq : IsBoundedDegreeSOS d₂ q) : IsConstrainedHypercubeSOS G (d₁ + d₂) (f * q) := by
  obtain ⟨s₀, s, r, hs₀, hs, hr, rfl⟩ := isConstrainedHypercubeSOS_iff.mp hf
  have hsum : constrainedHalfDeg G d₁ + d₂ = constrainedHalfDeg G (d₁ + d₂) := by
    simp only [constrainedHalfDeg_def]; omega
  refine isConstrainedHypercubeSOS_iff.mpr ⟨s₀ * q, fun g ↦ s g * q, fun i ↦ r i * q,
    hsum ▸ hs₀.mul hq, fun g hg ↦ (hs g hg).mul hq, fun i ↦ ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hr i; have := hq.totalDegree_le; omega)
  · rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (congrArg (s₀ * q + ·) (Finset.sum_congr rfl fun g _ ↦ by ring))
      (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Soundness on `{0, 1}^σ`: every `f ∈ IsHypercubeIdealSOS d` is nonnegative on binary vectors. -/
theorem IsHypercubeIdealSOS.eval_nonneg {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsHypercubeIdealSOS d f) {x : σ →
      ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) : 0 ≤ eval x f :=
  (isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).eval_nonneg hx
    fun _ hg ↦ False.elim (by simp at hg)

/-- Every polynomial in `IsHypercubeIdealSOS d` has total degree at most `2 * (d + 1)`. -/
theorem IsHypercubeIdealSOS.totalDegree_le {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsHypercubeIdealSOS d f) : f.totalDegree ≤ 2 * (d + 1) := by
  simpa only [constrainedHalfDeg_empty] using
    (isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).totalDegree_le

/-- Bounded-degree SOS polynomials of half-degree `d + 1` belong to `IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_of_isBoundedDegreeSOS {d : ℕ} {s : MvPolynomial σ ℝ}
    (hs : IsBoundedDegreeSOS (d + 1) s) : IsHypercubeIdealSOS d s :=
  isHypercubeIdealSOS_iff.mpr ⟨s, 0, hs, fun _ ↦ by simp, by simp⟩

/-- Any ideal term `r * (X i ^ 2 - X i)` with `r.totalDegree ≤ 2 * d` is in
`IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_ideal_mul {d : ℕ} {r : MvPolynomial σ ℝ} (hr : r.totalDegree ≤ 2 * d)
    (i : σ) : IsHypercubeIdealSOS d (r * (X i ^ 2 - X i)) := by
  classical
  refine isHypercubeIdealSOS_iff.mpr
    ⟨0, fun j ↦ if j = i then r else 0, isBoundedDegreeSOS_zero (d + 1), fun j ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> simp [hr]
  · rw [zero_add, Finset.sum_eq_single i] <;> simp_all

/-- Zero belongs to `IsHypercubeIdealSOS d` for every `d`. -/
theorem isHypercubeIdealSOS_zero (d : ℕ) : IsHypercubeIdealSOS d (0 : MvPolynomial σ ℝ) :=
  isHypercubeIdealSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_zero (d + 1))

/-- Every nonnegative constant polynomial belongs to `IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_C_of_nonneg (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsHypercubeIdealSOS d (C c : MvPolynomial σ ℝ) :=
  isHypercubeIdealSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_C (d + 1) hc)

/-- The constant polynomial `1` belongs to `IsHypercubeIdealSOS d` for every `d`. -/
theorem isHypercubeIdealSOS_one (d : ℕ) : IsHypercubeIdealSOS d (1 : MvPolynomial σ ℝ) :=
  isHypercubeIdealSOS_of_isBoundedDegreeSOS (isBoundedDegreeSOS_one (d + 1))

/-- `IsHypercubeIdealSOS d` is closed under addition. -/
theorem IsHypercubeIdealSOS.add {d : ℕ} {f₁ f₂ : MvPolynomial σ ℝ}
    (hf₁ : IsHypercubeIdealSOS d f₁) (hf₂ : IsHypercubeIdealSOS d f₂) :
    IsHypercubeIdealSOS d (f₁ + f₂) :=
  isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mpr
    ((isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf₁).add
      (isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf₂))

/-- `IsHypercubeIdealSOS d` is closed under nonnegative real scalar multiplication. -/
theorem IsHypercubeIdealSOS.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : MvPolynomial σ ℝ}
    (hf : IsHypercubeIdealSOS d f) : IsHypercubeIdealSOS d (c • f) :=
  isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mpr
    ((isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).smul hc)

/-- `IsHypercubeIdealSOS d` is closed under finite sums. -/
theorem IsHypercubeIdealSOS.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ k ∈ s, IsHypercubeIdealSOS d (f k)) : IsHypercubeIdealSOS d (∑ k ∈ s, f k) :=
  isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mpr (IsConstrainedHypercubeSOS.sum
    fun k hk ↦ isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp (hf k hk))

/-- Monotonicity of `IsHypercubeIdealSOS` in the degree index `d`. -/
theorem IsHypercubeIdealSOS.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : MvPolynomial σ ℝ}
    (hf : IsHypercubeIdealSOS d₁ f) : IsHypercubeIdealSOS d₂ f :=
  isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mpr
    ((isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).mono Finset.Subset.rfl hd)

/-- Multiplying `f ∈ IsHypercubeIdealSOS d₁` by `q ∈ IsBoundedDegreeSOS d₂` lands in
`IsHypercubeIdealSOS (d₁ + d₂)`. -/
theorem IsHypercubeIdealSOS.mul_isBoundedDegreeSOS {d₁ d₂ : ℕ} {f q : MvPolynomial σ ℝ}
    (hf : IsHypercubeIdealSOS d₁ f) (hq : IsBoundedDegreeSOS d₂ q) :
    IsHypercubeIdealSOS (d₁ + d₂) (f * q) :=
  isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mpr
    ((isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).mul_isBoundedDegreeSOS hq)

/-- Multiplicative closure of `IsHypercubeIdealSOS`: if `f₁ ∈ IsHypercubeIdealSOS d₁` and
`f₂ ∈ IsHypercubeIdealSOS d₂`, then `f₁ * f₂ ∈ IsHypercubeIdealSOS (d₁ + d₂ + 1)`. -/
theorem IsHypercubeIdealSOS.mul {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial σ ℝ}
    (hf₁ : IsHypercubeIdealSOS d₁ f₁) (hf₂ : IsHypercubeIdealSOS d₂ f₂) :
    IsHypercubeIdealSOS (d₁ + d₂ + 1) (f₁ * f₂) := by
  obtain ⟨s₀₁, r₁, hs₀₁, hr₁, hEq₁⟩ := isHypercubeIdealSOS_iff.mp hf₁
  obtain ⟨s₀₂, r₂, hs₀₂, hr₂, hEq₂⟩ := isHypercubeIdealSOS_iff.mp hf₂
  have hs₀ : IsBoundedDegreeSOS (d₁ + d₂ + 1 + 1) (s₀₁ * s₀₂) := by
    rw [show d₁ + d₂ + 1 + 1 = (d₁ + 1) + (d₂ + 1) by omega]
    exact hs₀₁.mul hs₀₂
  refine isHypercubeIdealSOS_iff.mpr
    ⟨s₀₁ * s₀₂, fun i ↦ r₁ i * f₂ + s₀₁ * r₂ i, hs₀, fun i ↦ ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 := hr₁ i; have h2 := hf₂.totalDegree_le
      exact (totalDegree_mul _ _).trans (by omega)
    · have h1 := hs₀₁.totalDegree_le; have h2 := hr₂ i
      exact (totalDegree_mul _ _).trans (by omega)
  · calc
      f₁ * f₂ = (s₀₁ + ∑ i : σ, r₁ i * (X i ^ 2 - X i)) * f₂ := by rw [hEq₁]
      _ = s₀₁ * f₂ + (∑ i : σ, r₁ i * (X i ^ 2 - X i)) * f₂ := add_mul _ _ _
      _ = s₀₁ * (s₀₂ + ∑ i : σ, r₂ i * (X i ^ 2 - X i)) +
            ∑ i : σ, (r₁ i * f₂) * (X i ^ 2 - X i) := by
          rw [hEq₂, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = s₀₁ * s₀₂ + ∑ i : σ, (r₁ i * f₂ + s₀₁ * r₂ i) * (X i ^ 2 - X i) := by
          rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every polynomial in `IsHypercubeIdealSOS d` belongs to `IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_of_isHypercubeIdealSOS (G : Finset (MvPolynomial σ ℝ)) {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsHypercubeIdealSOS d f) : IsConstrainedHypercubeSOS G d f :=
  (isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty.mp hf).mono (Finset.empty_subset G)
    le_rfl

end ConeDefs

/-- For each `G` and `d`, the cone `{f | IsConstrainedHypercubeSOS G d f}` is convex. -/
theorem convex_setOf_isConstrainedHypercubeSOS (σ : Type*) [Fintype σ]
    (G : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    Convex ℝ {f : MvPolynomial σ ℝ | IsConstrainedHypercubeSOS G d f} :=
  fun _ hf₁ _ hf₂ _ _ ha hb _ ↦ (hf₁.smul ha).add (hf₂.smul hb)

/-- For each `d : ℕ`, the hypercube ideal SOS cone `{f | IsHypercubeIdealSOS d f}` is convex. -/
theorem convex_setOf_isHypercubeIdealSOS (σ : Type*) [Fintype σ] (d : ℕ) :
    Convex ℝ {f : MvPolynomial σ ℝ | IsHypercubeIdealSOS d f} :=
  fun _ hf₁ _ hf₂ _ _ ha hb _ ↦ (hf₁.smul ha).add (hf₂.smul hb)

end ConstrainedHypercube

section HammingWeightCertificates

/-- Explicit `IsHypercubeIdealSOS 0` certificate for `hammingWeightPoly σ`. -/
theorem isHypercubeIdealSOS_hammingWeightPoly (σ : Type*) [Fintype σ] :
    IsHypercubeIdealSOS 0 (hammingWeightPoly σ) := by
  refine isHypercubeIdealSOS_iff.mpr ⟨∑ i : σ, X i ^ 2, fun _ ↦ -1,
    IsBoundedDegreeSOS.sum fun i _ ↦ isBoundedDegreeSOS_sq (by simp [totalDegree_X]),
    fun _ ↦ by rw [totalDegree_neg, totalDegree_one], ?_⟩
  rw [hammingWeightPoly_def, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit `IsHypercubeIdealSOS 0` certificate for `|σ| - hammingWeightPoly σ`. -/
theorem isHypercubeIdealSOS_card_sub_hammingWeightPoly (σ : Type*) [Fintype σ] :
    IsHypercubeIdealSOS 0 (C (Fintype.card σ : ℝ) - hammingWeightPoly σ) := by
  refine isHypercubeIdealSOS_iff.mpr ⟨∑ i : σ, (X i - 1) ^ 2, fun _ ↦ -1,
    IsBoundedDegreeSOS.sum fun i _ ↦ isBoundedDegreeSOS_sq <|
      (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp)),
    fun _ ↦ by rw [totalDegree_neg, totalDegree_one], ?_⟩
  rw [hammingWeightPoly_def, ← Finset.sum_add_distrib,
    show (C (Fintype.card σ : ℝ) : MvPolynomial σ ℝ) = ∑ _i : σ, (1 : MvPolynomial σ ℝ) by simp,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit `IsHypercubeIdealSOS 0` certificate for
`hammingWeightPoly σ * (|σ| - hammingWeightPoly σ)`. -/
theorem isHypercubeIdealSOS_hammingWeight_mul_card_sub (σ : Type*) [Fintype σ] :
    IsHypercubeIdealSOS 0
      (hammingWeightPoly σ * (C (Fintype.card σ : ℝ) - hammingWeightPoly σ)) := by
  let s₀ : MvPolynomial σ ℝ := (2 : ℝ)⁻¹ • ∑ i : σ, ∑ j : σ, (X i - X j) ^ 2
  have hs₀ : IsBoundedDegreeSOS 1 s₀ := IsBoundedDegreeSOS.smul (by norm_num) <|
    IsBoundedDegreeSOS.sum fun i _ ↦ IsBoundedDegreeSOS.sum fun j _ ↦ isBoundedDegreeSOS_sq <|
      (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
  refine isHypercubeIdealSOS_iff.mpr ⟨s₀, fun _ ↦ -C (Fintype.card σ : ℝ), hs₀,
    fun _ ↦ by rw [totalDegree_neg, totalDegree_C], ?_⟩
  have hsum : ∑ i : σ, ∑ j : σ, (X i - X j : MvPolynomial σ ℝ) ^ 2 =
      2 * C (Fintype.card σ : ℝ) * (∑ i : σ, X i ^ 2) - 2 * hammingWeightPoly σ ^ 2 := by
    simp_rw [show ∀ i j : σ, (X i - X j : MvPolynomial σ ℝ) ^ 2 =
        X i ^ 2 - 2 * X i * X j + X j ^ 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← map_natCast C (Fintype.card σ)]
    have h1 : ∑ i : σ, C (Fintype.card σ : ℝ) * (X i : MvPolynomial σ ℝ) ^ 2 =
        C (Fintype.card σ : ℝ) * ∑ i : σ, X i ^ 2 := by rw [Finset.mul_sum]
    have h2 : ∑ i : σ, ∑ j : σ, (2 * X i * X j : MvPolynomial σ ℝ) =
        2 * hammingWeightPoly σ ^ 2 := by
      rw [hammingWeightPoly_def, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]; ring
  have hhalf : (C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hexpand : s₀ = C (Fintype.card σ : ℝ) * (∑ i : σ, X i ^ 2) - hammingWeightPoly σ ^ 2 := by
    rw [show s₀ = C (2⁻¹ : ℝ) * ∑ i : σ, ∑ j : σ, (X i - X j) ^ 2 by
        simp only [s₀, smul_eq_C_mul], hsum, mul_sub,
      show C (2⁻¹ : ℝ) * (2 * C (Fintype.card σ : ℝ) * ∑ i : σ, X i ^ 2) =
        (C (2⁻¹ : ℝ) * 2) * (C (Fintype.card σ : ℝ) * ∑ i : σ, X i ^ 2) by ring,
      show C (2⁻¹ : ℝ) * (2 * hammingWeightPoly σ ^ 2) =
        (C (2⁻¹ : ℝ) * 2) * hammingWeightPoly σ ^ 2 by ring, hhalf, one_mul, one_mul]
  rw [hexpand, hammingWeightPoly_def]
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring

variable [Fintype σ]

/-- Lifting even-degree Markov–Lukács interval SOS certificates on `[0, |σ|]` to
`IsHypercubeIdealSOS d` via `hammingWeightPoly σ`. -/
theorem isHypercubeIdealSOS_aeval_hammingWeight_of_mem_intervalSOSCone {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone 0 (Fintype.card σ : ℝ) (2 * d + 2)) :
    IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) p) := by
  rw [show 2 * d + 2 = 2 * (d + 1) by omega, mem_intervalSOSCone_two_mul_succ_iff] at hp
  obtain ⟨s₀, s₁, hs₀, hs₁, rfl⟩ := hp
  simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero,
    sub_zero, algebraMap_eq]
  refine (isHypercubeIdealSOS_of_isBoundedDegreeSOS
    (aeval_hammingWeightPoly_isBoundedDegreeSOS hs₀)).add ?_
  simpa only [Nat.zero_add] using
    (isHypercubeIdealSOS_hammingWeight_mul_card_sub σ).mul_isBoundedDegreeSOS
      (aeval_hammingWeightPoly_isBoundedDegreeSOS hs₁)

/-- Lifting odd-degree Markov–Lukács interval SOS certificates on `[0, |σ|]` to
`IsHypercubeIdealSOS d` via `hammingWeightPoly σ`. -/
theorem isHypercubeIdealSOS_aeval_hammingWeight_of_mem_intervalSOSCone_odd {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone 0 (Fintype.card σ : ℝ) (2 * d + 1)) :
    IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) p) := by
  rw [mem_intervalSOSCone_two_mul_add_one_iff] at hp
  obtain ⟨s₀, s₁, hs₀, hs₁, rfl⟩ := hp
  simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero,
    sub_zero, algebraMap_eq]
  simpa only [Nat.zero_add] using
    ((isHypercubeIdealSOS_hammingWeightPoly σ).mul_isBoundedDegreeSOS
      (aeval_hammingWeightPoly_isBoundedDegreeSOS hs₀)).add
    ((isHypercubeIdealSOS_card_sub_hammingWeightPoly σ).mul_isBoundedDegreeSOS
      (aeval_hammingWeightPoly_isBoundedDegreeSOS hs₁))

/-- Any univariate polynomial of degree at most `2 * d + 2` nonnegative on `[0, |σ|]` lifts under
`Polynomial.aeval (hammingWeightPoly σ)` to `IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg {d : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 2 * d + 2)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) (Fintype.card σ : ℝ), 0 ≤ p.eval t) :
    IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) p) := by
  by_cases hne : Nonempty σ
  · exact isHypercubeIdealSOS_aeval_hammingWeight_of_mem_intervalSOSCone
      ((mem_intervalSOSCone_iff (Nat.cast_pos.mpr Fintype.card_pos)).mpr ⟨hdeg, hp⟩)
  · have hemp : IsEmpty σ := not_nonempty_iff.mp hne
    have hae : Polynomial.aeval (hammingWeightPoly σ) p = C (p.eval 0) := by
      rw [show hammingWeightPoly σ = 0 by simp [hammingWeightPoly_def],
        Polynomial.aeval_def, Polynomial.eval₂_at_zero, algebraMap_eq,
        Polynomial.coeff_zero_eq_eval_zero]
    rw [hae]; exact isHypercubeIdealSOS_C_of_nonneg d (hp 0 ⟨le_rfl, Nat.cast_nonneg _⟩)

end HammingWeightCertificates

end HypercubeCones

/-! ### Permutation symmetry and Reynolds symmetrization -/

section PermutationSymmetry

/-- The Reynolds permutation average `(|σ|!)⁻¹ • ∑ π : Equiv.Perm σ, MvPolynomial.rename π f`. -/
noncomputable def symmetrizePoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ((Fintype.card σ).factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm σ, MvPolynomial.rename π f

/-- Definitional formula for `Optimization.SumOfSquares.symmetrizePoly`. -/
lemma symmetrizePoly_def {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    symmetrizePoly σ f =
      ((Fintype.card σ).factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm σ, MvPolynomial.rename π f := rfl

/-- Reynolds symmetrization sends `0` to `0`. -/
@[simp] theorem symmetrizePoly_zero (σ : Type*) [Fintype σ] [DecidableEq σ] :
    symmetrizePoly σ (0 : MvPolynomial σ ℝ) = 0 := by simp [symmetrizePoly_def]

/-- Reynolds symmetrization is additive. -/
theorem symmetrizePoly_add {σ : Type*} [Fintype σ] [DecidableEq σ] (f g : MvPolynomial σ ℝ) :
    symmetrizePoly σ (f + g) = symmetrizePoly σ f + symmetrizePoly σ g := by
  simp only [symmetrizePoly_def, map_add, Finset.sum_add_distrib, smul_add]

/-- Reynolds symmetrization commutes with real scalar multiplication. -/
theorem symmetrizePoly_smul {σ : Type*} [Fintype σ] [DecidableEq σ] (c : ℝ)
    (f : MvPolynomial σ ℝ) : symmetrizePoly σ (c • f) = c • symmetrizePoly σ f := by
  rw [symmetrizePoly_def, symmetrizePoly_def]; simp_rw [map_smul, ← Finset.smul_sum]; rw [smul_comm]

/-- Reynolds symmetrization commutes with finite sums. -/
theorem symmetrizePoly_sum {σ ι : Type*} [Fintype σ] [DecidableEq σ] (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    symmetrizePoly σ (∑ k ∈ s, f k) = ∑ k ∈ s, symmetrizePoly σ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, symmetrizePoly_add, ih, Finset.sum_insert ha]

/-- Evaluating `symmetrizePoly σ f` at `x` equals the average of `eval (x ∘ π) f`. -/
theorem eval_symmetrizePoly {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → ℝ)
    (f : MvPolynomial σ ℝ) : eval x (symmetrizePoly σ f) =
      ((Fintype.card σ).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm σ, eval (x ∘ π) f := by
  rw [symmetrizePoly_def, smul_eq_C_mul, map_mul, eval_C, map_sum]
  exact congrArg (((Fintype.card σ).factorial : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun π _ ↦ eval_rename (⇑π) x f)

/-- Every `symmetrizePoly σ f` is invariant under all coordinate permutations `π : Equiv.Perm σ`. -/
theorem rename_symmetrizePoly {σ : Type*} [Fintype σ] [DecidableEq σ] (π : Equiv.Perm σ)
    (f : MvPolynomial σ ℝ) : MvPolynomial.rename π (symmetrizePoly σ f) = symmetrizePoly σ f := by
  rw [symmetrizePoly_def, map_smul, map_sum]; congr 1; simp_rw [rename_rename]
  have hcomp : ∀ τ : Equiv.Perm σ, (⇑π ∘ ⇑τ : σ → σ) = ⇑(π * τ) := fun _ ↦ rfl
  simp_rw [hcomp]; exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ ↦ rfl

/-- Reynolds symmetrization fixes any permutation-invariant polynomial. -/
theorem symmetrizePoly_of_forall_rename_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ ℝ} (hf : ∀ π : Equiv.Perm σ, MvPolynomial.rename π f = f) :
    symmetrizePoly σ f = f := by
  rw [symmetrizePoly_def]
  have hsum : ∑ π : Equiv.Perm σ, MvPolynomial.rename π f =
      ((Fintype.card σ).factorial : ℝ) • f := by
    rw [Finset.sum_congr rfl fun π _ ↦ hf π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'), one_smul]

/-- Reynolds symmetrization does not increase total degree. -/
theorem totalDegree_symmetrizePoly_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ ℝ) : (symmetrizePoly σ f).totalDegree ≤ f.totalDegree :=
  (totalDegree_smul_le _ _).trans (totalDegree_finset_sum_le Finset.univ _
    fun π _ ↦ totalDegree_rename_le π f)

/-- Reynolds symmetrization preserves `IsBoundedDegreeSOS d`. -/
theorem IsBoundedDegreeSOS.symmetrizePoly {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeSOS d p) :
    IsBoundedDegreeSOS d (symmetrizePoly σ p) := by
  rw [symmetrizePoly_def]
  exact IsBoundedDegreeSOS.smul (by positivity) (IsBoundedDegreeSOS.sum fun π _ ↦ hp.rename π)

/-- Variable bijections `e : σ ≃ τ` preserve `IsHypercubeIdealSOS d`. -/
theorem IsHypercubeIdealSOS.rename {σ τ : Type*} [Fintype σ] [Fintype τ] {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsHypercubeIdealSOS d f) (e : σ ≃ τ) :
    IsHypercubeIdealSOS d (MvPolynomial.rename e f) := by
  obtain ⟨s₀, r, hs₀, hr, rfl⟩ := isHypercubeIdealSOS_iff.mp hf
  refine isHypercubeIdealSOS_iff.mpr
    ⟨MvPolynomial.rename e s₀, fun j ↦ MvPolynomial.rename e (r (e.symm j)), hs₀.rename e,
      fun j ↦ (totalDegree_rename_le e _).trans (hr (e.symm j)), ?_⟩
  rw [map_add, map_sum]; congr 1; simp only [map_mul, map_sub, map_pow, rename_X]
  rw [← Equiv.sum_comp e fun j : τ ↦ MvPolynomial.rename e (r (e.symm j)) * (X j ^ 2 - X j)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Reynolds symmetrization preserves `IsHypercubeIdealSOS d`. -/
theorem IsHypercubeIdealSOS.symmetrizePoly {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsHypercubeIdealSOS d f) :
    IsHypercubeIdealSOS d (symmetrizePoly σ f) := by
  rw [symmetrizePoly_def]
  exact IsHypercubeIdealSOS.smul (by positivity) (IsHypercubeIdealSOS.sum fun π _ ↦ hf.rename π)

/-- **Permutation-Invariant Constrained Hypercube Symmetrization**: if `G` and `f` are
`Equiv.Perm σ`-invariant and `IsConstrainedHypercubeSOS G d f`, then `f` admits an equivariant
certificate `(s₀, s, r)` where `s₀` and `∑ g ∈ G, s g * g` are `Perm`-invariant,
`s (rename π g) = rename π (s g)`, and `r (π i) = rename π (r i)`. -/
theorem IsConstrainedHypercubeSOS.symmetrize_of_perm_invariant
    {σ : Type*} [Fintype σ] {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hG : ∀ π : Equiv.Perm σ, ∀ g ∈ G, MvPolynomial.rename π g ∈ G)
    (hf_inv : ∀ π : Equiv.Perm σ, MvPolynomial.rename π f = f)
    (hf : IsConstrainedHypercubeSOS G d f) :
    ∃ (s₀ : MvPolynomial σ ℝ) (s : MvPolynomial σ ℝ → MvPolynomial σ ℝ)
        (r : σ → MvPolynomial σ ℝ),
      IsBoundedDegreeSOS (constrainedHalfDeg G d) s₀ ∧
      (∀ g ∈ G, IsBoundedDegreeSOS d (s g)) ∧ (∀ i : σ, (r i).totalDegree ≤ 2 * d) ∧
      (∀ π : Equiv.Perm σ, MvPolynomial.rename π s₀ = s₀) ∧
      (∀ π : Equiv.Perm σ, ∀ g : MvPolynomial σ ℝ,
        s (MvPolynomial.rename π g) = MvPolynomial.rename π (s g)) ∧
      (∀ π : Equiv.Perm σ, ∀ i : σ, r (π i) = MvPolynomial.rename π (r i)) ∧
      (∀ π : Equiv.Perm σ, MvPolynomial.rename π (∑ g ∈ G, s g * g) = ∑ g ∈ G, s g * g) ∧
      f = s₀ + ∑ g ∈ G, s g * g + ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  obtain ⟨s₀, s, r, hs₀, hs, hr, heq⟩ := isConstrainedHypercubeSOS_iff.mp hf
  let nInv : ℝ := ((Fintype.card σ).factorial : ℝ)⁻¹
  let s₀' : MvPolynomial σ ℝ := symmetrizePoly σ s₀
  let s' : MvPolynomial σ ℝ → MvPolynomial σ ℝ :=
    fun g ↦ nInv • ∑ π : Equiv.Perm σ, MvPolynomial.rename π (s (MvPolynomial.rename (⇑π⁻¹) g))
  let r' : σ → MvPolynomial σ ℝ :=
    fun i ↦ nInv • ∑ π : Equiv.Perm σ, MvPolynomial.rename π (r (π⁻¹ i))
  have hs'_eq : ∀ π : Equiv.Perm σ, ∀ g : MvPolynomial σ ℝ,
      s' (MvPolynomial.rename π g) = MvPolynomial.rename π (s' g) := fun π g ↦ by
    simp only [s', map_smul, map_sum, rename_rename]; congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ ↦ ?_).symm
    have h1 : (⇑(Equiv.mulLeft π τ) : σ → σ) = ⇑π ∘ ⇑τ := rfl
    have h2 : (⇑(Equiv.mulLeft π τ)⁻¹ ∘ ⇑π : σ → σ) = ⇑τ⁻¹ := by ext x; simp [mul_inv_rev]
    rw [h1, h2]
  have hr'_eq : ∀ π : Equiv.Perm σ, ∀ i : σ, r' (π i) = MvPolynomial.rename π (r' i) :=
    fun π i ↦ by
      simp only [r', map_smul, map_sum, rename_rename]; congr 1
      refine (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ ↦ ?_).symm
      have h1 : (⇑(Equiv.mulLeft π τ) : σ → σ) = ⇑π ∘ ⇑τ := rfl
      have h2 : (Equiv.mulLeft π τ)⁻¹ (π i) = τ⁻¹ i := by
        change (π * τ)⁻¹ (π i) = τ⁻¹ i; simp [mul_inv_rev]
      rw [h1, h2]
  have hG_bij : ∀ π : Equiv.Perm σ, ∀ (F : MvPolynomial σ ℝ → MvPolynomial σ ℝ),
      ∑ g ∈ G, F (MvPolynomial.rename π g) = ∑ g ∈ G, F g := fun π F ↦
    Finset.sum_bij' (fun g _ ↦ MvPolynomial.rename π g) (fun g _ ↦ MvPolynomial.rename (⇑π⁻¹) g)
      (fun g hg ↦ hG π g hg) (fun g hg ↦ hG π⁻¹ g hg)
      (fun g _ ↦ by rw [rename_rename]; change MvPolynomial.rename (⇑(π⁻¹ * π)) g = g; simp)
      (fun g _ ↦ by rw [rename_rename]; change MvPolynomial.rename (⇑(π * π⁻¹)) g = g; simp)
      (fun _ _ ↦ rfl)
  have hsumG_inv : ∀ π : Equiv.Perm σ,
      MvPolynomial.rename π (∑ g ∈ G, s' g * g) = ∑ g ∈ G, s' g * g := fun π ↦ by
    rw [map_sum]; simp_rw [map_mul, ← hs'_eq π]; exact hG_bij π fun g ↦ s' g * g
  have hsumG_sym : ∑ g ∈ G, s' g * g = symmetrizePoly σ (∑ g ∈ G, s g * g) := by
    have hswap : ∑ g ∈ G, s' g * g = nInv • ∑ π : Equiv.Perm σ, ∑ g ∈ G,
        MvPolynomial.rename π (s (MvPolynomial.rename (⇑π⁻¹) g)) * g := by
      simp only [s', smul_mul_assoc, Finset.sum_mul, ← Finset.smul_sum]
      exact congrArg (nInv • ·) Finset.sum_comm
    rw [hswap, symmetrizePoly_def]; simp_rw [map_sum]
    refine congrArg (nInv • ·) (Finset.sum_congr rfl fun π _ ↦ ?_)
    rw [← hG_bij π (fun g ↦ MvPolynomial.rename π (s (MvPolynomial.rename (⇑π⁻¹) g)) * g)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_mul, rename_rename, show (⇑π⁻¹ ∘ ⇑π : σ → σ) = id from funext fun i ↦ by simp,
      rename_id_apply]
  have hsumI_sym : ∑ i : σ, r' i * (X i ^ 2 - X i) =
      symmetrizePoly σ (∑ i : σ, r i * (X i ^ 2 - X i)) := by
    have hswap : ∑ i : σ, r' i * (X i ^ 2 - X i) = nInv • ∑ π : Equiv.Perm σ, ∑ i : σ,
        MvPolynomial.rename π (r (π⁻¹ i)) * (X i ^ 2 - X i) := by
      simp only [r', smul_mul_assoc, Finset.sum_mul, ← Finset.smul_sum]
      exact congrArg (nInv • ·) Finset.sum_comm
    rw [hswap, symmetrizePoly_def]; simp_rw [map_sum]
    refine congrArg (nInv • ·) (Finset.sum_congr rfl fun π _ ↦ ?_)
    refine (Equiv.sum_comp π fun i ↦ MvPolynomial.rename π (r (π⁻¹ i)) * (X i ^ 2 - X i)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by simp [map_mul, map_sub, map_pow, rename_X])
  refine ⟨s₀', s', r', hs₀.symmetrizePoly, fun g hg ↦ IsBoundedDegreeSOS.smul (by positivity)
    (IsBoundedDegreeSOS.sum fun π _ ↦ (hs _ (hG π⁻¹ g hg)).rename π),
    fun i ↦ (totalDegree_smul_le _ _).trans (totalDegree_finset_sum_le Finset.univ _ fun π _ ↦
      (totalDegree_rename_le π _).trans (hr (π⁻¹ i))),
    fun π ↦ rename_symmetrizePoly π s₀, hs'_eq, hr'_eq, hsumG_inv, ?_⟩
  rw [hsumG_sym, hsumI_sym, ← symmetrizePoly_add, ← symmetrizePoly_add, ← heq,
    symmetrizePoly_of_forall_rename_eq hf_inv]

/-- Any two binary vectors in `{0, 1}^σ` with the same coordinate sum lie in the same
`Equiv.Perm σ`-orbit. -/
theorem exists_perm_of_isBinaryVec_of_sum_eq {σ : Type*} [Fintype σ] {x y : σ → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) (hy : PaperLib.UnitCommitment.IsBinaryVec y)
    (hsum : ∑ i : σ, x i = ∑ i : σ, y i) : ∃ π : Equiv.Perm σ, ∀ i : σ, y i = x (π i) := by
  classical
  have hsum_card : ∀ {z : σ → ℝ}, PaperLib.UnitCommitment.IsBinaryVec z →
      ∑ i : σ, z i = (Fintype.card {i : σ // z i = 1} : ℝ) := fun {z} hz ↦ by
    rw [Fintype.card_subtype, show ∑ i : σ, z i = ∑ i : σ, if z i = 1 then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun i _ ↦ by
        rcases (PaperLib.UnitCommitment.isBinaryVec_iff z).mp hz i with h0 | h1 <;> simp [*]]
    simp
  have hcard_pos : Fintype.card {i : σ // y i = 1} = Fintype.card {i : σ // x i = 1} :=
    Nat.cast_injective (by rw [← hsum_card hx, ← hsum_card hy, hsum])
  have hcard_neg : Fintype.card {i : σ // ¬ y i = 1} = Fintype.card {i : σ // ¬ x i = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_pos]
  let ePos := Fintype.equivOfCardEq hcard_pos; let eNeg := Fintype.equivOfCardEq hcard_neg
  let π : Equiv.Perm σ := (Equiv.sumCompl fun i : σ ↦ y i = 1).symm.trans
    ((Equiv.sumCongr ePos eNeg).trans (Equiv.sumCompl fun i : σ ↦ x i = 1))
  refine ⟨π, fun i ↦ ?_⟩
  by_cases hi : y i = 1
  · have hπ : π i = (ePos ⟨i, hi⟩).val := by
      simp only [π, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j : σ ↦ y j = 1) hi]; simp
    rw [hi, hπ, (ePos ⟨i, hi⟩).property]
  · have hy0 : y i = 0 := ((PaperLib.UnitCommitment.isBinaryVec_iff y).mp hy i).resolve_right hi
    have hπ : π i = (eNeg ⟨i, hi⟩).val := by
      simp only [π, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j : σ ↦ y j = 1) hi]; simp
    rw [hy0, hπ, ((PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx _).resolve_right (eNeg ⟨i,
      hi⟩).property]

/-- Every permutation-invariant polynomial takes equal values on binary vectors of the same
Hamming weight. -/
theorem eval_eq_of_perm_invariant_of_isBinaryVec_of_sum_eq {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} (hf : ∀ π : Equiv.Perm σ, MvPolynomial.rename π f = f)
    {x y : σ → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x)
      (hy : PaperLib.UnitCommitment.IsBinaryVec y)
    (hsum : ∑ i : σ, x i = ∑ i : σ, y i) : eval y f = eval x f := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isBinaryVec_of_sum_eq hx hy hsum
  rw [show y = x ∘ π from funext hπ, ← eval_rename (⇑π) x f, hf π]

end PermutationSymmetry

/-! ### Lee–Prakash–de Wolf–Yuen falling-factorial Hamming-weight theorem -/

section FallingFactorialHammingWeight

private lemma exists_hypercubeIdeal_sq_sub_self_finset {σ : Type*} [Fintype σ] :
    ∀ S : Finset σ, S.Nonempty → ∃ r : σ → MvPolynomial σ ℝ,
      (∀ i : σ, (r i).totalDegree ≤ 2 * (S.card - 1)) ∧
        (∏ a ∈ S, X a : MvPolynomial σ ℝ) ^ 2 - ∏ a ∈ S, X a = ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  intro S hS; induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨rT, hrT_deg, hrT_eq⟩ := ih hT
      let p : MvPolynomial σ ℝ := ∏ b ∈ T, X b
      have hp_deg : p.totalDegree ≤ T.card :=
        (totalDegree_finsetProd T _).trans (by simp [totalDegree_X])
      have hcard_pos : 1 ≤ T.card := Finset.one_le_card.mpr hT
      have hcard_ins : (insert a T).card - 1 = T.card := by
        rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      refine ⟨fun i ↦ X a ^ 2 * rT i + if i = a then p else 0, fun i ↦ ?_, ?_⟩
      · rw [hcard_ins]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · have hxa : (X a ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 := by simp [totalDegree_X_pow]
          have hrt := hrT_deg i; exact (totalDegree_mul _ _).trans (by omega)
        · split_ifs; exacts [hp_deg.trans (by omega), by simp]
      · rw [Finset.prod_insert ha,
          show (X a * p) ^ 2 - X a * p = X a ^ 2 * (p ^ 2 - p) + p * (X a ^ 2 - X a) by ring,
          hrT_eq, Finset.mul_sum]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact congrArg (· + p * (X a ^ 2 - X a)) (Finset.sum_congr rfl fun i _ ↦ by ring)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
      exact ⟨fun i ↦ if i = a then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> simp, by simp⟩

private lemma isHypercubeIdealSOS_prod_emb {σ : Type*} [Fintype σ] (k : ℕ) (hk : 1 ≤ k)
    (f : Fin k ↪ σ) : IsHypercubeIdealSOS (k - 1) (∏ t : Fin k, (X (f t) : MvPolynomial σ ℝ)) := by
  classical
  let S : Finset σ := Finset.univ.image f
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨r, hr_deg, hr_eq⟩ :=
    exists_hypercubeIdeal_sq_sub_self_finset S (by rw [← Finset.card_pos, hS_card]; omega)
  have hm_eq : (∏ t : Fin k, (X (f t) : MvPolynomial σ ℝ)) = ∏ a ∈ S, X a :=
    (Finset.prod_image fun x _ y _ hxy ↦ f.injective hxy).symm
  have hm_deg : (∏ a ∈ S, (X a : MvPolynomial σ ℝ)).totalDegree ≤ (k - 1) + 1 :=
    (totalDegree_finsetProd S _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
      simp [totalDegree_X]).trans (by simp [hS_card]; omega)
  refine isHypercubeIdealSOS_iff.mpr
    ⟨(∏ a ∈ S, X a) ^ 2, fun i ↦ -r i, isBoundedDegreeSOS_sq hm_deg, fun i ↦ ?_, ?_⟩
  · simpa only [totalDegree_neg, hS_card] using hr_deg i
  · rw [hm_eq]; simp only [neg_mul, Finset.sum_neg_distrib]; rw [← hr_eq]; ring

private def embSnocEquiv {σ : Type*} (k : ℕ) :
    (Fin (k + 1) ↪ σ) ≃ Σ f : Fin k ↪ σ, {j : σ // j ∉ Set.range f} where
  toFun g := ⟨Fin.Embedding.init g, g (Fin.last k), by
    rintro ⟨t, ht⟩; exact Fin.castSucc_ne_last t (g.injective ht)⟩
  invFun p := Fin.Embedding.snoc p.1 p.2.property
  left_inv g := by
    ext i; exact Fin.lastCases Fin.Embedding.snoc_last (fun _ ↦ Fin.Embedding.snoc_castSucc) i
  right_inv p := by
    rcases p with ⟨f, ⟨j, hj⟩⟩
    ext1 <;> [exact Fin.Embedding.init_snoc f hj; exact Fin.Embedding.snoc_last]

private noncomputable def embProdSum {σ : Type*} [Fintype σ] (k : ℕ) :
    MvPolynomial σ ℝ := ∑ f : Fin k ↪ σ, ∏ t : Fin k, X (f t)

private lemma embProdSum_mul_step {σ : Type*} [Fintype σ] (k : ℕ) :
    ∃ r : σ → MvPolynomial σ ℝ, (∀ i : σ, (r i).totalDegree ≤ k) ∧
      embProdSum k * (hammingWeightPoly σ - C (k : ℝ)) =
        embProdSum (k + 1) + ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  let coeffTerm : (Fin k ↪ σ) → Fin k → MvPolynomial σ ℝ :=
    fun f t₀ ↦ ∏ t ∈ Finset.univ.erase t₀, X (f t)
  let r : σ → MvPolynomial σ ℝ :=
    fun i ↦ ∑ f : Fin k ↪ σ, ∑ t₀ : Fin k, if f t₀ = i then coeffTerm f t₀ else 0
  have hr_deg : ∀ i : σ, (r i).totalDegree ≤ k := fun i ↦
    totalDegree_finset_sum_le Finset.univ _ fun f _ ↦ totalDegree_finset_sum_le Finset.univ _
      fun t₀ _ ↦ by
        split_ifs
        · exact (totalDegree_finsetProd _ _).trans <|
            (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by simp [totalDegree_X]).trans (by simp)
        · simp
  have hnext : embProdSum (k + 1) = ∑ f : Fin k ↪ σ, (∏ t : Fin k, X (f t)) *
      ∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∉ Set.range f), X j := by
    rw [embProdSum]
    refine (Fintype.sum_equiv (embSnocEquiv k) _
      (fun p ↦ (∏ t : Fin k, X (p.1 t)) * X p.2.val) fun g ↦ ?_).trans ?_
    · rw [Fin.prod_univ_castSucc]; rfl
    · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.mul_sum]
      exact (Finset.sum_subtype (Finset.univ.filter (fun j : σ ↦ j ∉ Set.range f))
        (by simp) (fun j ↦ (∏ t : Fin k, (X (f t) : MvPolynomial σ ℝ)) * X j)).symm
  have hsplit : ∀ f : Fin k ↪ σ, hammingWeightPoly σ - C (k : ℝ) =
      (∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∉ Set.range f), X j) +
        ∑ t₀ : Fin k, (X (f t₀) - 1) := fun f ↦ by
    have hsplit_sum : hammingWeightPoly σ =
        (∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∉ Set.range f), X j) +
          ∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∈ Set.range f), X j := by
      rw [hammingWeightPoly_def, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : σ ↦ j ∈ Set.range f)
        (fun j ↦ (X j : MvPolynomial σ ℝ))).symm
    have hsum_f : ∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∈ Set.range f),
        (X j : MvPolynomial σ ℝ) = ∑ t₀ : Fin k, X (f t₀) := by
      rw [show Finset.univ.filter (fun j : σ ↦ j ∈ Set.range f) = Finset.univ.image f by
          ext j; simp, Finset.sum_image fun x _ y _ hxy ↦ f.injective hxy]
    rw [hsplit_sum, hsum_f, show (C (k : ℝ) : MvPolynomial σ ℝ) = ∑ _t₀ : Fin k, 1 by simp,
      add_sub_assoc, Finset.sum_sub_distrib]
  have hmul : embProdSum k * (hammingWeightPoly σ - C (k : ℝ)) = embProdSum (k + 1) +
      ∑ f : Fin k ↪ σ, ∑ t₀ : Fin k, coeffTerm f t₀ * (X (f t₀) ^ 2 - X (f t₀)) := by
    rw [embProdSum, Finset.sum_mul]
    have hterm : ∀ f : Fin k ↪ σ,
        (∏ t : Fin k, (X (f t) : MvPolynomial σ ℝ)) * (hammingWeightPoly σ - C (k : ℝ)) =
          (∏ t : Fin k, X (f t)) *
            (∑ j ∈ Finset.univ.filter (fun j : σ ↦ j ∉ Set.range f), X j) +
          ∑ t₀ : Fin k, coeffTerm f t₀ * (X (f t₀) ^ 2 - X (f t₀)) := fun f ↦ by
      rw [hsplit f, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun t₀ _ ↦ ?_)
      have hprod_t₀ : (∏ t : Fin k, (X (f t) : MvPolynomial σ ℝ)) =
          coeffTerm f t₀ * X (f t₀) := by
        rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ
          (fun t ↦ (X (f t) : MvPolynomial σ ℝ)) (Finset.mem_univ t₀)).symm
      rw [hprod_t₀]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← hnext]
  refine ⟨r, hr_deg, ?_⟩; rw [hmul]; refine congrArg (embProdSum (k + 1) + ·) ?_
  have hsum_r : ∑ i : σ, r i * (X i ^ 2 - X i) = ∑ f : Fin k ↪ σ, ∑ t₀ : Fin k,
      ∑ i : σ, (if f t₀ = i then coeffTerm f t₀ else 0) * (X i ^ 2 - X i) := by
    simp_rw [r, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsum_r]; exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun t₀ _ ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma fallingFactorial_sub_embProdSum {σ : Type*} [Fintype σ] :
    ∀ k : ℕ, 1 ≤ k → ∃ r : σ → MvPolynomial σ ℝ, (∀ i : σ, (r i).totalDegree ≤ k - 1) ∧
      Polynomial.aeval (hammingWeightPoly σ)
          (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℝ))) =
        embProdSum k + ∑ i : σ, r i * (X i ^ 2 - X i) := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, fun _ ↦ by simp, ?_⟩
      simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, map_zero,
        sub_zero, Polynomial.aeval_X, embProdSum, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, hammingWeightPoly_def]
      exact (Fintype.sum_equiv Equiv.embeddingUnique
        (fun f : Fin 1 ↪ σ ↦ ∏ t : Fin 1, (X (f t) : MvPolynomial σ ℝ))
        (fun j : σ ↦ (X j : MvPolynomial σ ℝ))
        fun f ↦ by simp [Equiv.embeddingUnique]).symm
    | succ k =>
      obtain ⟨r₁, hr₁_deg, hr₁_eq⟩ := ih (by omega)
      obtain ⟨r₂, hr₂_deg, hr₂_eq⟩ := embProdSum_mul_step (σ := σ) (k + 1)
      have hprod : Polynomial.aeval (hammingWeightPoly σ)
            (∏ i ∈ Finset.range (k + 2), (Polynomial.X - Polynomial.C (i : ℝ))) =
          Polynomial.aeval (hammingWeightPoly σ)
            (∏ i ∈ Finset.range (k + 1), (Polynomial.X - Polynomial.C (i : ℝ))) *
              (hammingWeightPoly σ - C ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_range_succ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          algebraMap_eq]
      refine ⟨fun i ↦ r₁ i * (hammingWeightPoly σ - C ((k + 1 : ℕ) : ℝ)) + r₂ i, fun i ↦ ?_, ?_⟩
      · refine (totalDegree_add _ _).trans (max_le ?_ ((hr₂_deg i).trans (by omega)))
        have hw : (hammingWeightPoly σ - C ((k + 1 : ℕ) : ℝ)).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (totalDegree_hammingWeightPoly_le σ)
            (by rw [totalDegree_C]; exact zero_le_one))
        have := hr₁_deg i; exact (totalDegree_mul _ _).trans (by omega)
      · rw [hprod, hr₁_eq, add_mul, hr₂_eq, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
        exact congrArg (embProdSum (k + 2) + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **Lee–Prakash–de Wolf–Yuen Falling-Factorial Hamming-Weight Theorem**: for every `k : ℕ`, the
falling-factorial evaluation `∏ i ∈ range k, (|x| - i)` belongs to `IsHypercubeIdealSOS (k - 1)`.
-/
theorem isHypercubeIdealSOS_fallingFactorial_hammingWeight (σ : Type*) [Fintype σ] (k : ℕ) :
    IsHypercubeIdealSOS (k - 1) (Polynomial.aeval (hammingWeightPoly σ)
      (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℝ)))) := by
  classical
  cases k with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty, map_one] using isHypercubeIdealSOS_one 0
  | succ k =>
    obtain ⟨r, hr_deg, hr_eq⟩ := fallingFactorial_sub_embProdSum (σ := σ) (k + 1) (by omega)
    rw [hr_eq]
    exact (IsHypercubeIdealSOS.sum fun f _ ↦ isHypercubeIdealSOS_prod_emb (k + 1) (by omega) f).add
      (IsHypercubeIdealSOS.sum fun i _ ↦
        isHypercubeIdealSOS_ideal_mul ((hr_deg i).trans (by omega)) i)

end FallingFactorialHammingWeight

/-! ### Boolean complement involution -/

section ComplementInvolution

/-- The Boolean complement `ℝ`-algebra endomorphism `X i ↦ 1 - X i` on `MvPolynomial σ ℝ`. -/
noncomputable def complementSubst (σ : Type*) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun i : σ ↦ 1 - X i)

/-- Definitional formula for `Optimization.SumOfSquares.complementSubst`. -/
lemma complementSubst_def (σ : Type*) :
    complementSubst σ = aeval (fun i : σ ↦ 1 - X i) := rfl

/-- Action of `complementSubst` on coordinate variables `X i`. -/
@[simp, grind =] lemma complementSubst_X (σ : Type*) (i : σ) :
    complementSubst σ (X i) = 1 - X i := aeval_X _ i

/-- `complementSubst σ` is an involution as an `ℝ`-algebra endomorphism. -/
@[simp] theorem complementSubst_comp_self (σ : Type*) :
    (complementSubst σ).comp (complementSubst σ) = AlgHom.id ℝ (MvPolynomial σ ℝ) := by
  ext i; simp

/-- `complementSubst σ` is involutive as a function on `MvPolynomial σ ℝ`. -/
theorem complementSubst_involutive (σ : Type*) : Function.Involutive (complementSubst σ) :=
  fun f ↦ DFunLike.congr_fun (complementSubst_comp_self σ) f

/-- Evaluating `complementSubst σ f` at `x : σ → ℝ` equals evaluating `f` at `1 - x`. -/
@[simp] theorem eval_complementSubst (σ : Type*) (x : σ → ℝ) (f : MvPolynomial σ ℝ) :
    eval x (complementSubst σ f) = eval (1 - x) f := by
  have h : (eval x).comp (complementSubst σ).toRingHom = eval (1 - x) := by
    refine ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← algebraMap_eq,
        AlgHom.commutes, algebraMap_eq, eval_C, eval_C]
    · simp
  exact RingHom.congr_fun h f

/-- `complementSubst` does not increase total degree. -/
theorem totalDegree_complementSubst_le (σ : Type*) (f : MvPolynomial σ ℝ) :
    (complementSubst σ f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finset_sum_le f.support _ fun m hm ↦ ?_
  rw [monomial_eq, map_mul, map_finsuppProd, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans ?_
  refine (Finset.sum_le_sum (g := fun i ↦ m i) fun i _ ↦ ?_).trans (le_totalDegree hm)
  dsimp only; rw [map_pow, complementSubst_X]
  have h1 : (1 - X i : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by simp [totalDegree_X]))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) h1)

/-- `complementSubst` fixes each Boolean hypercube ideal generator `X i ^ 2 - X i`. -/
@[simp] theorem complementSubst_X_sq_sub_X (σ : Type*) (i : σ) :
    complementSubst σ (X i ^ 2 - X i) = X i ^ 2 - X i := by
  simp only [map_sub, map_pow, complementSubst_X]; ring

/-- `complementSubst` sends `hammingWeightPoly σ` to `|σ| - hammingWeightPoly σ`. -/
theorem complementSubst_hammingWeightPoly (σ : Type*) [Fintype σ] :
    complementSubst σ (hammingWeightPoly σ) =
      C (Fintype.card σ : ℝ) - hammingWeightPoly σ := by
  rw [hammingWeightPoly_def, map_sum]
  simp only [complementSubst_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← map_natCast C (Fintype.card σ)]

/-- `complementSubst` preserves `IsBoundedDegreeSOS d`. -/
theorem IsBoundedDegreeSOS.complementSubst {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) :
    IsBoundedDegreeSOS d (Optimization.SumOfSquares.complementSubst σ p) := by
  obtain ⟨k, h, hdeg, rfl⟩ := isBoundedDegreeSOS_iff.mp hp
  exact isBoundedDegreeSOS_iff.mpr
    ⟨k, fun j ↦ Optimization.SumOfSquares.complementSubst σ (h j),
      fun j ↦ (totalDegree_complementSubst_le σ (h j)).trans (hdeg j),
      by simp only [map_sum, map_pow]⟩

/-- `complementSubst` preserves `IsHypercubeIdealSOS d`. -/
theorem IsHypercubeIdealSOS.complementSubst {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℝ} (hf : IsHypercubeIdealSOS d f) :
    IsHypercubeIdealSOS d (Optimization.SumOfSquares.complementSubst σ f) := by
  obtain ⟨s₀, r, hs₀, hr, rfl⟩ := isHypercubeIdealSOS_iff.mp hf
  refine isHypercubeIdealSOS_iff.mpr
    ⟨Optimization.SumOfSquares.complementSubst σ s₀,
      fun i ↦ Optimization.SumOfSquares.complementSubst σ (r i),
      hs₀.complementSubst,
      fun i ↦ (totalDegree_complementSubst_le σ (r i)).trans (hr i), ?_⟩
  simp only [map_add, map_sum, map_mul, complementSubst_X_sq_sub_X]

/-- Substituting `|σ| - T` into a univariate polynomial whose `hammingWeightPoly` evaluation
lies in `IsHypercubeIdealSOS d` preserves membership in `IsHypercubeIdealSOS d`. -/
theorem IsHypercubeIdealSOS.aeval_hammingWeight_comp_card_sub {σ : Type*} [Fintype σ] {d : ℕ}
    {p : ℝ[X]} (hp : IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) p)) :
    IsHypercubeIdealSOS d
      (Polynomial.aeval (hammingWeightPoly σ)
        (p.comp (Polynomial.C (Fintype.card σ : ℝ) - Polynomial.X))) := by
  have heq : Polynomial.aeval (hammingWeightPoly σ)
        (p.comp (Polynomial.C (Fintype.card σ : ℝ) - Polynomial.X)) =
      Optimization.SumOfSquares.complementSubst σ
        (Polynomial.aeval (hammingWeightPoly σ) p) := by
    rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
      ← complementSubst_hammingWeightPoly σ,
      ← Polynomial.aeval_algHom_apply (Optimization.SumOfSquares.complementSubst σ)
        (hammingWeightPoly σ) p]
  rw [heq]
  exact hp.complementSubst

end ComplementInvolution

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive `Fin 2` witness: `|x|(|x| - 1)` belongs to `IsHypercubeIdealSOS 1`. -/
theorem isHypercubeIdealSOS_hammingWeight_mul_sub_one_fin_two :
    IsHypercubeIdealSOS 1 (hammingWeightPoly (Fin 2) * (hammingWeightPoly (Fin 2) - 1)) := by
  simpa [Finset.prod_range_succ] using isHypercubeIdealSOS_fallingFactorial_hammingWeight (Fin 2) 2

/-- Positive `Fin 2` complement witness: `(2 - |x|)(1 - |x|)` belongs to
`IsHypercubeIdealSOS 1` by Boolean complement lifting from `|x|(|x| - 1)`. -/
theorem isHypercubeIdealSOS_two_sub_mul_one_sub_hammingWeight_fin_two :
    IsHypercubeIdealSOS 1
      ((2 - hammingWeightPoly (Fin 2)) * (1 - hammingWeightPoly (Fin 2))) := by
  have hp : IsHypercubeIdealSOS 1
      (Polynomial.aeval (hammingWeightPoly (Fin 2))
        (Polynomial.X * (Polynomial.X - 1) : ℝ[X])) := by
    simpa only [map_mul, map_sub, Polynomial.aeval_X, map_one] using
      isHypercubeIdealSOS_hammingWeight_mul_sub_one_fin_two
  have h := hp.aeval_hammingWeight_comp_card_sub
  have heq : Polynomial.aeval (hammingWeightPoly (Fin 2))
        (((Polynomial.X * (Polynomial.X - 1) : ℝ[X])).comp
          (Polynomial.C (Fintype.card (Fin 2) : ℝ) - Polynomial.X)) =
      (2 - hammingWeightPoly (Fin 2)) * (1 - hammingWeightPoly (Fin 2)) := by
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      map_mul, map_sub, Polynomial.aeval_X, map_one, Fintype.card_fin, Nat.cast_ofNat, map_ofNat]
    ring
  exact heq ▸ h

/-- Negative `Fin 2` witness: `-(X 0 ^ 2 - X 0 + 1)` does not belong to `IsHypercubeIdealSOS 1`. -/
theorem not_isHypercubeIdealSOS_neg_ideal_sub_one_fin_two :
    ¬ IsHypercubeIdealSOS 1 (-(X (0 : Fin 2) ^ 2 - X 0 + 1)) := by
  intro h
  have hev := h.eval_nonneg
    (PaperLib.UnitCommitment.isBinaryVec_zero : PaperLib.UnitCommitment.IsBinaryVec (0 : Fin 2 → ℝ))
  simp only [map_neg, map_add, map_sub, map_pow, eval_X, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_self, map_one, zero_add] at hev
  norm_num at hev

/-- Positive `Fin 2` witness for `IsConstrainedHypercubeSOS`. -/
theorem isConstrainedHypercubeSOS_sum_ge_one_fin_two :
    IsConstrainedHypercubeSOS ({X (0 : Fin 2) + X 1 - 1} : Finset (MvPolynomial (Fin 2) ℝ)) 0
      (X 0 + X 1 - 1) := isConstrainedHypercubeSOS_of_mem 0 (Finset.mem_singleton_self _)

/-- Negative `Fin 2` witness for `IsConstrainedHypercubeSOS`: `X 0 - X 1` is not in
`IsConstrainedHypercubeSOS {X 0 + X 1 - 1} 1`. -/
theorem not_isConstrainedHypercubeSOS_X_zero_sub_X_one_fin_two :
    ¬ IsConstrainedHypercubeSOS ({X (0 : Fin 2) + X 1 - 1} : Finset (MvPolynomial (Fin 2) ℝ)) 1
      (X 0 - X 1) := by
  intro h
  have hbin : PaperLib.UnitCommitment.IsBinaryVec (![(0 : ℝ), 1]) :=
    (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr
    fun i ↦ by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hG : ∀ g ∈ ({X (0 : Fin 2) + X 1 - 1} : Finset (MvPolynomial (Fin 2) ℝ)),
      0 ≤ eval (![(0 : ℝ), 1]) g := fun g hg ↦ by rw [Finset.mem_singleton.mp hg]; simp
  have hev := h.eval_nonneg hbin hG
  simp only [map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hev; norm_num at hev

/-- Explicit `Fin 2` computation of Reynolds symmetrization on `X 0`. -/
theorem symmetrizePoly_X_zero_fin_two :
    symmetrizePoly (Fin 2) (X (0 : Fin 2)) = (2 : ℝ)⁻¹ • (X 0 + X 1) := by
  rw [symmetrizePoly_def, Fintype.card_fin, Nat.factorial_two, Nat.cast_ofNat]; congr 1
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.sum_pair (by decide)]; simp [rename_X]

end Witnesses

end Optimization.SumOfSquares
