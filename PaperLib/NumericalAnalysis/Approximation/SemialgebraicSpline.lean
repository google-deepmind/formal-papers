module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Basic.Real.Sign
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Semialgebraic Polynomial Splines

This module develops the foundational theory of multivariate semialgebraic polynomial splines
(DiPasquale, Sottile, and Sun, 2017; DiPasquale and Sottile, 2020):

1. **Semialgebraic sign partitions (`NumericalAnalysis.semialgSignCell`)**: sign cells
   `Π_θ = {x : σ → ℝ | ∀ i : Fin b, SignType.sign (eval x (π i)) = θ i}` induced by a finite
   tuple `π : Fin b → MvPolynomial σ ℝ`, pairwise disjointness, and partition of `σ → ℝ`.
2. **Semialgebraic polynomial splines (`NumericalAnalysis.IsSemialgebraicSpline`)**: continuous
   functions `f : (σ → ℝ) → ℝ` partitioned by polynomials of degree `≤ k` and restricting on each
   sign cell to a polynomial of degree `≤ k`. Includes degree monotonicity, partition refinement,
   algebraic closure under `+`, `-`, `•`, pointwise multiplication (`degree k + k'`), lattice
   operations `max`/`min`, and multivariate composition (`degree k * k'`).
3. **Non-vacuity and degree-separation witnesses**: explicit verification that `x ↦ max (x 0) 0`
   is a degree-`1` semialgebraic spline and not a degree-`0` semialgebraic spline.

## Main declarations

- `NumericalAnalysis.semialgSignCell`, `NumericalAnalysis.semialgSignCell_def`,
  `NumericalAnalysis.mem_semialgSignCell_iff`, `NumericalAnalysis.mem_semialgSignCell_self`,
  `NumericalAnalysis.semialgSignCell_pairwise_disjoint`,
  `NumericalAnalysis.iUnion_semialgSignCell`.
- `NumericalAnalysis.IsSemialgebraicSpline`, `NumericalAnalysis.isSemialgebraicSpline_def`,
  `NumericalAnalysis.isSemialgebraicSpline_iff`,
  `NumericalAnalysis.IsSemialgebraicSpline.continuous`,
  `NumericalAnalysis.IsSemialgebraicSpline.of_totalDegree_le`,
  `NumericalAnalysis.IsSemialgebraicSpline.mono`,
  `NumericalAnalysis.IsSemialgebraicSpline.refine`,
  `NumericalAnalysis.exists_common_semialgPartition`,
  `NumericalAnalysis.exists_tuple_semialgPartition`,
  `NumericalAnalysis.IsSemialgebraicSpline.add`,
  `NumericalAnalysis.IsSemialgebraicSpline.neg`,
  `NumericalAnalysis.IsSemialgebraicSpline.sub`,
  `NumericalAnalysis.IsSemialgebraicSpline.smul`,
  `NumericalAnalysis.IsSemialgebraicSpline.mul`,
  `NumericalAnalysis.IsSemialgebraicSpline.max`,
  `NumericalAnalysis.IsSemialgebraicSpline.min`,
  `NumericalAnalysis.IsSemialgebraicSpline.comp`.
- `NumericalAnalysis.isSemialgebraicSpline_relu_witness`,
  `NumericalAnalysis.not_isSemialgebraicSpline_zero_relu_witness`.

## References

* Zehua Lai, Lek-Heng Lim, Yucong Liu, *Attention is a smoothed cubic spline*, arXiv:2408.09624
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

open MvPolynomial

/-! ### Semialgebraic Sign Partitions -/

section SignPartition

variable {σ : Type*} {b : ℕ}

/-- The semialgebraic sign cell `Π_θ ⊆ σ → ℝ` associated to a finite family of multivariate
polynomials `π : Fin b → MvPolynomial σ ℝ` and a sign assignment `θ : Fin b → SignType`. -/
def semialgSignCell (π : Fin b → MvPolynomial σ ℝ) (θ : Fin b → SignType) : Set (σ → ℝ) :=
  {x : σ → ℝ | ∀ i : Fin b, SignType.sign (MvPolynomial.eval x (π i)) = θ i}

/-- Definitional expansion of `NumericalAnalysis.semialgSignCell`. -/
lemma semialgSignCell_def (π : Fin b → MvPolynomial σ ℝ) (θ : Fin b → SignType) :
    semialgSignCell π θ =
      {x : σ → ℝ | ∀ i : Fin b, SignType.sign (MvPolynomial.eval x (π i)) = θ i} :=
  rfl

/-- Membership characterization for `semialgSignCell`. -/
@[simp, grind =]
lemma mem_semialgSignCell_iff (π : Fin b → MvPolynomial σ ℝ) (θ : Fin b → SignType) (x : σ → ℝ) :
    x ∈ semialgSignCell π θ ↔ ∀ i : Fin b, SignType.sign (MvPolynomial.eval x (π i)) = θ i :=
  Iff.rfl

/-- Every point `x : σ → ℝ` belongs to its realized sign cell. -/
lemma mem_semialgSignCell_self (π : Fin b → MvPolynomial σ ℝ) (x : σ → ℝ) :
    x ∈ semialgSignCell π (fun i ↦ SignType.sign (MvPolynomial.eval x (π i))) :=
  fun _ ↦ rfl

/-- Distinct sign assignments yield disjoint semialgebraic sign cells. -/
theorem semialgSignCell_pairwise_disjoint (π : Fin b → MvPolynomial σ ℝ) :
    Pairwise fun θ₁ θ₂ ↦ Disjoint (semialgSignCell π θ₁) (semialgSignCell π θ₂) := by
  intro θ₁ θ₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  exact (hx₁ i).symm.trans (hx₂ i)

/-- The semialgebraic sign cells cover the entire ambient space `σ → ℝ`. -/
theorem iUnion_semialgSignCell (π : Fin b → MvPolynomial σ ℝ) :
    (⋃ θ : Fin b → SignType, semialgSignCell π θ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_semialgSignCell_iff, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ SignType.sign (MvPolynomial.eval x (π i)), fun _ ↦ rfl⟩

end SignPartition

/-! ### Polynomial Substitution Degree Bound -/

section PolySubst

private lemma totalDegree_aeval_le {σ τ : Type*} (g : τ → MvPolynomial σ ℝ) {k : ℕ}
    (hg : ∀ j, (g j).totalDegree ≤ k) (p : MvPolynomial τ ℝ) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree * k := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hmul : (MvPolynomial.C (p.coeff s) * s.prod fun j e ↦ g j ^ e).totalDegree ≤
      (MvPolynomial.C (p.coeff s)).totalDegree + (s.prod fun j e ↦ g j ^ e).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  rw [MvPolynomial.totalDegree_C, zero_add] at hmul
  refine hmul.trans ?_
  unfold Finsupp.prod
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s.support, (g j ^ s j).totalDegree
      ≤ ∑ j ∈ s.support, s j * (g j).totalDegree :=
        Finset.sum_le_sum fun j _ ↦ MvPolynomial.totalDegree_pow (g j) (s j)
    _ ≤ ∑ j ∈ s.support, s j * k :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (s j) (hg j)
    _ = (∑ j ∈ s.support, s j) * k := (Finset.sum_mul _ _ _).symm
    _ ≤ p.totalDegree * k := Nat.mul_le_mul_right k (MvPolynomial.le_totalDegree hs)

private lemma eval_aeval_eq {σ τ : Type*} (g : τ → MvPolynomial σ ℝ) (p : MvPolynomial τ ℝ)
    (x : σ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (g j)) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hring : ((MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial σ ℝ))) = RingHom.id ℝ := by
    ext r
    simp
  rw [hring]
  rfl

end PolySubst

/-! ### Semialgebraic Polynomial Splines -/

section Spline

variable {σ : Type*}

/-- A continuous function `f : (σ → ℝ) → ℝ` is a *semialgebraic polynomial spline of degree `≤ k`*
(`IsSemialgebraicSpline k f`) if there exists a finite family `π : Fin b → MvPolynomial σ ℝ` of
polynomials of total degree `≤ k` such that on every semialgebraic sign cell `semialgSignCell π θ`,
`f` agrees with some multivariate polynomial `ξ` of total degree `≤ k`. -/
def IsSemialgebraicSpline (k : ℕ) (f : (σ → ℝ) → ℝ) : Prop :=
  Continuous f ∧
    ∃ (b : ℕ) (π : Fin b → MvPolynomial σ ℝ),
      (∀ i : Fin b, (π i).totalDegree ≤ k) ∧
      ∀ θ : Fin b → SignType,
        ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
          ∀ x ∈ semialgSignCell π θ, f x = MvPolynomial.eval x ξ

/-- Definitional expansion of `NumericalAnalysis.IsSemialgebraicSpline`. -/
lemma isSemialgebraicSpline_def (k : ℕ) (f : (σ → ℝ) → ℝ) :
    IsSemialgebraicSpline k f =
      (Continuous f ∧
        ∃ (b : ℕ) (π : Fin b → MvPolynomial σ ℝ),
          (∀ i : Fin b, (π i).totalDegree ≤ k) ∧
          ∀ θ : Fin b → SignType,
            ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
              ∀ x ∈ semialgSignCell π θ, f x = MvPolynomial.eval x ξ) :=
  rfl

/-- Logical equivalence unfolding `NumericalAnalysis.IsSemialgebraicSpline`. -/
@[simp, grind =]
lemma isSemialgebraicSpline_iff (k : ℕ) (f : (σ → ℝ) → ℝ) :
    IsSemialgebraicSpline k f ↔
      Continuous f ∧
        ∃ (b : ℕ) (π : Fin b → MvPolynomial σ ℝ),
          (∀ i : Fin b, (π i).totalDegree ≤ k) ∧
          ∀ θ : Fin b → SignType,
            ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
              ∀ x ∈ semialgSignCell π θ, f x = MvPolynomial.eval x ξ :=
  Iff.rfl

/-- Every semialgebraic polynomial spline is continuous. -/
theorem IsSemialgebraicSpline.continuous {k : ℕ} {f : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) : Continuous f :=
  hf.1

/-- Every multivariate polynomial `p : MvPolynomial σ ℝ` of total degree `≤ k` defines a
semialgebraic polynomial spline of degree `≤ k` on the trivial (`b = 0`) partition. -/
theorem IsSemialgebraicSpline.of_totalDegree_le {k : ℕ} (p : MvPolynomial σ ℝ)
    (hp : p.totalDegree ≤ k) :
    IsSemialgebraicSpline k (fun x : σ → ℝ ↦ MvPolynomial.eval x p) := by
  refine ⟨MvPolynomial.continuous_eval p, 0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
  exact ⟨p, hp, fun _ _ ↦ rfl⟩

/-- Monotonicity of `IsSemialgebraicSpline` with respect to the degree bound `k ≤ k'`. -/
theorem IsSemialgebraicSpline.mono {k k' : ℕ} (hkk' : k ≤ k') {f : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) : IsSemialgebraicSpline k' f := by
  rcases hf with ⟨hcont, b, π, hπ, hpiece⟩
  refine ⟨hcont, b, π, fun i ↦ (hπ i).trans hkk', fun θ ↦ ?_⟩
  rcases hpiece θ with ⟨ξ, hξ, hxeq⟩
  exact ⟨ξ, hξ.trans hkk', hxeq⟩

/-- Partition refinement: appending finitely many polynomials `ρ : Fin c → MvPolynomial σ ℝ`
preserves the cellwise polynomial representation of degree `≤ k`. -/
theorem IsSemialgebraicSpline.refine {k b c : ℕ} {f : (σ → ℝ) → ℝ}
    {π : Fin b → MvPolynomial σ ℝ}
    (hpiece : ∀ θ : Fin b → SignType,
      ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
        ∀ x ∈ semialgSignCell π θ, f x = MvPolynomial.eval x ξ)
    (ρ : Fin c → MvPolynomial σ ℝ) :
    ∀ ψ : Fin (b + c) → SignType,
      ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
        ∀ x ∈ semialgSignCell (Fin.append π ρ) ψ, f x = MvPolynomial.eval x ξ := by
  intro ψ
  rcases hpiece (fun i ↦ ψ (Fin.castAdd c i)) with ⟨ξ, hξ, hxeq⟩
  refine ⟨ξ, hξ, fun x hx ↦ hxeq x fun i ↦ ?_⟩
  simpa [Fin.append_left] using hx (Fin.castAdd c i)

/-- Common partition for two semialgebraic splines of degrees `k` and `k'`. -/
theorem exists_common_semialgPartition {k k' : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k' g) :
    ∃ (b : ℕ) (π : Fin b → MvPolynomial σ ℝ),
      (∀ i : Fin b, (π i).totalDegree ≤ max k k') ∧
      (∀ θ : Fin b → SignType,
        ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
          ∀ x ∈ semialgSignCell π θ, f x = MvPolynomial.eval x ξ) ∧
      (∀ θ : Fin b → SignType,
        ∃ η : MvPolynomial σ ℝ, η.totalDegree ≤ k' ∧
          ∀ x ∈ semialgSignCell π θ, g x = MvPolynomial.eval x η) := by
  rcases hf with ⟨_, b₁, π₁, hπ₁, hfpiece⟩
  rcases hg with ⟨_, b₂, π₂, hπ₂, hgpiece⟩
  refine ⟨b₁ + b₂, Fin.append π₁ π₂, ?_, IsSemialgebraicSpline.refine hfpiece π₂, fun ψ ↦ ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [Fin.append_left] using (hπ₁ i₁).trans (le_max_left k k')
    · simpa [Fin.append_right] using (hπ₂ i₂).trans (le_max_right k k')
  · rcases hgpiece (fun i ↦ ψ (Fin.natAdd b₁ i)) with ⟨η, hη, hyeq⟩
    refine ⟨η, hη, fun x hx ↦ hyeq x fun i ↦ ?_⟩
    simpa [Fin.append_right] using hx (Fin.natAdd b₁ i)

/-- The sum of two degree-`k` semialgebraic splines is a degree-`k` semialgebraic spline. -/
theorem IsSemialgebraicSpline.add {k : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k g) :
    IsSemialgebraicSpline k (fun x ↦ f x + g x) := by
  rcases exists_common_semialgPartition hf hg with ⟨b, π, hπ, hfpiece, hgpiece⟩
  rw [max_self] at hπ
  refine ⟨hf.continuous.add hg.continuous, b, π, hπ, fun θ ↦ ?_⟩
  rcases hfpiece θ with ⟨ξ, hξ, hxeq⟩
  rcases hgpiece θ with ⟨η, hη, hyeq⟩
  refine ⟨ξ + η, (MvPolynomial.totalDegree_add ξ η).trans (max_le hξ hη), fun x hx ↦ ?_⟩
  simp [hxeq x hx, hyeq x hx]

/-- The negation of a degree-`k` semialgebraic spline is a degree-`k` semialgebraic spline. -/
theorem IsSemialgebraicSpline.neg {k : ℕ} {f : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) :
    IsSemialgebraicSpline k (fun x ↦ -f x) := by
  rcases hf with ⟨hcont, b, π, hπ, hfpiece⟩
  refine ⟨hcont.neg, b, π, hπ, fun θ ↦ ?_⟩
  rcases hfpiece θ with ⟨ξ, hξ, hxeq⟩
  refine ⟨-ξ, by simpa [MvPolynomial.totalDegree_neg] using hξ, fun x hx ↦ ?_⟩
  simp [hxeq x hx]

/-- The difference of two degree-`k` semialgebraic splines is a degree-`k` semialgebraic spline. -/
theorem IsSemialgebraicSpline.sub {k : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k g) :
    IsSemialgebraicSpline k (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves degree-`k` semialgebraic splines. -/
theorem IsSemialgebraicSpline.smul {k : ℕ} (c : ℝ) {f : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) :
    IsSemialgebraicSpline k (fun x ↦ c * f x) := by
  rcases hf with ⟨hcont, b, π, hπ, hfpiece⟩
  refine ⟨continuous_const.mul hcont, b, π, hπ, fun θ ↦ ?_⟩
  rcases hfpiece θ with ⟨ξ, hξ, hxeq⟩
  refine ⟨MvPolynomial.C c * ξ, ?_, fun x hx ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hξ)
  · simp [hxeq x hx]

/-- Pointwise multiplication of a degree-`k` semialgebraic spline and a degree-`k'` semialgebraic
spline yields a semialgebraic spline of degree `k + k'`. -/
theorem IsSemialgebraicSpline.mul {k k' : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k' g) :
    IsSemialgebraicSpline (k + k') (fun x ↦ f x * g x) := by
  rcases hf with ⟨hfcont, b₁, π₁, hπ₁, hfpiece⟩
  rcases hg with ⟨hgcont, b₂, π₂, hπ₂, hgpiece⟩
  refine ⟨hfcont.mul hgcont, b₁ + b₂, Fin.append π₁ π₂, ?_, fun ψ ↦ ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [Fin.append_left] using (hπ₁ i₁).trans (Nat.le_add_right k k')
    · simpa [Fin.append_right] using (hπ₂ i₂).trans (Nat.le_add_left k' k)
  · rcases hfpiece (fun i ↦ ψ (Fin.castAdd b₂ i)) with ⟨ξ, hξ, hxeq⟩
    rcases hgpiece (fun i ↦ ψ (Fin.natAdd b₁ i)) with ⟨η, hη, hyeq⟩
    refine ⟨ξ * η, (MvPolynomial.totalDegree_mul ξ η).trans (Nat.add_le_add hξ hη), fun x hx ↦ ?_⟩
    have hx₁ : x ∈ semialgSignCell π₁ (fun i ↦ ψ (Fin.castAdd b₂ i)) := fun i ↦ by
      simpa [Fin.append_left] using hx (Fin.castAdd b₂ i)
    have hx₂ : x ∈ semialgSignCell π₂ (fun i ↦ ψ (Fin.natAdd b₁ i)) := fun i ↦ by
      simpa [Fin.append_right] using hx (Fin.natAdd b₁ i)
    simp [hxeq x hx₁, hyeq x hx₂]

private lemma signType_card_eq_three : Fintype.card SignType = 3 := by decide

private lemma sign_eq_neg_iff_lt_zero (r : ℝ) : SignType.sign r = SignType.neg ↔ r < 0 := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · simp [hlt]
  · simp
  · rw [sign_pos hgt]
    simp [hgt.not_gt]

/-- Pointwise maximum of two degree-`k` semialgebraic splines is a degree-`k` semialgebraic
spline. -/
theorem IsSemialgebraicSpline.max {k : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k g) :
    IsSemialgebraicSpline k (fun x ↦ max (f x) (g x)) := by
  rcases exists_common_semialgPartition hf hg with ⟨b, π, hπ, hfpiece, hgpiece⟩
  rw [max_self] at hπ
  have hcard : Fintype.card (Fin b → SignType) = 3 ^ b := by
    rw [Fintype.card_fun, Fintype.card_fin, signType_card_eq_three]
  refine ⟨hf.continuous.max hg.continuous, b + 3 ^ b * 3 ^ b, ?_, ?_, ?_⟩
  · refine Fin.append π fun idx : Fin (3 ^ b * 3 ^ b) ↦ ?_
    let p := finProdFinEquiv.symm idx
    let θ₁ : Fin b → SignType := (Fintype.equivFin (Fin b → SignType)).symm (p.1.cast hcard.symm)
    let θ₂ : Fin b → SignType := (Fintype.equivFin (Fin b → SignType)).symm (p.2.cast hcard.symm)
    exact Classical.choose (hfpiece θ₁) - Classical.choose (hgpiece θ₂)
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun idx ↦ ?_) i
    · simpa [Fin.append_left] using hπ i₁
    · simp only [Fin.append_right]
      set p := finProdFinEquiv.symm idx
      set θ₁ : Fin b → SignType := (Fintype.equivFin (Fin b → SignType)).symm (p.1.cast hcard.symm)
      set θ₂ : Fin b → SignType := (Fintype.equivFin (Fin b → SignType)).symm (p.2.cast hcard.symm)
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (Classical.choose_spec (hfpiece θ₁)).1 (Classical.choose_spec (hgpiece θ₂)).1)
  · intro ψ
    let θ : Fin b → SignType := fun i ↦ ψ (Fin.castAdd (3 ^ b * 3 ^ b) i)
    let e := Fintype.equivFin (Fin b → SignType)
    let idx : Fin (3 ^ b * 3 ^ b) :=
      finProdFinEquiv ((e θ).cast hcard, (e θ).cast hcard)
    have hcell_idx : ∀ x,
        x ∈ semialgSignCell
          (Fin.append π fun idx' : Fin (3 ^ b * 3 ^ b) ↦
            let p := finProdFinEquiv.symm idx'
            let θ₁ : Fin b → SignType := e.symm (p.1.cast hcard.symm)
            let θ₂ : Fin b → SignType := e.symm (p.2.cast hcard.symm)
            Classical.choose (hfpiece θ₁) - Classical.choose (hgpiece θ₂)) ψ →
        SignType.sign (MvPolynomial.eval x
          (Classical.choose (hfpiece θ) - Classical.choose (hgpiece θ))) =
          ψ (Fin.natAdd b idx) := by
      intro x hx
      have h0 := hx (Fin.natAdd b idx)
      rw [Fin.append_right] at h0
      dsimp only [idx] at h0
      rw [finProdFinEquiv.symm_apply_apply] at h0
      dsimp only at h0
      rw [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply] at h0
      exact h0
    by_cases hsign : ψ (Fin.natAdd b idx) = SignType.neg
    · refine ⟨Classical.choose (hgpiece θ), (Classical.choose_spec (hgpiece θ)).1, fun x hx ↦ ?_⟩
      have hxθ : x ∈ semialgSignCell π θ := fun i ↦ by
        simpa [θ, Fin.append_left] using hx (Fin.castAdd (3 ^ b * 3 ^ b) i)
      have hdiff : SignType.sign (MvPolynomial.eval x
          (Classical.choose (hfpiece θ) - Classical.choose (hgpiece θ))) = SignType.neg :=
        (hcell_idx x hx).trans hsign
      rw [sign_eq_neg_iff_lt_zero, map_sub, sub_lt_zero] at hdiff
      dsimp only
      rw [(Classical.choose_spec (hfpiece θ)).2 x hxθ,
        (Classical.choose_spec (hgpiece θ)).2 x hxθ, max_eq_right hdiff.le]
    · refine ⟨Classical.choose (hfpiece θ), (Classical.choose_spec (hfpiece θ)).1, fun x hx ↦ ?_⟩
      have hxθ : x ∈ semialgSignCell π θ := fun i ↦ by
        simpa [θ, Fin.append_left] using hx (Fin.castAdd (3 ^ b * 3 ^ b) i)
      have hdiff : SignType.sign (MvPolynomial.eval x
          (Classical.choose (hfpiece θ) - Classical.choose (hgpiece θ))) ≠ SignType.neg := by
        rw [hcell_idx x hx]
        exact hsign
      have hge : 0 ≤ MvPolynomial.eval x
          (Classical.choose (hfpiece θ) - Classical.choose (hgpiece θ)) := by
        by_contra hlt
        push Not at hlt
        exact hdiff ((sign_eq_neg_iff_lt_zero _).mpr hlt)
      rw [map_sub, sub_nonneg] at hge
      dsimp only
      rw [(Classical.choose_spec (hfpiece θ)).2 x hxθ,
        (Classical.choose_spec (hgpiece θ)).2 x hxθ, max_eq_left hge]

/-- Pointwise minimum of two degree-`k` semialgebraic splines is a degree-`k` semialgebraic
spline. -/
theorem IsSemialgebraicSpline.min {k : ℕ} {f g : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) (hg : IsSemialgebraicSpline k g) :
    IsSemialgebraicSpline k (fun x ↦ Min.min (f x) (g x)) := by
  have h : (fun x ↦ Min.min (f x) (g x)) = fun x ↦ -Max.max (-f x) (-g x) := by
    funext x
    by_cases hfg : f x ≤ g x
    · rw [min_eq_left hfg, max_eq_left (neg_le_neg hfg), neg_neg]
    · push Not at hfg
      rw [min_eq_right hfg.le, max_eq_right (neg_le_neg hfg.le), neg_neg]
  rw [h]
  exact (hf.neg.max hg.neg).neg

/-- Finite common partition for a finite tuple `g : Fin m → (σ → ℝ) → ℝ` of degree-`k`
semialgebraic splines. -/
theorem exists_tuple_semialgPartition {k m : ℕ} {g : Fin m → (σ → ℝ) → ℝ}
    (hg : ∀ j : Fin m, IsSemialgebraicSpline k (g j)) :
    ∃ (b : ℕ) (π : Fin b → MvPolynomial σ ℝ),
      (∀ i : Fin b, (π i).totalDegree ≤ k) ∧
      ∀ (j : Fin m) (θ : Fin b → SignType),
        ∃ ξ : MvPolynomial σ ℝ, ξ.totalDegree ≤ k ∧
          ∀ x ∈ semialgSignCell π θ, g j x = MvPolynomial.eval x ξ := by
  induction m with
  | zero =>
    exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    rcases ih (fun j ↦ hg j.castSucc) with ⟨b₁, π₁, hπ₁, hpiece₁⟩
    rcases hg (Fin.last m) with ⟨_, b₂, π₂, hπ₂, hpiece₂⟩
    refine ⟨b₁ + b₂, Fin.append π₁ π₂, ?_, fun j ψ ↦ ?_⟩
    · intro i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa [Fin.append_left] using hπ₁ i₁
      · simpa [Fin.append_right] using hπ₂ i₂
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · rcases hpiece₂ (fun i ↦ ψ (Fin.natAdd b₁ i)) with ⟨ξ, hξ, hxeq⟩
        refine ⟨ξ, hξ, fun x hx ↦ hxeq x fun i ↦ ?_⟩
        simpa [Fin.append_right] using hx (Fin.natAdd b₁ i)
      · exact IsSemialgebraicSpline.refine (hpiece₁ j₀) π₂ ψ

/-- Multivariate composition of semialgebraic splines: if `g : Fin m → (σ → ℝ) → ℝ` consists of
degree-`k` semialgebraic splines and `f : (Fin m → ℝ) → ℝ` is a degree-`k'` semialgebraic spline,
then `x ↦ f (fun j ↦ g j x)` is a semialgebraic spline of degree `k * k'`. -/
theorem IsSemialgebraicSpline.comp {k k' m : ℕ} {g : Fin m → (σ → ℝ) → ℝ}
    {f : (Fin m → ℝ) → ℝ}
    (hg : ∀ j : Fin m, IsSemialgebraicSpline k (g j))
    (hf : IsSemialgebraicSpline k' f) :
    IsSemialgebraicSpline (k * k') (fun x ↦ f (fun j ↦ g j x)) := by
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · rcases hf with ⟨hfcont, c, ρ, hρ, hfpiece⟩
    have hcont : Continuous (fun x ↦ f (fun j ↦ g j x)) :=
      hfcont.comp (continuous_pi fun j ↦ (hg j).continuous)
    let θ₀ : Fin c → SignType := fun r ↦ SignType.sign (MvPolynomial.eval 0 (ρ r))
    rcases hfpiece θ₀ with ⟨ζ, hζ0, hζeq⟩
    have hζdeg : ζ.totalDegree = 0 := Nat.eq_zero_of_le_zero hζ0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hζdeg
    refine ⟨hcont, 0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
    refine ⟨MvPolynomial.C (ζ.coeff 0), by simp, fun x _ ↦ ?_⟩
    have hyθ : (fun j ↦ g j x) ∈ semialgSignCell ρ θ₀ := fun r ↦ by
      have hrdeg : (ρ r).totalDegree = 0 := Nat.eq_zero_of_le_zero (hρ r)
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hrdeg
      dsimp only [θ₀]
      rw [hrdeg, MvPolynomial.eval_C, MvPolynomial.eval_C]
    change f (fun j ↦ g j x) = MvPolynomial.eval x (MvPolynomial.C (ζ.coeff 0))
    rw [hζeq _ hyθ, hζdeg]
    simp
  · rcases exists_tuple_semialgPartition hg with ⟨b, π, hπ, hgpiece⟩
    rcases hf with ⟨hfcont, c, ρ, hρ, hfpiece⟩
    have hcont : Continuous (fun x ↦ f (fun j ↦ g j x)) :=
      hfcont.comp (continuous_pi fun j ↦ (hg j).continuous)
    let ξChoice : (Fin b → SignType) → Fin m → MvPolynomial σ ℝ :=
      fun θ j ↦ Classical.choose (hgpiece j θ)
    have hξ_deg : ∀ θ j, (ξChoice θ j).totalDegree ≤ k :=
      fun θ j ↦ (Classical.choose_spec (hgpiece j θ)).1
    have hξ_eq : ∀ θ j x, x ∈ semialgSignCell π θ → g j x = MvPolynomial.eval x (ξChoice θ j) :=
      fun θ j x hx ↦ (Classical.choose_spec (hgpiece j θ)).2 x hx
    let N := 3 ^ b
    have hcard : Fintype.card (Fin b → SignType) = N := by
      simp [N, signType_card_eq_three]
    let e := Fintype.equivFin (Fin b → SignType)
    let extra : Fin (N * c) → MvPolynomial σ ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      let θ := e.symm (p.1.cast hcard.symm)
      MvPolynomial.aeval (ξChoice θ) (ρ p.2)
    refine ⟨hcont, b + N * c, Fin.append π extra, ?_, fun ψ ↦ ?_⟩
    · intro i
      refine Fin.addCases (fun i₁ ↦ ?_) (fun idx ↦ ?_) i
      · simpa [Fin.append_left] using (hπ i₁).trans (Nat.le_mul_of_pos_right k hk')
      · simp only [Fin.append_right, extra]
        set p := finProdFinEquiv.symm idx
        set θ := e.symm (p.1.cast hcard.symm)
        have hdeg := (totalDegree_aeval_le (ξChoice θ) (hξ_deg θ) (ρ p.2)).trans
          (Nat.mul_le_mul_right k (hρ p.2))
        simpa [Nat.mul_comm] using hdeg
    · let θ : Fin b → SignType := fun i ↦ ψ (Fin.castAdd (N * c) i)
      let φ : Fin c → SignType := fun r ↦
        ψ (Fin.natAdd b (finProdFinEquiv ((e θ).cast hcard, r)))
      rcases hfpiece φ with ⟨ζ, hζ, hζeq⟩
      refine ⟨MvPolynomial.aeval (ξChoice θ) ζ, ?_, fun x hx ↦ ?_⟩
      · have hdeg := (totalDegree_aeval_le (ξChoice θ) (hξ_deg θ) ζ).trans
          (Nat.mul_le_mul_right k hζ)
        simpa [Nat.mul_comm] using hdeg
      · have hxθ : x ∈ semialgSignCell π θ := fun i ↦ by
          simpa [θ, Fin.append_left] using hx (Fin.castAdd (N * c) i)
        have hgx_eq : (fun j ↦ g j x) = fun j ↦ MvPolynomial.eval x (ξChoice θ j) := by
          funext j
          exact hξ_eq θ j x hxθ
        have hgxφ : (fun j ↦ g j x) ∈ semialgSignCell ρ φ := fun r ↦ by
          rw [hgx_eq]
          have h := hx (Fin.natAdd b (finProdFinEquiv ((e θ).cast hcard, r)))
          simp only [Fin.append_right, extra, Equiv.symm_apply_apply, Fin.cast_cast,
            Fin.cast_eq_self] at h
          rwa [eval_aeval_eq] at h
        change f (fun j ↦ g j x) = MvPolynomial.eval x (MvPolynomial.aeval (ξChoice θ) ζ)
        rw [hζeq _ hgxφ, eval_aeval_eq, ← hgx_eq]

end Spline

/-! ### Non-Vacuity and Degree-Separation Witnesses -/

section Witness

/-- Non-vacuity witness: the scalar ReLU function `x ↦ max (x 0) 0` on `Fin 1 → ℝ` is a
semialgebraic spline of degree `1`. -/
theorem isSemialgebraicSpline_relu_witness :
    IsSemialgebraicSpline 1 (fun x : Fin 1 → ℝ ↦ max (x 0) 0) := by
  have h1 : IsSemialgebraicSpline 1 (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.X 0)) :=
    IsSemialgebraicSpline.of_totalDegree_le _ (MvPolynomial.totalDegree_X (0 : Fin 1)).le
  have h0 : IsSemialgebraicSpline 1 (fun x : Fin 1 → ℝ ↦
      MvPolynomial.eval x (0 : MvPolynomial (Fin 1) ℝ)) :=
    IsSemialgebraicSpline.of_totalDegree_le 0 (by simp)
  have heq : (fun x : Fin 1 → ℝ ↦
      max (MvPolynomial.eval x (MvPolynomial.X 0))
        (MvPolynomial.eval x (0 : MvPolynomial (Fin 1) ℝ))) =
      fun x : Fin 1 → ℝ ↦ max (x 0) 0 := by
    funext x
    rw [MvPolynomial.eval_X, map_zero]
  rw [← heq]
  exact h1.max h0

/-- Degree-separation witness: the scalar ReLU function `x ↦ max (x 0) 0` is not a degree-`0`
semialgebraic spline (any degree-`0` polynomial is constant). -/
theorem not_isSemialgebraicSpline_zero_relu_witness :
    ¬ IsSemialgebraicSpline 0 (fun x : Fin 1 → ℝ ↦ max (x 0) 0) := by
  rintro ⟨_, b, π, hπ, hpiece⟩
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  let x₂ : Fin 1 → ℝ := fun _ ↦ 2
  have hsign : (fun i ↦ SignType.sign (MvPolynomial.eval x₁ (π i))) =
      fun i ↦ SignType.sign (MvPolynomial.eval x₂ (π i)) := by
    funext i
    have hdeg0 : (π i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hπ i)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    rw [hdeg0, MvPolynomial.eval_C, MvPolynomial.eval_C]
  let θ := fun i ↦ SignType.sign (MvPolynomial.eval x₁ (π i))
  rcases hpiece θ with ⟨ξ, hξ0, hxeq⟩
  have hξdeg : ξ.totalDegree = 0 := Nat.eq_zero_of_le_zero hξ0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hξdeg
  have h1 := hxeq x₁ (mem_semialgSignCell_self π x₁)
  have h2 := hxeq x₂ (by
    rw [mem_semialgSignCell_iff]
    intro i
    exact congrFun hsign.symm i)
  rw [hξdeg, MvPolynomial.eval_C] at h1 h2
  dsimp only [x₁, x₂] at h1 h2
  norm_num at h1 h2
  linarith

end Witness

end NumericalAnalysis
