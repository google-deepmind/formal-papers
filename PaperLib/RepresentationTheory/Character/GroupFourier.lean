module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.RepresentationTheory.Character.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Character

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Irreducible

/-!
# Operator-Valued Group Fourier Analysis and the Diaconis–Shahshahani Upper Bound

Finite-group convolution, operator-valued Fourier analysis, Schur matrix-entry orthogonality,
Fourier inversion and Plancherel identities, the Diaconis–Shahshahani upper-bound lemma (in
unitary, central/class-function, and abelian specializations), and the spectral correspondence for
right-invariant random-walk operators on finite groups.

## Main declarations

- `TauCeti.groupConv`, `TauCeti.groupConvPow`, `TauCeti.uniformProb`: finite-group convolution,
  iterated powers, uniform distribution, and `IsProbDist` / `ClassFunction.conv` compatibility.
- `TauCeti.fourierTransform`, `TauCeti.fourierTransform_groupConv`,
  `TauCeti.fourierTransform_groupConvPow`, `TauCeti.fourierTransform_uniform_eq_zero`,
  `TauCeti.fourierTransform_of_isConjInvariant`: operator-valued Fourier transform, convolution
  theorem, uniform vanishing, and Schur scalar evaluation.
- `TauCeti.schur_orthogonality_matrix_entry_of_isEmpty_equiv`,
  `TauCeti.schur_orthogonality_matrix_entry_self`,
  `TauCeti.schur_orthogonality_matrix_entry_unitary`, `TauCeti.fourier_inversion`,
  `TauCeti.plancherel_bilinear`, `TauCeti.fourierTransform_star_inv_eq_adjoint`,
  `TauCeti.plancherel_unitary`: Schur matrix-entry orthogonality, Fourier inversion, and Plancherel.
- `TauCeti.diaconis_shahshahani_upper_bound`, `TauCeti.diaconis_shahshahani_upper_bound_central`,
  `TauCeti.diaconis_shahshahani_upper_bound_abelian`: Diaconis–Shahshahani upper-bound lemma.
- `TauCeti.rightWalkMatrix`, `TauCeti.hasEigenvalue_rightWalkMatrix_of_fourierTransform`,
  `TauCeti.hasEigenvalue_rightWalkMatrix_iff_abelian`: random-walk operator eigenvalues.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace TauCeti

/-! ### 1. Finite-Group Convolution, Iterated Powers, and Uniform Distribution -/

section UniformProb
/-- The uniform probability distribution $U(x) = |G|^{-1}$ on a finite type $G$. -/
noncomputable def uniformProb (G : Type*) [Fintype G] : G → ℝ := fun _ ↦ (Fintype.card G : ℝ)⁻¹
variable {G : Type*} [Fintype G]
/-- Explicit definition of `TauCeti.uniformProb`. -/
theorem uniformProb_def : uniformProb G = fun _ ↦ (Fintype.card G : ℝ)⁻¹ := (rfl)

@[simp, grind =] theorem uniformProb_apply (x : G) : uniformProb G x = (Fintype.card G : ℝ)⁻¹ :=
  (rfl)

/-- The uniform distribution on a nonempty finite type is a probability distribution. -/
theorem isProbDist_uniformProb [Nonempty G] : ProbabilityTheory.IsProbDist (uniformProb G) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun _ ↦ inv_nonneg.mpr hpos.le, by simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']⟩

private lemma four_mul_tv_sq_le_card_mul_sum_sq (p : G → ℝ) :
    4 * ((1 / 2 : ℝ) * ∑ s : G, |p s - (Fintype.card G : ℝ)⁻¹|) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ s : G, (p s - (Fintype.card G : ℝ)⁻¹) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s : G ↦ |p s - (Fintype.card G : ℝ)⁻¹|)
  simp only [Finset.card_univ, sq_abs] at hcs
  exact (show 4 * ((1 / 2 : ℝ) * ∑ s : G, |p s - (Fintype.card G : ℝ)⁻¹|) ^ 2 =
    (∑ s : G, |p s - (Fintype.card G : ℝ)⁻¹|) ^ 2 by ring).trans_le hcs
end UniformProb

section GroupConv
variable {G R : Type*} [Group G] [Fintype G]
section Semiring
variable [Semiring R]
/-- Finite-group convolution $(f \star g)(x) = \sum_{y \in G} f(y)\,g(y^{-1} x)$ on $G$. -/
def groupConv (f g : G → R) : G → R := fun x ↦ ∑ y : G, f y * g (y⁻¹ * x)

/-- Explicit definition of `TauCeti.groupConv`. -/
theorem groupConv_def (f g : G → R) : groupConv f g = fun x ↦ ∑ y : G, f y * g (y⁻¹ * x) := (rfl)

@[simp, grind =] theorem groupConv_apply (f g : G → R) (x : G) :
    groupConv f g x = ∑ y : G, f y * g (y⁻¹ * x) := (rfl)

/-- Change-of-variables formula $(f \star g)(x) = \sum_{s \in G} f(x s^{-1})\,g(s)$. -/
theorem groupConv_eq_sum_mul_inv (f g : G → R) (x : G) :
    groupConv f g x = ∑ s : G, f (x * s⁻¹) * g s := by
  rw [groupConv_apply]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun y ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [show x * (y⁻¹ * x)⁻¹ = y by group]

/-- Associativity of finite-group convolution: $(f \star g) \star h = f \star (g \star h)$. -/
theorem groupConv_assoc (f g h : G → R) :
    groupConv (groupConv f g) h = groupConv f (groupConv g h) := by
  funext x; simp only [groupConv_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun y ↦ ?_
  simp only [Equiv.coe_mulLeft, mul_assoc]; rw [show (u⁻¹ * y)⁻¹ * (u⁻¹ * x) = y⁻¹ * x by group]

@[simp, grind =] theorem groupConv_add (f g h : G → R) :
    groupConv f (g + h) = groupConv f g + groupConv f h := by
  funext x; simp [groupConv_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem add_groupConv (f g h : G → R) :
    groupConv (f + g) h = groupConv f h + groupConv g h := by
  funext x; simp [groupConv_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem groupConv_zero (f : G → R) : groupConv f 0 = 0 := by funext x; simp

@[simp, grind =] theorem zero_groupConv (f : G → R) : groupConv 0 f = 0 := by funext x; simp

/-- Right identity law for finite-group convolution with `Pi.single 1 1`. -/
@[simp, grind =] theorem groupConv_pi_single_one [DecidableEq G] (f : G → R) :
    groupConv f (Pi.single 1 1) = f := by
  funext x; rw [groupConv_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Pi.single_eq_of_ne (fun h ↦ hyx (inv_mul_eq_one.mp h))]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Left identity law for finite-group convolution with `Pi.single 1 1`. -/
@[simp, grind =] theorem pi_single_one_groupConv [DecidableEq G] (f : G → R) :
    groupConv (Pi.single 1 1) f = f := by
  funext x; rw [groupConv_apply, Finset.sum_eq_single 1]
  · simp
  · intro y _ hy1; simp [Pi.single_eq_of_ne hy1]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Iterated convolution power $f^{\star k}$ on $G$, with $f^{\star 0} = \delta_{\{1\}}$. -/
def groupConvPow [DecidableEq G] (f : G → R) : ℕ → G → R
  | 0 => Pi.single 1 1
  | k + 1 => groupConv f (groupConvPow f k)

@[simp, grind =] theorem groupConvPow_zero [DecidableEq G] (f : G → R) :
    groupConvPow f 0 = Pi.single 1 1 := (rfl)

@[simp, grind =] theorem groupConvPow_succ [DecidableEq G] (f : G → R) (k : ℕ) :
    groupConvPow f (k + 1) = groupConv f (groupConvPow f k) := (rfl)

@[grind =] theorem groupConvPow_one [DecidableEq G] (f : G → R) : groupConvPow f 1 = f := by
  rw [groupConvPow_succ, groupConvPow_zero, groupConv_pi_single_one]

/-- Exponent addition law $f^{\star (m + n)} = f^{\star m} \star f^{\star n}$. -/
theorem groupConvPow_add [DecidableEq G] (f : G → R) (m n : ℕ) :
    groupConvPow f (m + n) = groupConv (groupConvPow f m) (groupConvPow f n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, groupConvPow_succ, groupConvPow_succ, ih, groupConv_assoc]

private lemma map_groupConvPow {S : Type*} [Semiring S] [DecidableEq G] (φ : R →+* S)
    (f : G → R) (k : ℕ) (x : G) : φ (groupConvPow f k x) = groupConvPow (φ ∘ f) k x := by
  induction k generalizing x with
  | zero =>
    rw [groupConvPow_zero, groupConvPow_zero]
    by_cases hx : x = 1 <;> [subst hx; skip] <;> simp [*]
  | succ k ih => simp [groupConvPow_succ, groupConv_apply, map_sum, map_mul, ih]
end Semiring

section CommSemiring
variable [CommSemiring R]
@[simp, grind =] theorem smul_groupConv (c : R) (f g : G → R) :
    groupConv (c • f) g = c • groupConv f g := by
  funext x; simp [groupConv_apply, Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem groupConv_smul (c : R) (f g : G → R) :
    groupConv f (c • g) = c • groupConv f g := by
  funext x; simp [groupConv_apply, Finset.mul_sum, mul_left_comm]

/-- On class functions, `TauCeti.groupConv` coincides with `TauCeti.ClassFunction.conv`. -/
theorem groupConv_eq_classFunction_conv (f₁ f₂ : ClassFunction R G) :
    groupConv f₁.val f₂.val = (ClassFunction.conv f₁ f₂).val := by
  funext x; rw [groupConv_apply, ClassFunction.conv_apply]

private lemma isConjInvariant_groupConvPow [DecidableEq G] {f : G → R}
    (hf : ∀ s t, f (t * s * t⁻¹) = f s) (k : ℕ) :
    ∀ s t, groupConvPow f k (t * s * t⁻¹) = groupConvPow f k s := by
  induction k with
  | zero =>
    intro s t; rw [groupConvPow_zero]
    by_cases hs : s = 1
    · subst hs; simp
    · have hne : t * s * t⁻¹ ≠ 1 := fun h ↦ hs (mul_left_cancel
        (by calc t * s = t * s * t⁻¹ * t := by group
              _ = t * 1 := by rw [h]; group))
      simp [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hne]
  | succ k ih =>
    intro s t; rw [groupConvPow_succ]
    have h := ClassFunction.mem_iff.mp
      (ClassFunction.conv ⟨f, ClassFunction.mem_iff.mpr hf⟩
        ⟨groupConvPow f k, ClassFunction.mem_iff.mpr ih⟩).property s t
    rwa [ClassFunction.conv_apply, ClassFunction.conv_apply] at h
end CommSemiring

section Probability
/-- Finite-group convolution preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_groupConv {μ ν : G → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hν : ProbabilityTheory.IsProbDist ν) :
    ProbabilityTheory.IsProbDist (groupConv μ ν) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ.nonneg y) (hν.nonneg _), ?_⟩
  simp only [groupConv_apply]; rw [Finset.sum_comm]
  calc ∑ y : G, ∑ x : G, μ y * ν (y⁻¹ * x)
      = ∑ y : G, μ y * ∑ z : G, ν z := Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.mul_sum]; congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun _ ↦ rfl
    _ = 1 := by simp [hν.sum_eq_one, hμ.sum_eq_one]

/-- Every iterated convolution power of a probability distribution is a probability distribution. -/
theorem isProbDist_groupConvPow [DecidableEq G] {ν : G → ℝ}
    (hν : ProbabilityTheory.IsProbDist ν) (k : ℕ) :
    ProbabilityTheory.IsProbDist (groupConvPow ν k) := by
  induction k with
  | zero => exact ProbabilityTheory.isProbDist_pi_single (1 : G)
  | succ k ih => exact isProbDist_groupConv hν ih

/-- Right absorption of the uniform distribution under convolution: $\nu \star U = U$. -/
theorem groupConv_uniformProb {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν) :
    groupConv ν (uniformProb G) = uniformProb G := by
  funext x; simp [groupConv_apply, ← Finset.sum_mul, hν.sum_eq_one]

/-- Left absorption of the uniform distribution under convolution: $U \star \nu = U$. -/
theorem uniformProb_groupConv {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν) :
    groupConv (uniformProb G) ν = uniformProb G := by
  funext x; rw [groupConv_apply]; simp only [uniformProb_apply, ← Finset.mul_sum]
  have hsum : ∑ y : G, ν (y⁻¹ * x) = ∑ z : G, ν z :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun _ ↦ rfl
  rw [hsum, hν.sum_eq_one, mul_one]
end Probability
end GroupConv

/-! ### 2. Operator-Valued Group Fourier Transform -/

section FourierTransform
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
private lemma exists_rep_ne_one_of_isEmpty_equiv_trivial [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible]
    (hne : IsEmpty (ρ.Equiv (Representation.trivial ℂ G ℂ))) : ∃ g : G, ρ g ≠ 1 := by
  by_contra hall; push Not at hall
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let U : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {v},
      apply_mem_toSubmodule := fun g _ hw ↦ by rw [hall g]; exact hw }
  have hUbot : U ≠ ⊥ := fun h ↦ hv (by
    have hmem : v ∈ U.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
    rwa [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem)
  have hspan : Submodule.span ℂ {v} = ⊤ := by
    simpa [U] using congrArg Subrepresentation.toSubmodule
        ((hρ.eq_bot_or_eq_top U).resolve_left hUbot)
  have hdim1 : Module.finrank ℂ V = 1 := by
    have hfin := finrank_span_singleton (K := ℂ) hv; rwa [hspan, finrank_top] at hfin
  have b : Module.Basis (Fin 1) ℂ V := (Module.finBasis ℂ V).reindex (finCongr hdim1)
  exact hne.elim (Representation.Equiv.mk
    (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)) fun g ↦ by ext w; simp [hall g])
variable [Fintype G]
/-- Operator-valued group Fourier transform $\widehat{f}(\rho) = \sum_{s \in G} f(s)\,\rho(s)$. -/
def fourierTransform (f : G → ℂ) (ρ : Representation ℂ G V) : V →ₗ[ℂ] V := ∑ s : G, f s • ρ s

/-- Explicit definition of `TauCeti.fourierTransform`. -/
theorem fourierTransform_def (f : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform f ρ = ∑ s : G, f s • ρ s := (rfl)

@[simp, grind =] theorem fourierTransform_apply (f : G → ℂ) (ρ : Representation ℂ G V) (v : V) :
    fourierTransform f ρ v = ∑ s : G, f s • ρ s v := by simp [fourierTransform_def]

@[simp, grind =] theorem fourierTransform_zero (ρ : Representation ℂ G V) :
    fourierTransform (0 : G → ℂ) ρ = 0 := by simp [fourierTransform_def]

@[simp, grind =] theorem fourierTransform_add (f g : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (f + g) ρ = fourierTransform f ρ + fourierTransform g ρ := by
  simp [fourierTransform_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem fourierTransform_smul (c : ℂ) (f : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (c • f) ρ = c • fourierTransform f ρ := by
  simp [fourierTransform_def, Finset.smul_sum, mul_smul]

@[simp, grind =] theorem fourierTransform_neg (f : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (-f) ρ = -fourierTransform f ρ := by
  simp [fourierTransform_def, Finset.sum_neg_distrib]

@[simp, grind =] theorem fourierTransform_sub (f g : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (f - g) ρ = fourierTransform f ρ - fourierTransform g ρ := by
  simp [sub_eq_add_neg]

/-- The Fourier transform of the point mass `Pi.single 1 1` is `LinearMap.id`. -/
@[simp, grind =] theorem fourierTransform_dirac_one [DecidableEq G] (ρ : Representation ℂ G V) :
    fourierTransform (Pi.single 1 1) ρ = LinearMap.id := by
  rw [fourierTransform_def, Finset.sum_eq_single 1]
  · simp [Module.End.one_eq_id]
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

@[simp, grind =] theorem fourierTransform_trivial (f : G → ℂ) :
    fourierTransform f (Representation.trivial ℂ G ℂ) = (∑ s : G, f s) • LinearMap.id := by
  apply LinearMap.ext; intro v; simp [fourierTransform_apply, Finset.sum_mul]

/-- **Convolution theorem**: $\widehat{f \star g}(\rho) = \widehat{f}(\rho) \circ
\widehat{g}(\rho)$. -/
theorem fourierTransform_groupConv (f g : G → ℂ) (ρ : Representation ℂ G V) :
    fourierTransform (groupConv f g) ρ = fourierTransform f ρ ∘ₗ fourierTransform g ρ := by
  ext v
  have hlhs : fourierTransform (groupConv f g) ρ v =
      ∑ y : G, ∑ s : G, f y • (g (y⁻¹ * s) • ρ s v) := by
    rw [fourierTransform_apply]; simp_rw [groupConv_apply, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  have hrhs : (fourierTransform f ρ ∘ₗ fourierTransform g ρ) v =
      ∑ y : G, ∑ z : G, f y • (g z • ρ (y * z) v) := by
    simp only [LinearMap.comp_apply, fourierTransform_apply, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
      rw [smul_comm, ← mul_apply_eq_comp, ← map_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun s ↦ ?_
  simp only [Equiv.coe_mulLeft]; rw [show y * (y⁻¹ * s) = s by group]

/-- **Iterated convolution theorem**: $\widehat{f^{\star k}}(\rho) = \widehat{f}(\rho)^k$. -/
theorem fourierTransform_groupConvPow [DecidableEq G] (f : G → ℂ)
    (ρ : Representation ℂ G V) (k : ℕ) :
    fourierTransform (groupConvPow f k) ρ = (fourierTransform f ρ) ^ k := by
  induction k with
  | zero => rw [groupConvPow_zero, fourierTransform_dirac_one, pow_zero, Module.End.one_eq_id]
  | succ k ih =>
    rw [groupConvPow_succ, fourierTransform_groupConv, ih, pow_succ', Module.End.mul_eq_comp]

private lemma trace_comp_fourierTransform (f : G → ℂ) (ρ : Representation ℂ G V) (s : G) :
    LinearMap.trace ℂ V (ρ s⁻¹ ∘ₗ fourierTransform f ρ) =
      ∑ t : G, f t * ρ.character (s⁻¹ * t) := by
  rw [fourierTransform_def, ← Module.End.mul_eq_comp, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_smul_comm, ← map_mul, map_smul, smul_eq_mul]; rfl

/-- **Group-sum vanishing on a nontrivial irreducible representation**: if $\rho$ is a
finite-dimensional irreducible complex representation with $\exists g \in G,\; \rho(g) \neq 1$, then
$\sum_{s \in G} \rho(s) = 0$. -/
theorem sum_rep_eq_zero_of_isIrreducible [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hnt : ∃ g : G, ρ g ≠ 1) :
    (∑ s : G, ρ s) = 0 := by
  let S : V →ₗ[ℂ] V := ∑ s : G, ρ s
  have hcomm : ∀ g : G, ∀ v : V, S (ρ g v) = ρ g (S v) := fun g v ↦ by
    simp only [S, LinearMap.sum_apply, map_sum]
    exact (Fintype.sum_equiv (Equiv.mulRight g) _ (fun t ↦ ρ t v) fun s ↦ by
      simp [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]).trans
        (Fintype.sum_equiv (Equiv.mulLeft g) _ (fun t ↦ ρ t v) fun s ↦ by
          simp [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp]).symm
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) S hcomm
  have hS : S = c • LinearMap.id := LinearMap.ext hc
  obtain ⟨g, hg⟩ := hnt
  have hρgS : ρ g ∘ₗ S = S := by
    ext v; simp only [S, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ (fun t ↦ ρ t v) fun s ↦ by
      simp [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp]
  have hc0 : c = 0 := by
    by_contra hne; apply hg; ext v
    have hv := LinearMap.congr_fun hρgS v; rw [hS] at hv
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hv
    exact smul_right_injective V hne hv
  simpa [S, hc0] using hS

/-- **Uniform vanishing lemma**: the Fourier transform of the uniform distribution vanishes on
every finite-dimensional irreducible complex representation with $\exists g \in G,\; \rho(g) \neq
1$. -/
theorem fourierTransform_uniform_eq_zero [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hnt : ∃ g : G, ρ g ≠ 1) :
    fourierTransform (fun _ ↦ (Fintype.card G : ℂ)⁻¹) ρ = 0 := by
  rw [fourierTransform_def, ← Finset.smul_sum, sum_rep_eq_zero_of_isIrreducible ρ hnt, smul_zero]

/-- **Uniform vanishing lemma (inequivalence form)**: if $\rho$ is not equivalent to
`Representation.trivial ℂ G ℂ`, then the uniform Fourier transform vanishes at $\rho$. -/
theorem fourierTransform_uniform_eq_zero_of_isEmpty_equiv_trivial [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hne : IsEmpty (ρ.Equiv (Representation.trivial ℂ G ℂ))) :
    fourierTransform (fun _ ↦ (Fintype.card G : ℂ)⁻¹) ρ = 0 :=
  fourierTransform_uniform_eq_zero ρ (exists_rep_ne_one_of_isEmpty_equiv_trivial ρ hne)

/-- **Schur scalar formula for conjugation-invariant functions**: if $f(t s t^{-1}) = f(s)$ and
$\rho$ is finite-dimensional irreducible over $\mathbb{C}$, then
$\widehat{f}(\rho) = \frac{\sum_{s \in G} f(s)\,\chi_\rho(s)}{\dim_{\mathbb{C}} V}\cdot
\mathrm{id}_V$. -/
theorem fourierTransform_of_isConjInvariant [FiniteDimensional ℂ V]
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s)
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    fourierTransform f ρ =
      ((∑ s : G, f s * ρ.character s) / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  have hcomm : ∀ g : G, ∀ v : V,
      fourierTransform f ρ (ρ g v) = ρ g (fourierTransform f ρ v) := fun g v ↦ by
    simp only [fourierTransform_apply, map_sum, map_smul]
    refine Fintype.sum_equiv ((Equiv.mulLeft g⁻¹).trans (Equiv.mulRight g)) _ _ fun s ↦ ?_
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
    have hconj : f (g⁻¹ * s * g) = f s := by simpa only [inv_inv] using hf s g⁻¹
    rw [hconj, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
      show s * g = g * (g⁻¹ * s * g) by group]
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ)
    (fourierTransform f ρ) hcomm
  have hF : fourierTransform f ρ = c • LinearMap.id := LinearMap.ext hc
  have htr1 : LinearMap.trace ℂ V (fourierTransform f ρ) = c * (Module.finrank ℂ V : ℂ) := by
    rw [hF, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace ℂ V (fourierTransform f ρ) = ∑ s : G, f s * ρ.character s := by
    simpa [inv_one, map_one, Module.End.one_eq_id] using trace_comp_fourierTransform f ρ 1
  rw [hF, eq_div_of_mul_eq hρ.natCast_finrank_ne_zero (htr1.symm.trans htr2)]
end FourierTransform

/-! ### 3. Schur Matrix-Entry Orthogonality, Fourier Inversion, and Plancherel -/

section SchurMatrixOrthogonality
variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private lemma conj_sum_intertwines (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (T : V →ₗ[ℂ] W) (g : G) (v : V) :
    (∑ s : G, σ s ∘ₗ T ∘ₗ ρ s⁻¹) (ρ g v) = σ g ((∑ s : G, σ s ∘ₗ T ∘ₗ ρ s⁻¹) v) := by
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun s ↦ ?_).symm
  simp only [Equiv.coe_mulLeft]
  have h1 : ρ (g * s)⁻¹ (ρ g v) = ρ s⁻¹ v := by
    rw [← mul_apply_eq_comp, ← map_mul, show (g * s)⁻¹ * g = s⁻¹ by group]
  rw [h1, map_mul, mul_apply_eq_comp]

private lemma sum_comp_comp_inv_eq_zero_of_isEmpty_equiv
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (hne : IsEmpty (ρ.Equiv σ)) (T : V →ₗ[ℂ] W) :
    (∑ s : G, σ s ∘ₗ T ∘ₗ ρ s⁻¹) = 0 := by
  let f : Representation.IntertwiningMap ρ σ :=
    (∑ s : G, σ s ∘ₗ T ∘ₗ ρ s⁻¹).intertwiningMap_of_isIntertwiningMap ρ σ
      (conj_sum_intertwines ρ σ T)
  have hf0 : f = 0 := by
    by_contra hfne
    exact hne.elim (f.ofBijective
      ⟨(Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hfne,
       (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hfne⟩)
  exact congrArg Representation.IntertwiningMap.toLinearMap hf0

/-- **Schur matrix-entry orthogonality for inequivalent irreducibles (arbitrary bases)**:
$\sum_{s \in G} (\sigma(s))_{a, b'}\,(\rho(s^{-1}))_{c', d'} = 0$. -/
theorem schur_orthogonality_matrix_entry_of_isEmpty_equiv
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (hne : IsEmpty (ρ.Equiv σ))
    (b : Module.Basis κ₁ ℂ V) (c : Module.Basis κ₂ ℂ W) (a b' : κ₂) (c' d' : κ₁) :
    ∑ s : G, LinearMap.toMatrix c c (σ s) a b' * LinearMap.toMatrix b b (ρ s⁻¹) c' d' = 0 := by
  let T : V →ₗ[ℂ] W := (b.coord c').smulRight (c b')
  have hentry := congrArg (fun L : V →ₗ[ℂ] W ↦ c.repr (L (b d')) a)
    (sum_comp_comp_inv_eq_zero_of_isEmpty_equiv ρ σ hne T)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, LinearMap.zero_apply,
    map_zero, zero_apply, FunLike.coe_sum, Finset.sum_apply] at hentry
  rw [← hentry]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hT : T (ρ s⁻¹ (b d')) = LinearMap.toMatrix b b (ρ s⁻¹) c' d' • c b' := by
    simp [T, LinearMap.toMatrix_apply]
  rw [hT, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← LinearMap.toMatrix_apply, mul_comm]
variable [FiniteDimensional ℂ V]
private lemma card_inv_smul_sum_conj_eq_trace_div_finrank
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] (T : V →ₗ[ℂ] V) :
    ((Fintype.card G : ℂ)⁻¹ : ℂ) • (∑ s : G, ρ s ∘ₗ T ∘ₗ ρ s⁻¹) =
      (LinearMap.trace ℂ V T / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  let S : V →ₗ[ℂ] V := ∑ s : G, ρ s ∘ₗ T ∘ₗ ρ s⁻¹
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) S
    (conj_sum_intertwines ρ ρ T)
  have hS : S = c • LinearMap.id := LinearMap.ext hc
  have htrS : LinearMap.trace ℂ V S = (Fintype.card G : ℂ) * LinearMap.trace ℂ V T := by
    simp only [S, map_sum]
    have hterm : ∀ s : G, LinearMap.trace ℂ V (ρ s ∘ₗ T ∘ₗ ρ s⁻¹) = LinearMap.trace ℂ V T :=
      fun s ↦ by rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm,
        mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    simp [hterm]
  have htrc : LinearMap.trace ℂ V S = c * (Module.finrank ℂ V : ℂ) := by
    rw [hS, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := hρ.natCast_finrank_ne_zero
  have hce : (Fintype.card G : ℂ)⁻¹ * c = LinearMap.trace ℂ V T / (Module.finrank ℂ V : ℂ) := by
    have h1 := htrc.symm.trans htrS
    field_simp [hG, hdim]; linear_combination h1
  change ((Fintype.card G : ℂ)⁻¹ : ℂ) • S = _
  rw [hS, smul_smul, hce]

/-- **Schur matrix-entry orthogonality for a single irreducible (arbitrary basis)**:
$|G|^{-1} \sum_{s \in G} (\rho(s))_{a, c}\,(\rho(s^{-1}))_{d, b'} =
\delta_{a, b'}\,\delta_{c, d}\,(\dim_{\mathbb{C}} V)^{-1}$. -/
theorem schur_orthogonality_matrix_entry_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (b : Module.Basis κ ℂ V) (a c d b' : κ) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ s : G, LinearMap.toMatrix b b (ρ s) a c * LinearMap.toMatrix b b (ρ s⁻¹) d b' =
      if a = b' ∧ c = d then (Module.finrank ℂ V : ℂ)⁻¹ else 0 := by
  let T : V →ₗ[ℂ] V := (b.coord d).smulRight (b c)
  have htrT : LinearMap.trace ℂ V T = if c = d then 1 else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace]
    have hdiag : ∀ x : κ, Matrix.diag (LinearMap.toMatrix b b T) x =
        if x = c ∧ x = d then 1 else 0 := fun x ↦ by
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, T, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, map_smul, smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases hxc : x = c <;> by_cases hxd : x = d <;> simp [hxc, hxd, eq_comm]
    simp_rw [hdiag]
    by_cases hcd : c = d
    · subst hcd; simp
    · rw [ite_eq_right hcd]
      exact Finset.sum_eq_zero fun x _ ↦ by
        simp [show ¬ (x = c ∧ x = d) from fun ⟨h1, h2⟩ ↦ hcd (h1.symm.trans h2)]
  have hentry := congrArg (fun L : V →ₗ[ℂ] V ↦ b.repr (L (b b')) a)
    (card_inv_smul_sum_conj_eq_trace_div_finrank ρ T)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_smul, map_sum, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, htrT] at hentry
  have hlhs : ∑ s : G, LinearMap.toMatrix b b (ρ s) a c * LinearMap.toMatrix b b (ρ s⁻¹) d b' =
      ∑ s : G, (b.repr (ρ s (T (ρ s⁻¹ (b b'))))) a := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hT : T (ρ s⁻¹ (b b')) = LinearMap.toMatrix b b (ρ s⁻¹) d b' • b c := by
      simp [T, LinearMap.toMatrix_apply]
    rw [hT, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← LinearMap.toMatrix_apply, mul_comm]
  rw [hlhs, hentry]
  by_cases hab : a = b' <;> by_cases hcd : c = d <;> simp [hab, hcd, one_div]
end SchurMatrixOrthogonality

section UnitarySchur
variable {G : Type*} [Group G]
private lemma adjoint_rep_eq_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (s : G) : (ρ s).adjoint = ρ s⁻¹ := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; intro u v
  have h := hunit s (ρ s⁻¹ u) v
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

private lemma toMatrix_rep_inv_eq_star {V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype κ] [DecidableEq κ]
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (b : OrthonormalBasis κ ℂ V) (s : G) (c d : κ) :
    LinearMap.toMatrix b.toBasis b.toBasis (ρ s⁻¹) d c =
      star (LinearMap.toMatrix b.toBasis b.toBasis (ρ s) c d) := by
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis (ρ s⁻¹) d c = ⟪b d, ρ s⁻¹ (b c)⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have h2 : LinearMap.toMatrix b.toBasis b.toBasis (ρ s) c d = ⟪b c, ρ s (b d)⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rw [h1, h2, ← adjoint_rep_eq_inv ρ hunit s, LinearMap.adjoint_inner_right,
    ← inner_conj_symm, RCLike.star_def]

/-- **Unitary matrix-entry Schur orthogonality** for pairwise inequivalent unitary irreps with
orthonormal bases $b_i$: $|G|^{-1} \sum_{s \in G} (\rho_i(s))_{a, c}\,\overline{(\rho_j(s))_{b', d}}
= \delta_{i, j}\,\delta_{a, b'}\,\delta_{c, d}\,(\dim_{\mathbb{C}} V_i)^{-1}$. -/
theorem schur_orthogonality_matrix_entry_unitary [Fintype G]
    {ι : Type*} [DecidableEq ι] {V : ι → Type*} {κ : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (b : ∀ i, OrthonormalBasis (κ i) ℂ (V i)) {i j : ι} (a c : κ i) (b' d : κ j) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ s : G, LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) a c *
          star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) b' d) =
      if h : i = j then
        if h ▸ a = b' ∧ h ▸ c = d then (Module.finrank ℂ (V i) : ℂ)⁻¹ else 0
      else 0 := by
  have hcongr : ∑ s : G, LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) a c *
        star (LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s) b' d) =
      ∑ s : G, LinearMap.toMatrix (b i).toBasis (b i).toBasis (ρ i s) a c *
        LinearMap.toMatrix (b j).toBasis (b j).toBasis (ρ j s⁻¹) d b' :=
    Finset.sum_congr rfl fun s _ ↦ by rw [toMatrix_rep_inv_eq_star (ρ j) (hunit j) (b j) s b' d]
  rw [hcongr]
  by_cases hij : i = j
  · subst hij
    simpa only [dite_true] using schur_orthogonality_matrix_entry_self (ρ i) (b i).toBasis a c d b'
  · rw [dite_eq_right hij, schur_orthogonality_matrix_entry_of_isEmpty_equiv (ρ j) (ρ i)
      (hind (Ne.symm hij)) (b j).toBasis (b i).toBasis a c d b', mul_zero]
end UnitarySchur

section FourierInversionAndPlancherel
variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

private lemma sum_finrank_mul_char_eq_card_ite [DecidableEq G]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (x : G) :
    ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) * (ρ i).character x =
      if x = 1 then (Fintype.card G : ℂ) else 0 := by
  have h1 := ClassFunction.card_conjClass_mul_sum_char_mul_char_inv ρ hind hcard 1 x⁻¹
  have hcarrier : (ConjClasses.mk (1 : G)).carrier = {1} := by ext y; simp
  have hcard1 : (Nat.card (ConjClasses.mk (1 : G)).carrier : ℂ) = 1 := by rw [hcarrier]; simp
  rw [hcard1, one_mul, inv_inv] at h1
  have hsum : ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) * (ρ i).character x =
      ∑ i : ι, (ρ i).character 1 * (ρ i).character x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(ρ i).char_one]
  rw [hsum, h1, Nat.card_eq_fintype_card]
  by_cases hx : x = 1
  · subst hx; rw [inv_one, ite_eq_left (IsConj.refl 1), ite_eq_left rfl]
  · have hnc : ¬ IsConj (1 : G) x⁻¹ := fun hc ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp hc
      exact hx (inv_eq_one.mp (by simpa only [mul_one, mul_inv_cancel] using hc.symm))
    rw [ite_eq_right hnc, ite_eq_right hx]

/-- **Fourier Inversion Theorem** on a finite group $G$:
$f(s) = |G|^{-1} \sum_i (\dim_{\mathbb{C}} V_i)\,\mathrm{tr}(\rho_i(s^{-1}) \circ
\widehat{f}(\rho_i))$. -/
theorem fourier_inversion
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f : G → ℂ) (s : G) :
    f s = (Fintype.card G : ℂ)⁻¹ *
      ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        LinearMap.trace ℂ (V i) (ρ i s⁻¹ ∘ₗ fourierTransform f (ρ i)) := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  suffices hsum : ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        LinearMap.trace ℂ (V i) (ρ i s⁻¹ ∘ₗ fourierTransform f (ρ i)) =
      (Fintype.card G : ℂ) * f s by rw [hsum, inv_mul_cancel_left₀ hG]
  simp_rw [trace_comp_fourierTransform, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ t : G, ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        (f t * (ρ i).character (s⁻¹ * t)) =
      f t * if s⁻¹ * t = 1 then (Fintype.card G : ℂ) else 0 := fun t ↦ by
    rw [← sum_finrank_mul_char_eq_card_ite ρ hind hcard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hinner]; rw [Finset.sum_eq_single s]
  · rw [inv_mul_cancel, ite_eq_left rfl, mul_comm]
  · intro t _ hts; rw [ite_eq_right (fun h ↦ hts (inv_mul_eq_one.mp h).symm), mul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- **Bilinear Plancherel formula**:
$\sum_{s \in G} f(s)\,g(s^{-1}) = |G|^{-1} \sum_i (\dim_{\mathbb{C}} V_i)\,
\mathrm{tr}(\widehat{f}(\rho_i) \circ \widehat{g}(\rho_i))$. -/
theorem plancherel_bilinear
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f g : G → ℂ) :
    ∑ s : G, f s * g s⁻¹ = (Fintype.card G : ℂ)⁻¹ *
      ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        LinearMap.trace ℂ (V i) (fourierTransform f (ρ i) ∘ₗ fourierTransform g (ρ i)) := by
  have h1 := fourier_inversion ρ hind hcard (groupConv f g) 1
  rw [groupConv_apply] at h1
  simpa only [mul_one, inv_one, map_one, Module.End.one_eq_id, LinearMap.id_comp,
    fourierTransform_groupConv] using h1

/-- **Adjoint of the Fourier transform in a unitary representation**:
$\widehat{f^*}(\rho) = \widehat{f}(\rho)^\dagger$, where $f^*(s) = \overline{f(s^{-1})}$. -/
theorem fourierTransform_star_inv_eq_adjoint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    fourierTransform (fun s ↦ star (f s⁻¹)) ρ = (fourierTransform f ρ).adjoint := by
  rw [fourierTransform_def, fourierTransform_def, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun s ↦ ?_
  simp only [Equiv.inv_apply, map_smulₛₗ, starRingEnd_apply]
  rw [adjoint_rep_eq_inv ρ hunit s⁻¹, inv_inv]

private lemma trace_comp_adjoint_eq_ofReal {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W (T ∘ₗ T.adjoint) = ((LinearMap.trace ℂ W (T ∘ₗ T.adjoint)).re : ℂ) := by
  let b := stdOrthonormalBasis ℂ W
  rw [LinearMap.trace_eq_sum_inner (T ∘ₗ T.adjoint) b]
  have him : (∑ i, ⟪b i, (T ∘ₗ T.adjoint) (b i)⟫_ℂ).im = 0 := by
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    change (((‖T.adjoint (b i)‖ : ℂ) ^ 2)).im = 0
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)).symm

/-- **Unitary $L^2$ Plancherel identity**:
$\sum_{s \in G} \|f(s)\|^2 = |G|^{-1} \sum_i (\dim_{\mathbb{C}} W_i)\,
\mathrm{Re}\,\mathrm{tr}(\widehat{f}(\rho_i) \circ \widehat{f}(\rho_i)^\dagger)$. -/
theorem plancherel_unitary
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    ∑ s : G, ‖f s‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ *
      ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
        (LinearMap.trace ℂ (W i)
          (fourierTransform f (ρ i) ∘ₗ (fourierTransform f (ρ i)).adjoint)).re := by
  have hbil := plancherel_bilinear ρ hind hcard f (fun s ↦ star (f s⁻¹))
  simp_rw [inv_inv, fourierTransform_star_inv_eq_adjoint (ρ _) (hunit _)] at hbil
  have hlhs : (∑ s : G, f s * star (f s)) = ((∑ s : G, ‖f s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun s _ ↦ by rw [RCLike.star_def, Complex.mul_conj']
  have hrhs : (Fintype.card G : ℂ)⁻¹ * ∑ i : ι, (Module.finrank ℂ (W i) : ℂ) *
        LinearMap.trace ℂ (W i) (fourierTransform f (ρ i) ∘ₗ (fourierTransform f (ρ i)).adjoint) =
      (((Fintype.card G : ℝ)⁻¹ * ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
        (LinearMap.trace ℂ (W i)
          (fourierTransform f (ρ i) ∘ₗ (fourierTransform f (ρ i)).adjoint)).re : ℝ) : ℂ) := by
    push_cast; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← trace_comp_adjoint_eq_ofReal]
  exact Complex.ofReal_injective (hlhs.symm.trans (hbil.trans hrhs))
end FourierInversionAndPlancherel

/-! ### 4. Diaconis–Shahshahani Upper-Bound Lemma -/

section DiaconisShahshahani
variable {G : Type*} [Group G] [Fintype G]
private lemma fourierTransform_centered_eq_zero_of_equiv_trivial {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : Nonempty (ρ.Equiv (Representation.trivial ℂ G ℂ)))
    {p : G → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    fourierTransform (fun s ↦ ((p s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) ρ = 0 := by
  obtain ⟨e⟩ := hρ; ext v
  have htriv : ∀ s : G, ρ s v = v := fun s ↦ e.toLinearEquiv.injective (by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s v)
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr : ∑ s : G, (p s - (Fintype.card G : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hG, sub_self]
  have hsum : ∑ s : G, ((p s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, hr, Complex.ofReal_zero]
  rw [fourierTransform_apply, LinearMap.zero_apply]
  simp_rw [htriv, ← Finset.sum_smul]; rw [hsum, zero_smul]

private lemma fourierTransform_convPow_sub_uniform [DecidableEq G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hne : IsEmpty (ρ.Equiv (Representation.trivial ℂ G ℂ))) (ν : G → ℝ) (k : ℕ) :
    fourierTransform (fun s ↦ ((groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) ρ =
      (fourierTransform (fun s ↦ (ν s : ℂ)) ρ) ^ k := by
  have hf_eq : (fun s ↦ ((groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) =
      (fun s ↦ ((groupConvPow ν k s : ℝ) : ℂ)) - (fun _ ↦ (Fintype.card G : ℂ)⁻¹) := by
    funext s; simp
  have hpow : (fun s ↦ ((groupConvPow ν k s : ℝ) : ℂ)) = groupConvPow (fun s ↦ (ν s : ℂ)) k := by
    funext s; simpa [Function.comp_def] using map_groupConvPow Complex.ofRealHom ν k s
  rw [hf_eq, fourierTransform_sub,
    fourierTransform_uniform_eq_zero_of_isEmpty_equiv_trivial ρ hne, sub_zero, hpow,
    fourierTransform_groupConvPow]

/-- **Diaconis–Shahshahani Upper-Bound Lemma (general unitary form)**:
$4 \bigl(\frac{1}{2} \sum_{s \in G} |\nu^{\star k}(s) - |G|^{-1}|\bigr)^2 \le
\sum_{i \neq i_0} d_i\,\mathrm{Re}\,\mathrm{tr}\bigl(\widehat{\nu}(\rho_i)^k
(\widehat{\nu}(\rho_i)^k)^\dagger\bigr)$. -/
theorem diaconis_shahshahani_upper_bound [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν) (k : ℕ) :
    4 * ((1 / 2 : ℝ) * ∑ s : G, |groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹|) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (W i) : ℝ) *
        (LinearMap.trace ℂ (W i)
          (((fourierTransform (fun s ↦ (ν s : ℂ)) (ρ i)) ^ k) ∘ₗ
            ((fourierTransform (fun s ↦ (ν s : ℂ)) (ρ i)) ^ k).adjoint)).re := by
  let f : G → ℂ := fun s ↦ ((groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)
  have hf_i₀ : fourierTransform f (ρ i₀) = 0 :=
    fourierTransform_centered_eq_zero_of_equiv_trivial hi₀ (isProbDist_groupConvPow hν k)
  have hf_ne : ∀ i : ι, i ≠ i₀ →
      fourierTransform f (ρ i) = (fourierTransform (fun s ↦ (ν s : ℂ)) (ρ i)) ^ k := fun i hi ↦
    fourierTransform_convPow_sub_uniform (ρ i)
      ⟨fun e ↦ (hind hi).elim (e.trans hi₀.some.symm)⟩ ν k
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hl2 : ∑ s : G, ‖f s‖ ^ 2 = ∑ s : G, (groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹) ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by
      dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc 4 * ((1 / 2 : ℝ) * ∑ s : G, |groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹|) ^ 2
      ≤ (Fintype.card G : ℝ) * ∑ s : G, (groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹) ^ 2 :=
        four_mul_tv_sq_le_card_mul_sum_sq (groupConvPow ν k)
    _ = ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i)
            (fourierTransform f (ρ i) ∘ₗ (fourierTransform f (ρ i)).adjoint)).re := by
        rw [← hl2, plancherel_unitary ρ hind hcard hunit f, mul_inv_cancel_left₀ hGpos.ne']
    _ = ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (W i) : ℝ) *
          (LinearMap.trace ℂ (W i)
            (((fourierTransform (fun s ↦ (ν s : ℂ)) (ρ i)) ^ k) ∘ₗ
              ((fourierTransform (fun s ↦ (ν s : ℂ)) (ρ i)) ^ k).adjoint)).re := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hf_i₀, LinearMap.zero_comp,
          map_zero, Complex.zero_re, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hf_ne i (Finset.mem_erase.mp hi).1]

/-- **Diaconis–Shahshahani Upper-Bound Lemma (central / class-function specialization)**: for a
conjugation-invariant probability distribution $\nu$ on $G$ (without inner-product assumptions),
$4 \bigl(\frac{1}{2} \sum_{s \in G} |\nu^{\star k}(s) - |G|^{-1}|\bigr)^2 \le
\sum_{i \neq i_0} d_i^2 \bigl\|d_i^{-1} \sum_{s \in G} \nu(s)\,\chi_{\rho_i}(s)\bigr\|^{2k}$. -/
theorem diaconis_shahshahani_upper_bound_central [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {i₀ : ι} (hi₀ : Nonempty ((ρ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν)
    (hconj : ∀ s t : G, ν (t * s * t⁻¹) = ν s) (k : ℕ) :
    4 * ((1 / 2 : ℝ) * ∑ s : G, |groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹|) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (V i) : ℝ) ^ 2 *
        ‖(∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)‖ ^ (2 * k) := by
  let f : G → ℂ := fun s ↦ ((groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)
  let g : G → ℂ := fun s ↦ ((groupConvPow ν k s⁻¹ - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)
  have hconj_k := isConjInvariant_groupConvPow hconj k
  have hconj_f : ∀ s t : G, f (t * s * t⁻¹) = f s := fun s t ↦ by simp [f, hconj_k s t]
  have hconj_g : ∀ s t : G, g (t * s * t⁻¹) = g s := fun s t ↦ by
    simp [g, show (t * s * t⁻¹)⁻¹ = t * s⁻¹ * t⁻¹ by group, hconj_k s⁻¹ t]
  have hf_i₀ : fourierTransform f (ρ i₀) = 0 :=
    fourierTransform_centered_eq_zero_of_equiv_trivial hi₀ (isProbDist_groupConvPow hν k)
  have hconj_νC : ∀ s t : G, (ν (t * s * t⁻¹) : ℂ) = (ν s : ℂ) := fun s t ↦ by rw [hconj s t]
  have hlam : ∀ i : ι, i ≠ i₀ → fourierTransform f (ρ i) =
      (((∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) ^ k) •
        LinearMap.id := fun i hi ↦ by
    rw [fourierTransform_convPow_sub_uniform (ρ i)
      ⟨fun e ↦ (hind hi).elim (e.trans hi₀.some.symm)⟩ ν k,
      fourierTransform_of_isConjInvariant hconj_νC (ρ i), smul_pow]; simp
  have hlam_g : ∀ i : ι, i ≠ i₀ → fourierTransform g (ρ i) =
      (star (((∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) ^ k)) •
        LinearMap.id := fun i hi ↦ by
    have hscalar_f := fourierTransform_of_isConjInvariant hconj_f (ρ i)
    have hval_f : (∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ) =
        ((∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) ^ k := by
      have : Nontrivial (V i) := (inferInstance : (ρ i).IsIrreducible).nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : V i)
      exact smul_left_injective ℂ hv (LinearMap.congr_fun (hscalar_f.symm.trans (hlam i hi)) v)
    have hstar_sum : ∑ s : G, g s * (ρ i).character s =
        star (∑ s : G, f s * (ρ i).character s) := by
      rw [star_sum]; refine Fintype.sum_equiv (Equiv.inv G) _ _ fun s ↦ ?_
      simp only [Equiv.inv_apply, inv_inv, g, f, star_mul', RCLike.star_def,
        Complex.conj_ofReal, Representation.conj_char, mul_comm]
    rw [fourierTransform_of_isConjInvariant hconj_g (ρ i), hstar_sum,
      show star (∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ) =
        star ((∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) by
        rw [star_div₀]; simp [RCLike.star_def], hval_f]
  have hbil := plancherel_bilinear ρ hind hcard f g
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhsC : (Fintype.card G : ℂ) * ∑ s : G, f s * g s⁻¹ =
      (((Fintype.card G : ℝ) * ∑ s : G, (groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹) ^ 2 : ℝ) :
        ℂ) := by
    push_cast; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp [f, g, sq]
  have hrhsC : (∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        LinearMap.trace ℂ (V i) (fourierTransform f (ρ i) ∘ₗ fourierTransform g (ρ i))) =
      ((∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (V i) : ℝ) ^ 2 *
        ‖(∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)‖ ^ (2 * k) :
        ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hf_i₀, LinearMap.zero_comp, map_zero,
      mul_zero, zero_add]
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne := (Finset.mem_erase.mp hi).1
    rw [hlam i hne, hlam_g i hne, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
      map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
    set z : ℂ := (∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)
    have hmul : z ^ k * star (z ^ k) = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', norm_pow, mul_comm 2 k, pow_mul]; push_cast; rfl
    calc (Module.finrank ℂ (V i) : ℂ) * (z ^ k * (star (z ^ k) * (Module.finrank ℂ (V i) : ℂ)))
        = (Module.finrank ℂ (V i) : ℂ) ^ 2 * (z ^ k * star (z ^ k)) := by ring
      _ = (Module.finrank ℂ (V i) : ℂ) ^ 2 * (‖z‖ : ℂ) ^ (2 * k) := by rw [hmul]; push_cast; rfl
  have hreal : (Fintype.card G : ℝ) * ∑ s : G, (groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹) ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (V i) : ℝ) ^ 2 *
        ‖(∑ s : G, (ν s : ℂ) * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)‖ ^ (2 * k) :=
    Complex.ofReal_injective (by rw [← hlhsC, hbil, mul_inv_cancel_left₀ hGne, hrhsC])
  rw [← hreal]; exact four_mul_tv_sq_le_card_mul_sum_sq (groupConvPow ν k)

/-- **Diaconis–Shahshahani Upper-Bound Lemma (abelian specialization)**: on a finite commutative
group $H$, $4 \bigl(\frac{1}{2} \sum_{s \in H} |\nu^{\star k}(s) - |H|^{-1}|\bigr)^2 \le
\sum_{\chi \neq 1} \bigl\|\sum_{s \in H} \nu(s)\,\chi(s)\bigr\|^{2k}$. -/
theorem diaconis_shahshahani_upper_bound_abelian
    {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    [Fintype (H →* ℂˣ)] [DecidableEq (H →* ℂˣ)]
    {ν : H → ℝ} (hν : ProbabilityTheory.IsProbDist ν) (k : ℕ) :
    4 * ((1 / 2 : ℝ) * ∑ s : H, |groupConvPow ν k s - (Fintype.card H : ℝ)⁻¹|) ^ 2 ≤
      ∑ χ ∈ (Finset.univ : Finset (H →* ℂˣ)).erase 1,
        ‖∑ s : H, (ν s : ℂ) * (χ s : ℂ)‖ ^ (2 * k) := by
  have hconj : ∀ s t : H, ν (t * s * t⁻¹) = ν s := fun s t ↦ by
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  let ρ : (H →* ℂˣ) → Representation ℂ H ℂ := fun χ ↦ Representation.ofLinearCharacter χ
  have hirr : ∀ χ : H →* ℂˣ, (ρ χ).IsIrreducible := fun χ ↦
    Representation.isIrreducible_of_finrank_eq_one (ρ χ) (Module.finrank_self ℂ)
  have hind : Pairwise fun χ ψ : H →* ℂˣ ↦ IsEmpty ((ρ χ).Equiv (ρ ψ)) := fun χ ψ hne ↦
    ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext (by
      simpa [ρ] using congrFun (Representation.char_iso e) g))⟩
  have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses H)), characterDegree ℂ i = 1 :=
    (isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ) (G := H)).mp inferInstance
  have hcard : Nat.card (H →* ℂˣ) = Nat.card (ConjClasses H) := by
    rw [Nat.card_congr (linearCharEquivDegreeOneIndex ℂ H),
      Nat.card_congr (Equiv.subtypeUnivEquiv hdeg1), Nat.card_fin]
  have hi₀ : Nonempty ((ρ 1).Equiv (Representation.trivial ℂ H ℂ)) :=
    ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun g ↦ by
      apply LinearMap.ext; intro v; simp [ρ]⟩
  refine (diaconis_shahshahani_upper_bound_central ρ hind hcard hi₀ hν hconj k).trans_eq
    (Finset.sum_congr rfl fun χ _ ↦ ?_)
  simp only [Module.finrank_self, Nat.cast_one, one_pow, one_mul, div_one,
    ρ, Representation.char_ofLinearCharacter]
end DiaconisShahshahani

/-! ### 5. Random-Walk Operator Eigenvalue Correspondence -/

section WalkEigenvalues
section RightWalkMatrixDef
variable {G : Type*} [Group G]
/-- Right-invariant random-walk transition matrix $P_\nu(s, t) = \nu(t s^{-1})$ on $G$. -/
def rightWalkMatrix (ν : G → ℂ) : Matrix G G ℂ := Matrix.of fun s t ↦ ν (t * s⁻¹)

/-- Explicit definition of `TauCeti.rightWalkMatrix`. -/
theorem rightWalkMatrix_def (ν : G → ℂ) :
    rightWalkMatrix ν = Matrix.of fun s t ↦ ν (t * s⁻¹) := (rfl)

@[simp, grind =] theorem rightWalkMatrix_apply (ν : G → ℂ) (s t : G) :
    rightWalkMatrix ν s t = ν (t * s⁻¹) := (rfl)
end RightWalkMatrixDef
variable {G : Type*} [Group G] [Fintype G]
/-- Matrix-vector action $(P_\nu u)(s) = \sum_{r \in G} \nu(r)\,u(r s)$. -/
theorem rightWalkMatrix_mulVec (ν u : G → ℂ) (s : G) :
    (rightWalkMatrix ν).mulVec u s = ∑ r : G, ν r * u (r * s) := by
  simp only [Matrix.mulVec, dotProduct, rightWalkMatrix_apply]
  refine Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun t ↦ ?_
  simp only [Equiv.coe_mulRight]; rw [show t * s⁻¹ * s = t by group]

/-- **Eigenvalue lifting**: every eigenvalue of $\widehat{\nu}(\rho)$ on a finite-dimensional
complex representation $\rho$ is an eigenvalue of `(rightWalkMatrix ν).toLin'`. -/
theorem hasEigenvalue_rightWalkMatrix_of_fourierTransform [DecidableEq G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ν : G → ℂ) (ρ : Representation ℂ G V) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (fourierTransform ν ρ) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix ν)) μ := by
  let A : V →ₗ[ℂ] V := fourierTransform ν ρ - μ • LinearMap.id
  have hlt : LinearMap.range A < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hinj : Function.Injective A :=
      LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact hv.2 (hinj ((show A v = 0 by simp [A, hv.apply_eq_smul]).trans (map_zero A).symm))
  have hproj : Module.Projective ℂ (V ⧸ LinearMap.range A) := inferInstance
  obtain ⟨φ, hφ0, hφrange⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt hproj
  have hφeig : ∀ w : V, φ (fourierTransform ν ρ w) = μ * φ w := fun w ↦ by
    have hm : φ (A w) ∈ (LinearMap.range A).map φ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self A w)
    rw [hφrange, Submodule.mem_bot] at hm
    simpa only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul, sub_eq_zero] using hm
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, φ v₀ ≠ 0 := by by_contra! hall; exact hφ0 (LinearMap.ext hall)
  let u : G → ℂ := fun s ↦ φ (ρ s v₀)
  have hu0 : u ≠ 0 := fun h ↦ hv₀ (by simpa [u] using congrFun h 1)
  have heig : Matrix.toLin' (rightWalkMatrix ν) u = μ • u := by
    funext s
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rightWalkMatrix_mulVec, Pi.smul_apply,
      smul_eq_mul]
    calc ∑ r : G, ν r * φ (ρ (r * s) v₀)
        = ∑ r : G, φ (ν r • ρ r (ρ s v₀)) := Finset.sum_congr rfl fun r _ ↦ by
            rw [map_smul, smul_eq_mul, map_mul, mul_apply_eq_comp]
      _ = φ (fourierTransform ν ρ (ρ s v₀)) := by rw [← map_sum, fourierTransform_apply]
      _ = μ * φ (ρ s v₀) := hφeig (ρ s v₀)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, hu0⟩

/-- **Complete spectral characterization for abelian groups**: on a finite commutative group $H$,
$\mu$ is an eigenvalue of `(rightWalkMatrix ν).toLin'` iff $\mu = \sum_{s \in H} \nu(s)\,\chi(s)$
for some multiplicative character $\chi : H \to^* \mathbb{C}^\times$. -/
theorem hasEigenvalue_rightWalkMatrix_iff_abelian
    {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (ν : H → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix ν)) μ ↔
      ∃ χ : H →* ℂˣ, μ = ∑ s : H, ν s * (χ s : ℂ) := by
  classical
  have hchar_eig : ∀ χ : H →* ℂˣ,
      Matrix.toLin' (rightWalkMatrix ν) (fun s : H ↦ (χ s : ℂ)) =
        (∑ r : H, ν r * (χ r : ℂ)) • (fun s : H ↦ (χ s : ℂ)) := fun χ ↦ by
    funext s
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rightWalkMatrix_mulVec, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, Units.val_mul, mul_assoc]
  constructor
  · intro hμ
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have hu_eq : Matrix.toLin' (rightWalkMatrix ν) u = μ • u := hu.apply_eq_smul
    have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses H)), characterDegree ℂ i = 1 :=
      (isMulCommutative_iff_forall_characterDegree_eq_one (k := ℂ) (G := H)).mp inferInstance
    let eChar := (linearCharEquivDegreeOneIndex ℂ H).trans (Equiv.subtypeUnivEquiv hdeg1)
    let _ : Fintype (H →* ℂˣ) := Fintype.ofEquiv _ eChar.symm
    let ρ : (H →* ℂˣ) → Representation ℂ H ℂ := fun χ ↦ Representation.ofLinearCharacter χ
    have hirr : ∀ χ : H →* ℂˣ, (ρ χ).IsIrreducible := fun χ ↦
      Representation.isIrreducible_of_finrank_eq_one (ρ χ) (Module.finrank_self ℂ)
    have hind : Pairwise fun χ ψ : H →* ℂˣ ↦ IsEmpty ((ρ χ).Equiv (ρ ψ)) := fun χ ψ hne ↦
      ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext (by
        simpa [ρ] using congrFun (Representation.char_iso e) g))⟩
    have hcard : Nat.card (H →* ℂˣ) = Nat.card (ConjClasses H) := by
      rw [Nat.card_congr eChar, Nat.card_fin]
    have hex : ∃ χ : H →* ℂˣ, ∑ t : H, u t * ((χ t : ℂ)⁻¹) ≠ 0 := by
      by_contra! hall; apply hu.2; funext s; simp only [Pi.zero_apply]
      rw [fourier_inversion ρ hind hcard u s]
      have hzero : ∑ χ : H →* ℂˣ, (Module.finrank ℂ ℂ : ℂ) *
          LinearMap.trace ℂ ℂ (ρ χ s⁻¹ ∘ₗ fourierTransform u (ρ χ)) = 0 := by
        refine Finset.sum_eq_zero fun χ _ ↦ ?_
        rw [trace_comp_fourierTransform]
        have hsum : ∑ t : H, u t * (ρ χ).character (s⁻¹ * t) =
            ((χ s : ℂ)⁻¹) * ∑ t : H, u t * ((χ⁻¹ t : ℂ)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
          simp only [ρ, Representation.char_ofLinearCharacter, map_mul, map_inv, Units.val_mul,
            Units.val_inv_eq_inv_val]; ring
        rw [hsum, hall χ⁻¹, mul_zero, mul_zero]
      rw [hzero, mul_zero]
    obtain ⟨χ, hχne⟩ := hex; refine ⟨χ, ?_⟩
    have hpair : ∑ s : H, (Matrix.toLin' (rightWalkMatrix ν) u s) * (χ s : ℂ)⁻¹ =
        ∑ s : H, (μ • u) s * (χ s : ℂ)⁻¹ := by rw [hu_eq]
    have hrhs : ∑ s : H, (μ • u) s * (χ s : ℂ)⁻¹ = μ * ∑ s : H, u s * (χ s : ℂ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hlhs : ∑ s : H, (Matrix.toLin' (rightWalkMatrix ν) u s) * (χ s : ℂ)⁻¹ =
        (∑ r : H, ν r * (χ r : ℂ)) * ∑ t : H, u t * (χ t : ℂ)⁻¹ := by
      simp_rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rightWalkMatrix_mulVec,
        Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft r⁻¹) _ _ fun t ↦ ?_).symm
      simp only [Equiv.coe_mulLeft, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        mul_inv_cancel_left]
      have hχr : (χ r : ℂ) ≠ 0 := Units.ne_zero (χ r)
      field_simp [hχr]
    rw [hlhs, hrhs] at hpair
    exact mul_right_cancel₀ hχne hpair.symm
  · rintro ⟨χ, rfl⟩
    have hne : (fun s : H ↦ (χ s : ℂ)) ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1; simp at h1
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hchar_eig χ), hne⟩
end WalkEigenvalues

/-! ### 6. Concrete `[Nontrivial]` Witnesses on $\mathbb{Z}/2\mathbb{Z}$ and
$\mathbb{Z}/3\mathbb{Z}$ -/

section Witnesses
/-- Sign character $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \to^* \mathbb{C}^\times$
sending $0 \mapsto 1$ and $1 \mapsto -1$. -/
def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have hx : x.toAdd = 0 ∨ x.toAdd = 1 := by fin_cases x <;> [left; right] <;> rfl
    have hy : y.toAdd = 0 ∨ y.toAdd = 1 := by fin_cases y <;> [left; right] <;> rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [toAdd_mul, hx, hy, h11]

@[simp, grind =] theorem zmodTwoSignChar_one :
    (zmodTwoSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) = -1 := by simp [zmodTwoSignChar]

/-- Concrete `[Nontrivial]` witness on $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem witness_zmodTwo_lazy_walk :
    ProbabilityTheory.IsProbDist (uniformProb (Multiplicative (ZMod 2))) ∧
      fourierTransform (fun s ↦ (uniformProb (Multiplicative (ZMod 2)) s : ℂ))
        (Representation.ofLinearCharacter zmodTwoSignChar) = 0 ∧
      4 * ((1 / 2 : ℝ) * ∑ s : Multiplicative (ZMod 2),
        |groupConvPow (uniformProb (Multiplicative (ZMod 2))) 1 s -
          (Fintype.card (Multiplicative (ZMod 2)) : ℝ)⁻¹|) ^ 2 = 0 := by
  refine ⟨isProbDist_uniformProb, ?_, ?_⟩
  · have hnt : ∃ g : Multiplicative (ZMod 2),
        Representation.ofLinearCharacter zmodTwoSignChar g ≠ 1 := by
      refine ⟨Multiplicative.ofAdd (1 : ZMod 2), fun h ↦ ?_⟩
      have h1 := LinearMap.congr_fun h (1 : ℂ)
      simp [Representation.ofLinearCharacter_apply] at h1; norm_num at h1
    have hirr : (Representation.ofLinearCharacter zmodTwoSignChar).IsIrreducible :=
      Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    simpa [uniformProb_apply] using
      fourierTransform_uniform_eq_zero (Representation.ofLinearCharacter zmodTwoSignChar) hnt
  · rw [groupConvPow_one]; simp [uniformProb_apply]

/-- Concrete `[Nontrivial]` witness on $C_3 = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$. -/
theorem witness_zmodThree_shift_walk :
    ProbabilityTheory.IsProbDist
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℝ)) ∧
      Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix
        (fun s : Multiplicative (ZMod 3) ↦
          (((Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℝ) :
            Multiplicative (ZMod 3) → ℝ) s : ℝ) : ℂ)))) 1 ∧
      groupConvPow (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℝ)) 3 =
        Pi.single 1 (1 : ℝ) := by
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  refine ⟨ProbabilityTheory.isProbDist_pi_single g₁, ?_, ?_⟩
  · rw [hasEigenvalue_rightWalkMatrix_iff_abelian]; refine ⟨1, ?_⟩
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
    rw [Finset.sum_eq_single g₁]
    · rw [Pi.single_eq_same, Complex.ofReal_one]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, Complex.ofReal_zero]
    · intro hg; exact absurd (Finset.mem_univ g₁) hg
  · have hstep : ∀ g h : Multiplicative (ZMod 3),
        groupConv (Pi.single g (1 : ℝ)) (Pi.single h (1 : ℝ)) = Pi.single (g * h) (1 : ℝ) := by
      intro g h; funext x; rw [groupConv_apply, Finset.sum_eq_single g]
      · rw [Pi.single_eq_same, one_mul]
        by_cases hx : x = g * h
        · subst hx; simp
        · rw [Pi.single_eq_of_ne (fun heq : g⁻¹ * x = h ↦ hx (by rw [← heq]; group)),
            Pi.single_eq_of_ne hx]
      · intro y _ hy; rw [Pi.single_eq_of_ne hy, zero_mul]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    have hpow3 : g₁ * (g₁ * g₁) = 1 := by decide
    change groupConvPow (Pi.single g₁ (1 : ℝ)) 3 = Pi.single 1 (1 : ℝ)
    rw [groupConvPow_succ, groupConvPow_succ, groupConvPow_one, hstep, hstep, hpow3]
end Witnesses
end TauCeti
