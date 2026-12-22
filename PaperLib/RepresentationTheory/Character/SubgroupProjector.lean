/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import TauCeti.RepresentationTheory.Unitary

/-!
# Normalized Finite-Group Fourier Analysis and Subgroup Trivial Projectors

This module develops normalized operator-valued Fourier analysis on finite groups, group-algebra
averaging idempotents associated to finite subgroups, orthogonal subgroup trivial-representation
projectors, vanishing on nontrivial irreducible restrictions, and left-coset factorization of
normalized Fourier transforms for right-subgroup-invariant functions. All results are established
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MonoidAlgebra.subgroupTrivialIdempotent`: the group-algebra averaging element
  $|H|^{-1} \sum_{h \in H} h \in k[G]$ associated to a finite subgroup $H \le G$ over a field $k$.
* `Representation.normalizedFourierTransform`: the normalized operator-valued group Fourier
  transform $\widehat{f}_{\mathrm{norm}}(\rho) = |G|^{-1} \sum_{s \in G} f(s)\,\rho(s)$ on a
  finite group $G$.
* `Representation.subgroupTrivialProjector`: the subgroup trivial-representation averaging
  operator $\tau_H(\rho) = |H|^{-1} \sum_{h \in H} \rho(h)$ on a $k$-linear representation
  $(\rho, V)$ of $G$.

## Main results

* `Representation.normalizedFourierTransform_leftTranslate`,
  `Representation.normalizedFourierTransform_leftTranslate_adjoint`,
  `Representation.normalizedFourierTransform_star_inv_eq_adjoint`: left-translation covariance
  and unitary adjoint identities for the normalized group Fourier transform.
* `Representation.normalizedFourier_inversion`,
  `Representation.normalizedPlancherel_bilinear`,
  `Representation.normalizedPlancherel_unitary`: normalized Fourier inversion, bilinear
  Plancherel identity, and unitary $L^2$ Plancherel identity on finite groups.
* `MonoidAlgebra.subgroupTrivialIdempotent_coeff`,
  `MonoidAlgebra.subgroupTrivialIdempotent_mul_single`,
  `MonoidAlgebra.single_mul_subgroupTrivialIdempotent`,
  `MonoidAlgebra.isIdempotentElem_subgroupTrivialIdempotent`: coefficient formula, two-sided
  $H$-absorption, and characteristic-zero idempotence of $e_H \in k[G]$.
* `Representation.isSymmetricProjection_subgroupTrivialProjector`,
  `Representation.adjoint_subgroupTrivialProjector`,
  `Representation.range_subgroupTrivialProjector_eq_invariants`,
  `Representation.isProj_subgroupTrivialProjector`: projection onto the $H$-invariant subspace
  $V^H$ and self-adjointness in unitary representations.
* `Representation.subgroupTrivialProjector_eq_zero_of_isIrreducible_res`,
  `Representation.normalizedFourierTransform_comp_subgroupTrivialProjector_eq_self`,
  `Representation.normalizedFourierTransform_eq_coset_sum_comp_subgroupTrivialProjector`:
  vanishing on nontrivial irreducible restrictions and left-coset factorization on $G/H$.
* `Representation.subgroupTrivialProjector_bot`,
  `Representation.subgroupTrivialProjector_of_isTrivial`,
  `Representation.subgroupTrivialProjector_top_eq_zero_of_isIrreducible`,
  `Representation.subgroupTrivialProjector_ofLinearCharacter`,
  `Representation.subgroupTrivialProjector_unitsInt_sign`: boundary specializations at $H = \bot$
  and $H = \top$, linear-character dichotomy, and concrete unitary witness on $\mathbb{Z}^\times$.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer-Verlag, New York, 1977, `doi:10.1007/978-1-4684-9458-7`, ISBN 978-0-387-90190-9.
* P. Diaconis, *Group Representations in Probability and Statistics*, Institute of Mathematical
  Statistics Lecture Notes—Monograph Series **11**, 1988, `doi:10.1214/lnms/1215467407`.
* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*,
  Cambridge University Press, 2008, `doi:10.1017/cbo9780511619823`.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, Wiley, 1981,
  ISBN 0-471-18994-4.
* Armando Bellante, Martin Plávala, Alessandro Luongo, *The Generalized Skew Spectrum of
  Graphs*, arXiv:2505.23609 (2025) (source licensed under CC BY 4.0).

## Tags

finite group, Fourier transform, Plancherel identity, group algebra, idempotent,
representation theory, subgroup projector
-/

public section

open scoped BigOperators InnerProductSpace MonoidAlgebra

/-! ### 1. Subgroup Trivial-Representation Idempotent in the Group Algebra -/

namespace MonoidAlgebra

/-- Group-algebra averaging element $|H|^{-1} \sum_{h \in H} h \in k[G]$ associated to a finite
subgroup $H \le G$ over a field $k$. -/
noncomputable def subgroupTrivialIdempotent (k : Type*) [Field k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] : k[G] :=
  ((Fintype.card H : k)⁻¹) • ∑ h : H, MonoidAlgebra.single h.val (1 : k)

/-- Explicit definition of `MonoidAlgebra.subgroupTrivialIdempotent`. -/
theorem subgroupTrivialIdempotent_def (k : Type*) [Field k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] :
    subgroupTrivialIdempotent k H =
      ((Fintype.card H : k)⁻¹) • ∑ h : H, MonoidAlgebra.single h.val (1 : k) :=
  (rfl)

/-- Coefficient formula for `MonoidAlgebra.subgroupTrivialIdempotent`: $|H|^{-1}$ on $H$ and $0$
outside $H$. -/
theorem subgroupTrivialIdempotent_coeff (k : Type*) [Field k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)] (g : G) :
    (subgroupTrivialIdempotent k H).coeff g =
      if g ∈ H then (Fintype.card H : k)⁻¹ else 0 := by
  classical
  rw [subgroupTrivialIdempotent_def, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    MonoidAlgebra.coeff_single, smul_eq_mul]
  by_cases hg : g ∈ H
  · have hsum : (∑ x : H, (Finsupp.single (x : G) (1 : k)) g) = 1 := by
      rw [Finset.sum_eq_single ⟨g, hg⟩]
      · simp
      · intro x _ hx
        rw [Finsupp.single_apply, ite_eq_right_iff]
        intro h
        exact False.elim (hx (Subtype.ext h.symm))
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp [hg, hsum]
  · have hne : ∀ x : H, x.val ≠ g := fun x h ↦ hg (h ▸ x.property)
    simp [hg, hne]

/-- Right absorption of elements of $H$ into `MonoidAlgebra.subgroupTrivialIdempotent`. -/
theorem subgroupTrivialIdempotent_mul_single (k : Type*) [Field k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (h₀ : H) :
    subgroupTrivialIdempotent k H * MonoidAlgebra.single h₀.val (1 : k) =
      subgroupTrivialIdempotent k H := by
  rw [subgroupTrivialIdempotent_def, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h₀) _ _ fun h ↦ ?_
  simp [MonoidAlgebra.single_mul_single]

/-- Left absorption of elements of $H$ into `MonoidAlgebra.subgroupTrivialIdempotent`. -/
theorem single_mul_subgroupTrivialIdempotent (k : Type*) [Field k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (h₀ : H) :
    MonoidAlgebra.single h₀.val (1 : k) * subgroupTrivialIdempotent k H =
      subgroupTrivialIdempotent k H := by
  rw [subgroupTrivialIdempotent_def, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun h ↦ ?_
  simp [MonoidAlgebra.single_mul_single]

/-- Over a characteristic-zero field $k$, `MonoidAlgebra.subgroupTrivialIdempotent` is an
idempotent element of $k[G]$. -/
theorem isIdempotentElem_subgroupTrivialIdempotent (k : Type*) [Field k] [CharZero k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] :
    IsIdempotentElem (subgroupTrivialIdempotent k H) := by
  rw [IsIdempotentElem]
  nth_rw 2 [subgroupTrivialIdempotent_def]
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [subgroupTrivialIdempotent_mul_single, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, ← mul_smul]
  have hH : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hH, one_smul]

/-- For the trivial subgroup $\bot \le G$, `MonoidAlgebra.subgroupTrivialIdempotent` is $1$. -/
@[simp, grind =]
theorem subgroupTrivialIdempotent_bot (k : Type*) [Field k]
    {G : Type*} [Group G] :
    subgroupTrivialIdempotent k (⊥ : Subgroup G) = 1 := by
  rw [subgroupTrivialIdempotent_def, Fintype.card_unique, Nat.cast_one, inv_one, one_smul,
    Finset.univ_unique, Finset.sum_singleton]
  change MonoidAlgebra.single (1 : G) (1 : k) = 1
  exact MonoidAlgebra.one_def.symm

end MonoidAlgebra

private lemma subgroupTrivialIdempotent_coeff_inv_eq_star (k : Type*) [RCLike k]
    {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (g : G) :
    (MonoidAlgebra.subgroupTrivialIdempotent k H).coeff g⁻¹ =
      star ((MonoidAlgebra.subgroupTrivialIdempotent k H).coeff g) := by
  classical
  rw [MonoidAlgebra.subgroupTrivialIdempotent_coeff,
    MonoidAlgebra.subgroupTrivialIdempotent_coeff]
  by_cases hg : g ∈ H
  · have hinv : g⁻¹ ∈ H := H.inv_mem hg
    simp [hg, hinv]
  · have hinv : g⁻¹ ∉ H := fun h ↦ hg (by simpa using H.inv_mem h)
    simp [hg, hinv]

namespace Representation

/-! ### 2. Normalized Finite-Group Fourier Transform -/

section NormalizedFourier

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- Normalized operator-valued group Fourier transform
$\widehat{f}_{\mathrm{norm}}(\rho) = |G|^{-1} \sum_{s \in G} f(s)\,\rho(s)$. -/
noncomputable def normalizedFourierTransform (f : G → ℂ) (ρ : Representation ℂ G V) :
    V →ₗ[ℂ] V :=
  ((Fintype.card G : ℂ)⁻¹) • TauCeti.fourierTransform f ρ

/-- Explicit definition of `Representation.normalizedFourierTransform`. -/
theorem normalizedFourierTransform_def (f : G → ℂ) (ρ : Representation ℂ G V) :
    normalizedFourierTransform f ρ =
      ((Fintype.card G : ℂ)⁻¹) • TauCeti.fourierTransform f ρ :=
  (rfl)

/-- Pointwise formula for `Representation.normalizedFourierTransform`. -/
@[simp, grind =]
theorem normalizedFourierTransform_apply (f : G → ℂ) (ρ : Representation ℂ G V) (v : V) :
    normalizedFourierTransform f ρ v =
      (Fintype.card G : ℂ)⁻¹ • ∑ s : G, f s • ρ s v := by
  simp [normalizedFourierTransform_def, TauCeti.fourierTransform_apply]

/-- The normalized Fourier transform of the zero function is zero. -/
@[simp, grind =]
theorem normalizedFourierTransform_zero (ρ : Representation ℂ G V) :
    normalizedFourierTransform (0 : G → ℂ) ρ = 0 := by
  simp [normalizedFourierTransform_def]

/-- Additivity of `Representation.normalizedFourierTransform`. -/
@[simp, grind =]
theorem normalizedFourierTransform_add (f g : G → ℂ) (ρ : Representation ℂ G V) :
    normalizedFourierTransform (f + g) ρ =
      normalizedFourierTransform f ρ + normalizedFourierTransform g ρ := by
  simp [normalizedFourierTransform_def, smul_add]

/-- Scalar homogeneity of `Representation.normalizedFourierTransform`. -/
@[simp, grind =]
theorem normalizedFourierTransform_smul (c : ℂ) (f : G → ℂ) (ρ : Representation ℂ G V) :
    normalizedFourierTransform (c • f) ρ = c • normalizedFourierTransform f ρ := by
  rw [normalizedFourierTransform_def, TauCeti.fourierTransform_smul, smul_comm,
    ← normalizedFourierTransform_def]

/-- Negation equivariance of `Representation.normalizedFourierTransform`. -/
@[simp, grind =]
theorem normalizedFourierTransform_neg (f : G → ℂ) (ρ : Representation ℂ G V) :
    normalizedFourierTransform (-f) ρ = -normalizedFourierTransform f ρ := by
  simp [normalizedFourierTransform_def]

/-- Subtraction equivariance of `Representation.normalizedFourierTransform`. -/
@[simp, grind =]
theorem normalizedFourierTransform_sub (f g : G → ℂ) (ρ : Representation ℂ G V) :
    normalizedFourierTransform (f - g) ρ =
      normalizedFourierTransform f ρ - normalizedFourierTransform g ρ := by
  simp [normalizedFourierTransform_def, smul_sub]

/-- On the point mass at $1 \in G$, `Representation.normalizedFourierTransform` evaluates to
$|G|^{-1} \mathrm{id}_V$. -/
@[simp, grind =]
theorem normalizedFourierTransform_dirac_one [DecidableEq G] (ρ : Representation ℂ G V) :
    normalizedFourierTransform (Pi.single 1 1) ρ =
      ((Fintype.card G : ℂ)⁻¹) • LinearMap.id := by
  simp [normalizedFourierTransform_def]

/-- On the trivial representation $\mathbb{C}$, `Representation.normalizedFourierTransform` scales
by the group average $|G|^{-1} \sum_{s \in G} f(s)$. -/
@[simp, grind =]
theorem normalizedFourierTransform_trivial (f : G → ℂ) :
    normalizedFourierTransform f (Representation.trivial ℂ G ℂ) =
      ((Fintype.card G : ℂ)⁻¹ * ∑ s : G, f s) • LinearMap.id := by
  simp [normalizedFourierTransform_def, smul_smul]

/-- Left-translation covariance of the normalized Fourier transform: if $f_1(g) = f_2(\sigma g)$
for all $g \in G$, then
$\widehat{f_1}_{\mathrm{norm}}(\rho) = \rho(\sigma^{-1}) \circ
\widehat{f_2}_{\mathrm{norm}}(\rho)$. -/
theorem normalizedFourierTransform_leftTranslate {f₁ f₂ : G → ℂ} (σ : G)
    (hf : ∀ g : G, f₁ g = f₂ (σ * g)) (ρ : Representation ℂ G V) :
    normalizedFourierTransform f₁ ρ = ρ σ⁻¹ ∘ₗ normalizedFourierTransform f₂ ρ := by
  ext v
  simp only [normalizedFourierTransform_apply, LinearMap.comp_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g ↦ ?_
  simp only [Equiv.coe_mulLeft, hf g, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]

/-- Adjoint left-translation covariance in a finite-dimensional unitary representation: if
$f_1(g) = f_2(\sigma g)$ for all $g \in G$, then
$\widehat{f_1}_{\mathrm{norm}}(\rho)^\dagger =
\widehat{f_2}_{\mathrm{norm}}(\rho)^\dagger \circ \rho(\sigma)$. -/
theorem normalizedFourierTransform_leftTranslate_adjoint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {f₁ f₂ : G → ℂ} (σ : G)
    (hf : ∀ g : G, f₁ g = f₂ (σ * g)) (ρ : Representation ℂ G W)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (normalizedFourierTransform f₁ ρ).adjoint =
      (normalizedFourierTransform f₂ ρ).adjoint ∘ₗ ρ σ := by
  rw [normalizedFourierTransform_leftTranslate σ hf ρ, LinearMap.adjoint_comp]
  congr 1
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro u v
  have h := hunit σ⁻¹ (ρ σ u) v
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

/-- Adjoint of the normalized Fourier transform in a finite-dimensional unitary representation:
$\widehat{f^*}_{\mathrm{norm}}(\rho) = \widehat{f}_{\mathrm{norm}}(\rho)^\dagger$ where
$f^*(s) = \overline{f(s^{-1})}$. -/
theorem normalizedFourierTransform_star_inv_eq_adjoint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    normalizedFourierTransform (fun s ↦ star (f s⁻¹)) ρ =
      (normalizedFourierTransform f ρ).adjoint := by
  rw [normalizedFourierTransform_def, normalizedFourierTransform_def,
    TauCeti.fourierTransform_star_inv_eq_adjoint ρ hunit f, map_smulₛₗ, starRingEnd_apply]
  congr 1
  simp

private lemma fourierTransform_eq_card_smul_normalized (f : G → ℂ) (ρ : Representation ℂ G V) :
    TauCeti.fourierTransform f ρ = (Fintype.card G : ℂ) • normalizedFourierTransform f ρ := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalizedFourierTransform_def, smul_inv_smul₀ hG]

end NormalizedFourier

section NormalizedInversionAndPlancherel

variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

/-- **Normalized Fourier Inversion Theorem**: for a complete pairwise inequivalent family of
finite-dimensional irreducible complex representations $\{\rho_i\}_{i \in \iota}$ of $G$,
$f(s) = \sum_{i \in \iota} (\dim_{\mathbb{C}} V_i)\,
\mathrm{tr}\bigl(\rho_i(s^{-1}) \circ \widehat{f}_{\mathrm{norm}}(\rho_i)\bigr)$. -/
theorem normalizedFourier_inversion
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f : G → ℂ) (s : G) :
    f s = ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
      LinearMap.trace ℂ (V i) (ρ i s⁻¹ ∘ₗ normalizedFourierTransform f (ρ i)) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv := TauCeti.fourier_inversion ρ hind hcard f s
  simp_rw [fourierTransform_eq_card_smul_normalized, LinearMap.comp_smul, map_smul,
    smul_eq_mul] at hinv
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm (Module.finrank ℂ (V i) : ℂ), inv_mul_cancel_left₀ hG]

/-- **Normalized Bilinear Plancherel Identity**:
$|G|^{-1} \sum_{s \in G} f(s)\,g(s^{-1}) = \sum_{i \in \iota} (\dim_{\mathbb{C}} V_i)\,
\mathrm{tr}\bigl(\widehat{f}_{\mathrm{norm}}(\rho_i) \circ
\widehat{g}_{\mathrm{norm}}(\rho_i)\bigr)$. -/
theorem normalizedPlancherel_bilinear
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (f g : G → ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ s : G, f s * g s⁻¹ =
      ∑ i : ι, (Module.finrank ℂ (V i) : ℂ) *
        LinearMap.trace ℂ (V i)
          (normalizedFourierTransform f (ρ i) ∘ₗ normalizedFourierTransform g (ρ i)) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbil := TauCeti.plancherel_bilinear ρ hind hcard f g
  simp_rw [fourierTransform_eq_card_smul_normalized, LinearMap.smul_comp, LinearMap.comp_smul,
    map_smul, smul_eq_mul] at hbil
  rw [hbil, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hG]

/-- **Normalized Unitary $L^2$ Plancherel Identity**:
$|G|^{-1} \sum_{s \in G} \|f(s)\|^2 = \sum_{i \in \iota} (\dim_{\mathbb{C}} W_i)\,
\mathrm{Re}\,\mathrm{tr}\bigl(\widehat{f}_{\mathrm{norm}}(\rho_i) \circ
\widehat{f}_{\mathrm{norm}}(\rho_i)^\dagger\bigr)$. -/
theorem normalizedPlancherel_unitary
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ s : G, ‖f s‖ ^ 2 =
      ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) *
        (LinearMap.trace ℂ (W i)
          (normalizedFourierTransform f (ρ i) ∘ₗ
            (normalizedFourierTransform f (ρ i)).adjoint)).re := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp := TauCeti.plancherel_unitary ρ hind hcard hunit f
  have hadj : ∀ i : ι, (TauCeti.fourierTransform f (ρ i)).adjoint =
      (Fintype.card G : ℂ) • (normalizedFourierTransform f (ρ i)).adjoint := fun i ↦ by
    rw [fourierTransform_eq_card_smul_normalized, map_smulₛₗ, map_natCast (starRingEnd ℂ)]
  have hre_nat : ∀ (n : ℕ) (z : ℂ), ((n : ℂ) * z).re = (n : ℝ) * z.re :=
    fun n z ↦ by simp [Complex.mul_re]
  simp_rw [hadj, fourierTransform_eq_card_smul_normalized, LinearMap.smul_comp, LinearMap.comp_smul,
    map_smul, smul_eq_mul, hre_nat] at hp
  rw [hp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hG]

end NormalizedInversionAndPlancherel

/-! ### 3. Subgroup Trivial-Representation Projector -/

section SubgroupProjector

/-- Subgroup trivial-representation averaging operator
$\tau_H(\rho) = |H|^{-1} \sum_{h \in H} \rho(h)$ on a $k$-linear representation $(\rho, V)$ of $G$
over a field $k$. -/
noncomputable def subgroupTrivialProjector {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] : V →ₗ[k] V :=
  ρ.asAlgebraHom (MonoidAlgebra.subgroupTrivialIdempotent k H)

/-- Explicit definition of `Representation.subgroupTrivialProjector`. -/
theorem subgroupTrivialProjector_def {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] :
    subgroupTrivialProjector ρ H =
      ρ.asAlgebraHom (MonoidAlgebra.subgroupTrivialIdempotent k H) :=
  (rfl)

/-- Pointwise formula for `Representation.subgroupTrivialProjector`. -/
@[simp, grind =]
theorem subgroupTrivialProjector_apply {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (v : V) :
    subgroupTrivialProjector ρ H v = ((Fintype.card H : k)⁻¹) • ∑ h : H, ρ h.val v := by
  rw [subgroupTrivialProjector_def, MonoidAlgebra.subgroupTrivialIdempotent_def, map_smul,
    map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]

/-- Over a characteristic-zero field $k$, `Representation.subgroupTrivialProjector` is
idempotent. -/
@[simp, grind =]
theorem subgroupTrivialProjector_comp_self {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] :
    subgroupTrivialProjector ρ H ∘ₗ subgroupTrivialProjector ρ H =
      subgroupTrivialProjector ρ H := by
  rw [subgroupTrivialProjector_def, ← Module.End.mul_eq_comp, ← map_mul,
    MonoidAlgebra.isIdempotentElem_subgroupTrivialIdempotent]

/-- In a unitary representation over $\mathbb{R}$ or $\mathbb{C}$, $\tau_H(\rho)$ is a symmetric
projection (orthogonal projector onto $V^H$). -/
theorem isSymmetricProjection_subgroupTrivialProjector {k G V : Type*} [RCLike k]
    [Group G] [NormedAddCommGroup V] [InnerProductSpace k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H]
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_k = ⟪u, v⟫_k) :
    (subgroupTrivialProjector ρ H).IsSymmetricProjection :=
  Representation.isSymmetricProjection_asAlgebraHom ρ hunit
    (subgroupTrivialIdempotent_coeff_inv_eq_star k H)
    (MonoidAlgebra.isIdempotentElem_subgroupTrivialIdempotent k H)

/-- In a finite-dimensional unitary complex representation,
$\tau_H(\rho)^\dagger = \tau_H(\rho)$. -/
theorem adjoint_subgroupTrivialProjector {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (subgroupTrivialProjector ρ H).adjoint = subgroupTrivialProjector ρ H := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro u v
  exact (isSymmetricProjection_subgroupTrivialProjector ρ H hunit).isSymmetric u v

/-- Left $H$-invariance of `Representation.subgroupTrivialProjector`. -/
@[simp, grind =]
theorem rep_comp_subgroupTrivialProjector {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (h : H) :
    ρ h.val ∘ₗ subgroupTrivialProjector ρ H = subgroupTrivialProjector ρ H := by
  rw [subgroupTrivialProjector_def, ← Representation.asAlgebraHom_of ρ h.val,
    ← Module.End.mul_eq_comp, ← map_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_subgroupTrivialIdempotent]

/-- Right $H$-invariance of `Representation.subgroupTrivialProjector`. -/
@[simp, grind =]
theorem subgroupTrivialProjector_comp_rep {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (h : H) :
    subgroupTrivialProjector ρ H ∘ₗ ρ h.val = subgroupTrivialProjector ρ H := by
  rw [subgroupTrivialProjector_def, ← Representation.asAlgebraHom_of ρ h.val,
    ← Module.End.mul_eq_comp, ← map_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.subgroupTrivialIdempotent_mul_single]

/-- Fixed-point characterization of `Representation.subgroupTrivialProjector` over a
characteristic-zero field $k$:
$\tau_H(\rho) v = v \iff \forall h \in H,\; \rho(h) v = v$. -/
theorem subgroupTrivialProjector_apply_eq_self_iff {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (v : V) :
    subgroupTrivialProjector ρ H v = v ↔ ∀ h : H, ρ h.val v = v := by
  constructor
  · intro hv h
    have hcomp := LinearMap.congr_fun (rep_comp_subgroupTrivialProjector ρ H h) v
    rw [LinearMap.comp_apply, hv] at hcomp
    exact hcomp
  · intro hfix
    rw [subgroupTrivialProjector_apply]
    simp_rw [hfix]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
    have hH : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_smul, inv_mul_cancel₀ hH, one_smul]

/-- Over a characteristic-zero field $k$, the range of `Representation.subgroupTrivialProjector`
equals the $H$-invariant subspace `invariants (ρ.comp H.subtype)`. -/
@[simp, grind =]
theorem range_subgroupTrivialProjector_eq_invariants {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] :
    LinearMap.range (subgroupTrivialProjector ρ H) = invariants (ρ.comp H.subtype) := by
  ext v
  rw [LinearMap.mem_range, mem_invariants]
  constructor
  · rintro ⟨u, rfl⟩ h
    have hcomp := LinearMap.congr_fun (rep_comp_subgroupTrivialProjector ρ H h) u
    rwa [LinearMap.comp_apply] at hcomp
  · intro hv
    exact ⟨v, (subgroupTrivialProjector_apply_eq_self_iff ρ H v).mpr hv⟩

/-- Over a characteristic-zero field $k$, `Representation.subgroupTrivialProjector` is a linear
projection onto the $H$-invariant subspace `invariants (ρ.comp H.subtype)`. -/
theorem isProj_subgroupTrivialProjector {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H] :
    LinearMap.IsProj (invariants (ρ.comp H.subtype)) (subgroupTrivialProjector ρ H) := by
  refine ⟨fun v h ↦ ?_, fun v hv ↦ ?_⟩
  · have hcomp := LinearMap.congr_fun (rep_comp_subgroupTrivialProjector ρ H h) v
    rwa [LinearMap.comp_apply] at hcomp
  · exact (subgroupTrivialProjector_apply_eq_self_iff ρ H v).mpr hv

/-- Vanishing of $\tau_H(\rho)$ when the restriction $\rho|_H$ is irreducible and nontrivial. -/
theorem subgroupTrivialProjector_eq_zero_of_isIrreducible_res {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    [IsIrreducible (ρ.comp H.subtype : Representation ℂ H V)]
    (hnt : ∃ h : H, ρ h.val ≠ 1) :
    subgroupTrivialProjector ρ H = 0 := by
  ext v
  rw [subgroupTrivialProjector_apply, LinearMap.zero_apply]
  have hsum : (∑ h : H, (ρ.comp H.subtype : Representation ℂ H V) h) = 0 :=
    TauCeti.sum_rep_eq_zero_of_isIrreducible (ρ.comp H.subtype : Representation ℂ H V) hnt
  have hv : (∑ h : H, ρ h.val v) = 0 := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hsum v
  rw [hv, smul_zero]

/-- If $f : G \to \mathbb{C}$ is right-$H$-invariant ($f(g h) = f(g)$ for all $h \in H$), then
$\widehat{f}_{\mathrm{norm}}(\rho) \circ \tau_H(\rho) = \widehat{f}_{\mathrm{norm}}(\rho)$. -/
theorem normalizedFourierTransform_comp_subgroupTrivialProjector_eq_self
    {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    {f : G → ℂ} (H : Subgroup G) [Fintype H]
    (hf : ∀ (g : G) (h : H), f (g * h.val) = f g) (ρ : Representation ℂ G V) :
    normalizedFourierTransform f ρ ∘ₗ subgroupTrivialProjector ρ H =
      normalizedFourierTransform f ρ := by
  ext v
  simp only [LinearMap.comp_apply, normalizedFourierTransform_apply,
    subgroupTrivialProjector_apply, map_smul, map_sum]
  simp_rw [Finset.smul_sum]
  have hterm : ∀ h : H, (∑ g : G, (Fintype.card H : ℂ)⁻¹ • (Fintype.card G : ℂ)⁻¹ •
      f g • ρ g (ρ h.val v)) =
      (Fintype.card H : ℂ)⁻¹ • ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, f g • ρ g v) := fun h ↦ by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h.val) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulRight, ← mul_apply_eq_comp, ← map_mul]
    rw [hf g h, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hH, one_smul, ← Finset.smul_sum]

/-- Left-coset factorization of $\widehat{f}_{\mathrm{norm}}(\rho)$ for right-$H$-invariant $f$:
$\widehat{f}_{\mathrm{norm}}(\rho) = \frac{|H|}{|G|} \sum_{q \in G/H}
f(q.\mathrm{out})\,\rho(q.\mathrm{out}) \circ \tau_H(\rho)$. -/
theorem normalizedFourierTransform_eq_coset_sum_comp_subgroupTrivialProjector
    {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    {f : G → ℂ} (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)]
    (hf : ∀ (g : G) (h : H), f (g * h.val) = f g) (ρ : Representation ℂ G V) :
    normalizedFourierTransform f ρ =
      ((Fintype.card H : ℂ) / (Fintype.card G : ℂ)) •
        ∑ q : G ⧸ H, f q.out • (ρ q.out ∘ₗ subgroupTrivialProjector ρ H) := by
  classical
  ext v
  simp only [normalizedFourierTransform_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, subgroupTrivialProjector_apply, map_smul, map_sum]
  simp_rw [Finset.smul_sum]
  have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoset : (∑ q : G ⧸ H, ∑ h : H, ((Fintype.card H : ℂ) / (Fintype.card G : ℂ)) •
      f q.out • (Fintype.card H : ℂ)⁻¹ • ρ q.out (ρ h.val v)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ q : G ⧸ H, ∑ h : H, f (q.out * h.val) • ρ (q.out * h.val) v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hf q.out h, ← mul_apply_eq_comp, ← map_mul, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hH]
  rw [← Finset.smul_sum, hcoset]
  congr 1
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk (s := H)) (fun g : G ↦ f g • ρ g v)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let eqv : H ≃ { x : G // (x : G ⧸ H) = q } :=
    { toFun := fun h ↦ ⟨q.out * h.val, by
        rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']⟩
      invFun := fun x ↦ ⟨q.out⁻¹ * x.val,
        QuotientGroup.leftRel_apply.mp
          (Quotient.exact' ((QuotientGroup.out_eq' q).trans x.property.symm))⟩
      left_inv := fun h ↦ Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left _ _) }
  exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm

end SubgroupProjector

/-! ### 4. Boundary Specializations and Linear-Character Dichotomy -/

section BoundaryAndCharacters

/-- On the trivial subgroup $\bot \le G$, $\tau_\bot(\rho) = \mathrm{id}_V$. -/
@[simp, grind =]
theorem subgroupTrivialProjector_bot {k G V : Type*} [Field k]
    [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    subgroupTrivialProjector ρ (⊥ : Subgroup G) = LinearMap.id := by
  rw [subgroupTrivialProjector_def, MonoidAlgebra.subgroupTrivialIdempotent_bot, map_one,
    Module.End.one_eq_id]

/-- On a trivial representation $\rho$, $\tau_H(\rho) = \mathrm{id}_V$ for every finite subgroup
$H \le G$. -/
@[simp, grind =]
theorem subgroupTrivialProjector_of_isTrivial {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsTrivial] (H : Subgroup G) [Fintype H] :
    subgroupTrivialProjector ρ H = LinearMap.id := by
  ext v
  exact (subgroupTrivialProjector_apply_eq_self_iff ρ H v).mpr fun h ↦ ρ.isTrivial_apply h.val v

/-- On the full subgroup $\top \le G$ of a group $G$ with finite $\top$, $\tau_\top(\rho) = 0$ for
every nontrivial finite-dimensional irreducible complex representation $\rho$. -/
theorem subgroupTrivialProjector_top_eq_zero_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [Fintype (⊤ : Subgroup G)]
    (hnt : ∃ g : G, ρ g ≠ 1) :
    subgroupTrivialProjector ρ (⊤ : Subgroup G) = 0 := by
  let _ : Fintype G := Fintype.ofEquiv (⊤ : Subgroup G) Subgroup.topEquiv.toEquiv
  ext v
  rw [subgroupTrivialProjector_apply, LinearMap.zero_apply]
  have hsum : (∑ g : G, ρ g) = 0 := TauCeti.sum_rep_eq_zero_of_isIrreducible ρ hnt
  have htop : (∑ h : (⊤ : Subgroup G), ρ h.val v) = ∑ g : G, ρ g v :=
    Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ rfl
  have hv : (∑ g : G, ρ g v) = 0 := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hsum v
  rw [htop, hv, smul_zero]

/-- Dichotomy for `Representation.subgroupTrivialProjector` on the 1-dimensional representation
associated to a linear character $\chi : G \to k^\times$: $\tau_H(\rho_\chi)$ is $\mathrm{id}_k$
when $\chi|_H = 1$ and $0$ otherwise. -/
theorem subgroupTrivialProjector_ofLinearCharacter {k G : Type*} [Field k] [CharZero k] [Group G]
    (χ : G →* kˣ) (H : Subgroup G) [Fintype H] [Decidable (∀ h : H, χ h.val = 1)] :
    subgroupTrivialProjector (ofLinearCharacter χ) H =
      if ∀ h : H, χ h.val = 1 then LinearMap.id else 0 := by
  split_ifs with htriv
  · apply LinearMap.ext
    intro x
    exact (subgroupTrivialProjector_apply_eq_self_iff (ofLinearCharacter χ) H x).mpr fun h ↦ by
      rw [ofLinearCharacter_apply, htriv h, Units.val_one, one_mul]
  · push Not at htriv
    obtain ⟨h₀, hh₀⟩ := htriv
    apply LinearMap.ext
    intro x
    rw [subgroupTrivialProjector_apply, LinearMap.zero_apply]
    simp_rw [ofLinearCharacter_apply]
    have hmul : ((χ h₀.val : k) - 1) * ∑ h : H, (χ h.val : k) * x = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_zero]
      refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun h ↦ ?_
      simp [← mul_assoc, ← Units.val_mul, ← map_mul]
    have hne : (χ h₀.val : k) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hh₀ (Units.ext h)
    have hzero : (∑ h : H, (χ h.val : k) * x) = 0 := (mul_eq_zero.mp hmul).resolve_left hne
    rw [hzero, smul_zero]

/-- Concrete benchmark on the complex sign representation of $\mathbb{Z}^\times = \{\pm 1\}$:
the representation is unitary, irreducible, and nontrivial on $\mathbb{Z}^\times$, with
$\tau_\bot = \mathrm{id}_{\mathbb{C}}$ and $\tau_{\langle -1 \rangle} = 0$ on the full cyclic
group $\langle -1 \rangle = \top$. -/
theorem subgroupTrivialProjector_unitsInt_sign :
    let χ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
    let ρ : Representation ℂ ℤˣ ℂ := ofLinearCharacter χ
    ρ.IsIrreducible ∧
      (∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
      (∃ g : ℤˣ, ρ g ≠ 1) ∧
      Subgroup.zpowers (-1 : ℤˣ) = ⊤ ∧
      subgroupTrivialProjector ρ (⊥ : Subgroup ℤˣ) = LinearMap.id ∧
      subgroupTrivialProjector ρ (Subgroup.zpowers (-1 : ℤˣ)) = 0 := by
  intro χ ρ
  have hχm1 : (χ (-1 : ℤˣ) : ℂ) = -1 := by simp [χ]
  have hnt : ∃ g : ℤˣ, ρ g ≠ 1 := ⟨-1, fun h ↦ by
    have h1 := LinearMap.congr_fun h (1 : ℂ)
    rw [ofLinearCharacter_apply, one_apply_eq_self, mul_one, hχm1] at h1
    norm_num at h1⟩
  have hzpow : Subgroup.zpowers (-1 : ℤˣ) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers (-1 : ℤˣ)
  refine ⟨inferInstance, ?_, hnt, hzpow, subgroupTrivialProjector_bot ρ, ?_⟩
  · intro g u v
    rw [ofLinearCharacter_apply, ofLinearCharacter_apply, ← smul_eq_mul, ← smul_eq_mul,
      inner_smul_left, inner_smul_right, ← mul_assoc]
    have hsq : starRingEnd ℂ (χ g : ℂ) * (χ g : ℂ) = 1 := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [χ]
    rw [hsq, one_mul]
  · classical
    rw [subgroupTrivialProjector_ofLinearCharacter, ite_eq_right_iff]
    intro hall
    have hm1 := congrArg Units.val (hall ⟨-1, Subgroup.mem_zpowers (-1 : ℤˣ)⟩)
    rw [hχm1, Units.val_one] at hm1
    norm_num at hm1

end BoundaryAndCharacters

end Representation
