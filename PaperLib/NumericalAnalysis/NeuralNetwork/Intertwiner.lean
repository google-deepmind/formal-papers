module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import TauCeti.LinearAlgebra.Monomial

/-!
# Intertwiner Groups of Activation Maps

This module formalizes linear and rectangular intertwiner symmetries for neural network activation
maps on modules and coordinate spaces, following Godfrey et al. (2022). Given a map `φ : V → V`
on an `R`-module `V`, its intertwiner subgroup consists of all linear automorphisms
`A : V ≃ₗ[R] V` admitting a companion linear automorphism `B : V ≃ₗ[R] V` with `φ ∘ A = B ∘ φ`.

For rectangular linear maps `A : V₁ →ₗ[R] V₂`, `NeuralNetwork.IsRectangularIntertwiner` uses the
output-side convention `A ∘ φ₁ = φ₂ ∘ B`; when `A ∈ intertwinerSubgroup R φ` with companion `B`,
the relation `φ ∘ A = B ∘ φ` means `B` (and likewise `B.symm` via `B.symm ∘ φ = φ ∘ A.symm`)
satisfies the rectangular intertwiner equation.

## Main declarations

- `NeuralNetwork.intertwinerSubgroup`: subgroup of `V ≃ₗ[R] V` intertwining `φ : V → V`.
- `NeuralNetwork.IsRectangularIntertwiner`: rectangular linear map `A : V₁ →ₗ[R] V₂` admitting
  `B : V₁ →ₗ[R] V₂` with `A ∘ φ₁ = φ₂ ∘ B`.
- `NeuralNetwork.intertwinerSubgroup_id`: the intertwiner subgroup of `id` is `⊤`.
- `NeuralNetwork.permutationGroup_le_intertwinerSubgroup`: `TauCeti.permutationGroup R ι` lies
  in the intertwiner subgroup of every coordinatewise map `x ↦ (σ (x i))_i`.
- `NeuralNetwork.monomialEquiv_mem_intertwinerSubgroup_of_odd`: signed permutations belong to
  the intertwiner subgroup of any odd coordinatewise activation.
- `NeuralNetwork.monomialEquiv_mem_intertwinerSubgroup_of_even`: signed permutations belong to
  the intertwiner subgroup of any even coordinatewise activation.
- `NeuralNetwork.monomialGroup_le_intertwinerSubgroup_of_homog`: full monomial subgroup
  containment for multiplicative-equivariant activations (including power activations `t ^ m`).
- `NeuralNetwork.posMonomialEquiv_mem_intertwinerSubgroup_of_posHomog`: positive monomial
  symmetries for positively homogeneous activations (such as ReLU).
- `NeuralNetwork.intertwinerSubgroup_quadAddId_eq_permutationGroup`: exact characterization
  showing that `σ(t) = t + t ^ 2` has intertwiner subgroup equal to `TauCeti.permutationGroup ℝ ι`.
- `NeuralNetwork.not_mem_intertwinerSubgroup_quadAddId_shear`: sharpness counterexample showing
  a shear automorphism does not intertwine `t + t ^ 2` on `Fin 2 → ℝ`.

## References

* Vahid Shahverdi, Giovanni Luca Marchetti, Georg Bökman, Kathlén Kohn, *Identifiable
  Equivariant Networks are Layerwise Equivariant*, arXiv:2601.21645 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace NeuralNetwork

section General

variable (R : Type*) [Semiring R] {V : Type*} [AddCommMonoid V] [Module R V]

/-- The **intertwiner group** of a map `φ : V → V` on an `R`-module `V`, consisting of all linear
automorphisms `A : V ≃ₗ[R] V` for which there exists `B : V ≃ₗ[R] V` satisfying `φ ∘ A = B ∘ φ`. -/
def intertwinerSubgroup (φ : V → V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {A | ∃ B : V ≃ₗ[R] V, φ ∘ A = B ∘ φ}
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by
    rintro A₁ A₂ ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
    refine ⟨B₁ * B₂, ?_⟩
    ext x
    change φ (A₁ (A₂ x)) = B₁ (B₂ (φ x))
    have h₁x := congrFun h₁ (A₂ x)
    have h₂x := congrFun h₂ x
    simp only [Function.comp_apply] at h₁x h₂x
    rw [h₁x, h₂x]
  inv_mem' := by
    rintro A ⟨B, h⟩
    refine ⟨B⁻¹, ?_⟩
    ext x
    change φ (A.symm x) = B.symm (φ x)
    have hx := congrFun h (A.symm x)
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply] at hx
    rw [hx, LinearEquiv.symm_apply_apply]

/-- Membership characterization of `NeuralNetwork.intertwinerSubgroup`. -/
lemma mem_intertwinerSubgroup_iff {φ : V → V} {A : V ≃ₗ[R] V} :
    A ∈ intertwinerSubgroup R φ ↔ ∃ B : V ≃ₗ[R] V, φ ∘ A = B ∘ φ :=
  Iff.rfl

/-- Every linear automorphism intertwines the identity map on `V`. -/
@[simp]
theorem intertwinerSubgroup_id :
    intertwinerSubgroup R (id : V → V) = ⊤ := by
  ext A
  simp only [Subgroup.mem_top, iff_true]
  exact ⟨A, rfl⟩

/-- A linear map `A : V₁ →ₗ[R] V₂` is a **rectangular intertwiner** from `φ₁ : V₁ → V₁` to
`φ₂ : V₂ → V₂` if there exists `B : V₁ →ₗ[R] V₂` such that `A ∘ φ₁ = φ₂ ∘ B`.

Note the composition-side convention relative to `intertwinerSubgroup`: whereas
`A ∈ intertwinerSubgroup R φ` requires `φ ∘ A = B ∘ φ` (so the companion `B` satisfies
`B ∘ φ = φ ∘ A`), `IsRectangularIntertwiner R φ₁ φ₂ A` places `A` on the output side
`A ∘ φ₁ = φ₂ ∘ B`. -/
def IsRectangularIntertwiner {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (φ₁ : V₁ → V₁) (φ₂ : V₂ → V₂) (A : V₁ →ₗ[R] V₂) : Prop :=
  ∃ B : V₁ →ₗ[R] V₂, A ∘ φ₁ = φ₂ ∘ B

/-- Definitional unfolding of `NeuralNetwork.IsRectangularIntertwiner` as an equality. -/
lemma isRectangularIntertwiner_def {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (φ₁ : V₁ → V₁) (φ₂ : V₂ → V₂) (A : V₁ →ₗ[R] V₂) :
    IsRectangularIntertwiner R φ₁ φ₂ A = (∃ B : V₁ →ₗ[R] V₂, A ∘ φ₁ = φ₂ ∘ B) := by
  rfl

/-- Equivalence characterization of `NeuralNetwork.IsRectangularIntertwiner`. -/
lemma isRectangularIntertwiner_iff {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] (φ₁ : V₁ → V₁) (φ₂ : V₂ → V₂) (A : V₁ →ₗ[R] V₂) :
    IsRectangularIntertwiner R φ₁ φ₂ A ↔ ∃ B : V₁ →ₗ[R] V₂, A ∘ φ₁ = φ₂ ∘ B :=
  Iff.rfl

/-- If `A ∈ intertwinerSubgroup R φ` with companion automorphism `B` (`φ ∘ A = B ∘ φ`), then
`B.symm` is a rectangular intertwiner from `φ` to `φ` witnessing `B.symm ∘ φ = φ ∘ A.symm`. -/
theorem isRectangularIntertwiner_comp_of_mem_intertwinerSubgroup {φ : V → V}
    {A : V ≃ₗ[R] V} (hA : A ∈ intertwinerSubgroup R φ) :
    ∃ B : V ≃ₗ[R] V, IsRectangularIntertwiner R φ φ (B.symm : V →ₗ[R] V) ∧
      (B.symm : V →ₗ[R] V) ∘ φ = φ ∘ (A.symm : V →ₗ[R] V) := by
  obtain ⟨B, hB⟩ := (mem_intertwinerSubgroup_iff R).mp hA
  have hcomp : (B.symm : V →ₗ[R] V) ∘ φ = φ ∘ (A.symm : V →ₗ[R] V) := by
    ext x
    have hx := congrFun hB (A.symm x)
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at hx ⊢
    rw [hx, LinearEquiv.symm_apply_apply]
  exact ⟨B, ⟨(A.symm : V →ₗ[R] V), hcomp⟩, hcomp⟩

end General

section Coordinatewise

/-- Every coordinate permutation in `TauCeti.permutationGroup R ι` belongs to the intertwiner
subgroup of any coordinatewise activation map `fun (x : ι → R) i ↦ σ (x i)`. -/
theorem permutationGroup_le_intertwinerSubgroup (R ι : Type*) [Semiring R] (σ : R → R) :
    TauCeti.permutationGroup R ι ≤ intertwinerSubgroup R (fun (x : ι → R) i ↦ σ (x i)) := by
  intro A hA
  obtain ⟨e, rfl⟩ := TauCeti.mem_permutationGroup.mp hA
  refine ⟨LinearEquiv.funCongrLeft R R e.symm, ?_⟩
  ext x j
  rfl

/-- Finite-dimensional specialization of `permutationGroup_le_intertwinerSubgroup` to
`NeuralNetwork.multidimAct σ` on `Fin d → ℝ`. -/
theorem permutationGroup_le_intertwinerSubgroup_multidimAct (d : ℕ) (σ : ℝ → ℝ) :
    TauCeti.permutationGroup ℝ (Fin d) ≤ intertwinerSubgroup ℝ (multidimAct σ (d := d)) := by
  have hact : multidimAct σ (d := d) = fun (x : Fin d → ℝ) i ↦ σ (x i) :=
    funext fun x ↦ multidimAct_def σ x
  rw [hact]
  exact permutationGroup_le_intertwinerSubgroup ℝ (Fin d) σ

/-- Any signed permutation (`u i = 1 ∨ u i = -1`) belongs to the intertwiner subgroup of an odd
coordinatewise activation `σ` (`∀ t, σ (-t) = -σ t`). -/
theorem monomialEquiv_mem_intertwinerSubgroup_of_odd (R ι : Type*) [CommRing R] (σ : R → R)
    (hodd : ∀ t : R, σ (-t) = -σ t) (u : ι → Rˣ) (hu : ∀ i, (u i : R) = 1 ∨ (u i : R) = -1)
    (e : Equiv.Perm ι) :
    TauCeti.monomialEquiv u e ∈ intertwinerSubgroup R (fun (x : ι → R) i ↦ σ (x i)) := by
  refine ⟨TauCeti.monomialEquiv u e, ?_⟩
  ext x j
  simp only [Function.comp_apply, TauCeti.monomialEquiv_apply]
  rcases hu (e.symm j) with h1 | hneg1
  · simp [h1]
  · simp [hneg1, hodd]

/-- Any signed permutation (`u i = 1 ∨ u i = -1`) belongs to the intertwiner subgroup of an even
coordinatewise activation `σ` (`∀ t, σ (-t) = σ t`). -/
theorem monomialEquiv_mem_intertwinerSubgroup_of_even (R ι : Type*) [CommRing R] (σ : R → R)
    (heven : ∀ t : R, σ (-t) = σ t) (u : ι → Rˣ) (hu : ∀ i, (u i : R) = 1 ∨ (u i : R) = -1)
    (e : Equiv.Perm ι) :
    TauCeti.monomialEquiv u e ∈ intertwinerSubgroup R (fun (x : ι → R) i ↦ σ (x i)) := by
  refine ⟨LinearEquiv.funCongrLeft R R e.symm, ?_⟩
  ext x j
  simp only [Function.comp_apply, TauCeti.monomialEquiv_apply, LinearEquiv.funCongrLeft_apply]
  rcases hu (e.symm j) with h1 | hneg1
  · simp [h1]
  · simp [hneg1, heven]

/-- If every unit `u : Rˣ` scales through `σ` via some unit `v : Rˣ` (`σ (u * t) = v * σ t`),
then the full monomial group `TauCeti.monomialGroup R ι` lies in the intertwiner subgroup. -/
theorem monomialGroup_le_intertwinerSubgroup_of_homog (R ι : Type*) [CommSemiring R] (σ : R → R)
    (hhom : ∀ u : Rˣ, ∃ v : Rˣ, ∀ t : R, σ ((u : R) * t) = (v : R) * σ t) :
    TauCeti.monomialGroup R ι ≤ intertwinerSubgroup R (fun (x : ι → R) i ↦ σ (x i)) := by
  intro A hA
  obtain ⟨u, e, rfl⟩ := TauCeti.mem_monomialGroup.mp hA
  choose v hv using hhom
  refine ⟨TauCeti.monomialEquiv (fun i ↦ v (u i)) e, ?_⟩
  ext x j
  simp only [Function.comp_apply, TauCeti.monomialEquiv_apply]
  exact hv (u (e.symm j)) (x (e.symm j))

/-- For any power activation `t ↦ t ^ m` over a commutative semiring `R`, the full monomial
group `TauCeti.monomialGroup R ι` lies in its intertwiner subgroup. -/
theorem monomialGroup_le_intertwinerSubgroup_pow (R ι : Type*) [CommSemiring R] (m : ℕ) :
    TauCeti.monomialGroup R ι ≤ intertwinerSubgroup R (fun (x : ι → R) i ↦ (x i) ^ m) := by
  refine monomialGroup_le_intertwinerSubgroup_of_homog R ι (fun t ↦ t ^ m) fun u ↦ ⟨u ^ m, ?_⟩
  intro t
  simp only [Units.val_pow_eq_pow_val, mul_pow]

/-- Any positive monomial transformation (`0 < (u i : ℝ)`) belongs to the intertwiner subgroup
of a positively homogeneous real activation `σ` (`0 < c → σ (c * t) = c * σ t`). -/
theorem posMonomialEquiv_mem_intertwinerSubgroup_of_posHomog (ι : Type*) (σ : ℝ → ℝ)
    (hpos : ∀ c t : ℝ, 0 < c → σ (c * t) = c * σ t) (u : ι → ℝˣ)
    (hu : ∀ i, 0 < (u i : ℝ)) (e : Equiv.Perm ι) :
    TauCeti.monomialEquiv u e ∈ intertwinerSubgroup ℝ (fun (x : ι → ℝ) i ↦ σ (x i)) := by
  refine ⟨TauCeti.monomialEquiv u e, ?_⟩
  ext x j
  simp only [Function.comp_apply, TauCeti.monomialEquiv_apply]
  exact hpos (u (e.symm j)) (x (e.symm j)) (hu (e.symm j))

/-- Positive monomial transformations belong to the intertwiner subgroup of `relu` on
`Fin d → ℝ`. -/
theorem posMonomialEquiv_mem_intertwinerSubgroup_relu (d : ℕ) (u : Fin d → ℝˣ)
    (hu : ∀ i, 0 < (u i : ℝ)) (e : Equiv.Perm (Fin d)) :
    TauCeti.monomialEquiv u e ∈
      intertwinerSubgroup ℝ (multidimAct (fun t : ℝ ↦ max 0 t) (d := d)) := by
  have hact : multidimAct (fun t : ℝ ↦ max 0 t) (d := d) =
      fun (x : Fin d → ℝ) i ↦ max 0 (x i) :=
    funext fun x ↦ multidimAct_def _ x
  rw [hact]
  refine posMonomialEquiv_mem_intertwinerSubgroup_of_posHomog (Fin d) (fun t ↦ max 0 t)
    (fun c t hc ↦ ?_) u hu e
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]

end Coordinatewise

section QuadAddId

private lemma quadAddId_linear_eq_and_sq {ι : Type*}
    {A B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (h : (fun (x : ι → ℝ) i ↦ x i + (x i) ^ 2) ∘ A =
      B ∘ (fun (x : ι → ℝ) i ↦ x i + (x i) ^ 2)) (x : ι → ℝ) (k : ι) :
    A x k = B x k ∧ (A x k) ^ 2 = B (fun j ↦ (x j) ^ 2) k := by
  have h1 := congrFun (congrFun h x) k
  have hneg := congrFun (congrFun h (-x)) k
  simp only [Function.comp_apply, map_neg, Pi.neg_apply, neg_sq] at h1 hneg
  have hBsum : B (fun i ↦ x i + x i ^ 2) k = B x k + B (fun j ↦ x j ^ 2) k := by
    have hadd : (fun i ↦ x i + x i ^ 2) = x + (fun j ↦ x j ^ 2) := rfl
    rw [hadd, map_add, Pi.add_apply]
  have hBsub : B (fun i ↦ -x i + x i ^ 2) k = -B x k + B (fun j ↦ x j ^ 2) k := by
    have hadd : (fun i ↦ -x i + x i ^ 2) = -x + (fun j ↦ x j ^ 2) := rfl
    rw [hadd, map_add, map_neg, Pi.add_apply, Pi.neg_apply]
  rw [hBsum] at h1
  rw [hBsub] at hneg
  constructor <;> linarith

private lemma quadAddId_entry_zero_or_one {ι : Type*} [DecidableEq ι]
    {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hsq : ∀ (x : ι → ℝ) (k : ι), (A x k) ^ 2 = A (fun j ↦ (x j) ^ 2) k)
    (k j : ι) :
    A (Pi.single j (1 : ℝ)) k = 0 ∨ A (Pi.single j (1 : ℝ)) k = 1 := by
  have h := hsq (Pi.single j (1 : ℝ)) k
  have hsq1 : (fun m ↦ ((Pi.single j (1 : ℝ) : ι → ℝ) m) ^ 2) = Pi.single j (1 : ℝ) := by
    ext m
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm]
  rw [hsq1] at h
  have hfac : A (Pi.single j (1 : ℝ)) k * (A (Pi.single j (1 : ℝ)) k - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma quadAddId_row_unique {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hsq : ∀ (x : ι → ℝ) (k : ι), (A x k) ^ 2 = A (fun j ↦ (x j) ^ 2) k)
    (k : ι) :
    ∃! j : ι, A (Pi.single j (1 : ℝ)) k = 1 := by
  let _ := Fintype.ofFinite ι
  have hex : ∃ j : ι, A (Pi.single j (1 : ℝ)) k = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ j : ι, A (Pi.single j (1 : ℝ)) k = 0 := fun j ↦
      (quadAddId_entry_zero_or_one hsq k j).resolve_right (hnone j)
    obtain ⟨x, hx⟩ := A.surjective (Pi.single k (1 : ℝ))
    have hxk : A x k = 1 := by simp [hx]
    have hxdecomp : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hzero : A x k = 0 := by
      conv_lhs => rw [hxdecomp]
      simp [map_sum, map_smul, Finset.sum_apply, hall0]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hne
  have hsum := hsq (Pi.single j₀ (1 : ℝ) + Pi.single j (1 : ℝ)) k
  have hsqsum : (fun m ↦ ((Pi.single j₀ (1 : ℝ) + Pi.single j (1 : ℝ) : ι → ℝ) m) ^ 2) =
      Pi.single j₀ (1 : ℝ) + Pi.single j (1 : ℝ) := by
    ext m
    by_cases h1 : m = j₀ <;> by_cases h2 : m = j
    · subst h1; exact False.elim (hne h2.symm)
    · subst h1; simp [Ne.symm hne]
    · subst h2; simp [hne]
    · simp [h1, h2]
  rw [hsqsum, map_add, Pi.add_apply, hj₀, hj] at hsum
  linarith

/-- For the activation `σ(t) = t + t ^ 2` on a finite coordinate space `ι → ℝ`, the intertwiner
subgroup equals `TauCeti.permutationGroup ℝ ι`. -/
theorem intertwinerSubgroup_quadAddId_eq_permutationGroup (ι : Type*) [Finite ι] :
    intertwinerSubgroup ℝ (fun (x : ι → ℝ) i ↦ x i + (x i) ^ 2) =
      TauCeti.permutationGroup ℝ ι := by
  classical
  let _ := Fintype.ofFinite ι
  refine le_antisymm ?_ (permutationGroup_le_intertwinerSubgroup ℝ ι (fun t ↦ t + t ^ 2))
  intro A hA
  obtain ⟨B, hB⟩ := (mem_intertwinerSubgroup_iff ℝ).mp hA
  have hAB : A = B := by
    ext x k
    exact (quadAddId_linear_eq_and_sq hB x k).1
  subst hAB
  have hsq : ∀ (x : ι → ℝ) (k : ι), (A x k) ^ 2 = A (fun j ↦ (x j) ^ 2) k :=
    fun x k ↦ (quadAddId_linear_eq_and_sq hB x k).2
  choose f hf_one hf_uniq using fun k ↦ quadAddId_row_unique hsq k
  have hf_apply : ∀ (x : ι → ℝ) (k : ι), A x k = x (f k) := by
    intro x k
    have hxdecomp : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxdecomp]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (f k)]
    · rw [hf_one k, mul_one]
    · intro j _ hne
      rcases quadAddId_entry_zero_or_one hsq k j with h0 | h1
      · simp [h0]
      · exact False.elim (hne (hf_uniq k j h1))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfk
    obtain ⟨x, hx⟩ := A.surjective (Pi.single k₁ (1 : ℝ))
    have h1 : A x k₁ = 1 := by simp [hx]
    have h2 : A x k₂ = (Pi.single k₁ (1 : ℝ) : ι → ℝ) k₂ := by simp [hx]
    rw [hf_apply x k₁] at h1
    rw [hf_apply x k₂, ← hfk] at h2
    have hpi : (Pi.single k₁ (1 : ℝ) : ι → ℝ) k₂ = 1 := h2.symm.trans h1
    by_contra hne
    simp [Ne.symm hne] at hpi
  let e : Equiv.Perm ι := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩)
  refine TauCeti.mem_permutationGroup.mpr ⟨e.symm, ?_⟩
  ext x k
  simp only [LinearEquiv.funCongrLeft_apply, Equiv.symm_symm]
  exact (hf_apply x k).symm

/-- Sharpness counterexample: the shear automorphism `(x₀, x₁) ↦ (x₀ + x₁, x₁)` on `Fin 2 → ℝ`
does not belong to `intertwinerSubgroup ℝ (multidimAct (fun t ↦ t + t ^ 2))`. -/
theorem not_mem_intertwinerSubgroup_quadAddId_shear :
    let shear : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i ↦ if i = 0 then x 0 + x 1 else x 1
        map_add' := fun x y ↦ by
          ext i
          dsimp only [Pi.add_apply]
          by_cases hi : i = 0
          · simp [hi]; ring
          · simp [hi]
        map_smul' := fun c x ↦ by
          ext i
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases hi : i = 0
          · simp [hi]; ring
          · simp [hi]
        invFun := fun y i ↦ if i = 0 then y 0 - y 1 else y 1
        left_inv := fun x ↦ by
          ext i
          fin_cases i <;> simp
        right_inv := fun y ↦ by
          ext i
          fin_cases i <;> simp }
    shear ∉ intertwinerSubgroup ℝ (multidimAct (fun t : ℝ ↦ t + t ^ 2) (d := 2)) := by
  intro shear hmem
  have hact : multidimAct (fun t : ℝ ↦ t + t ^ 2) (d := 2) =
      fun (x : Fin 2 → ℝ) i ↦ x i + (x i) ^ 2 :=
    funext fun x ↦ multidimAct_def _ x
  rw [hact] at hmem
  rw [intertwinerSubgroup_quadAddId_eq_permutationGroup] at hmem
  obtain ⟨e, he⟩ := TauCeti.mem_permutationGroup.mp hmem
  have h0 := congrFun (congrArg (fun (f : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) ↦
    f (fun i : Fin 2 ↦ if i = 0 then 1 else 2)) he) 0
  simp only [LinearEquiv.funCongrLeft_apply] at h0
  change (if e.symm 0 = (0 : Fin 2) then (1 : ℝ) else 2) = 1 + 2 at h0
  split_ifs at h0 <;> norm_num at h0

end QuadAddId

end NeuralNetwork
