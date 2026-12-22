module

public import TauCeti.GroupTheory.Amenable.Finite
public import TauCeti.Topology.Algebra.Group.UCB.Inversion

import TauCeti.Topology.Algebra.Group.UCB.Discrete

/-!
# Right-Invariant and Bi-Invariant Means, Arens Convolution, and Two-Sided Symmetrization

For a topological group `G`, left and right translations act isometrically and order-automorphically
on the Banach lattice-algebra `TauCeti.UCB G` of bounded functions uniformly continuous under small
left multiplication by `(L_g f)(x) = f (g⁻¹ * x)` and `(R_g f)(x) = f (x * g)`. Because `L_g` and
`R_h` commute, `C_g = L_g ∘ R_g` defines an isometric linear conjugation action
`(C_g f)(x) = f (g⁻¹ * x * g)` on `UCB G`.

This module develops right-invariant, bi-invariant, and conjugation-invariant means on `UCB G`,
proves uniqueness of right- and bi-invariant means on finite topological groups and strict
separation of conjugation invariance from one-sided invariance on nontrivial discrete groups,
constructs the Arens orbit operator `T_n : UCB G →L[ℝ] UCB G` and the associative Arens convolution
monoid `(Mean G, conv, eval G 1)` on arbitrary topological groups, and establishes the
von Neumann–Day equivalence between left-invariant, right-invariant, bi-invariant, and
inversion-symmetric bi-invariant means whenever `ucb G = rightUcb G` (including all discrete,
compact, and commutative topological groups).

## Main declarations

- `TauCeti.UCB.conj`, `TauCeti.UCB.conj_apply`, `TauCeti.UCB.conj_symm`,
  `TauCeti.UCB.conj_apply_one`, `TauCeti.UCB.conj_le_conj_iff`,
  `TauCeti.UCB.sum_rightTranslation`:
  isometric conjugation action on `UCB G` and constant sum of right translates on a finite group.
- `TauCeti.Mean.IsRightInvariant`, `TauCeti.Mean.IsBiInvariant`, `TauCeti.Mean.IsConjInvariant`,
  `TauCeti.Mean.IsBiInvariant.isConjInvariant`, `TauCeti.Mean.isConjInvariant_eval_one`,
  `TauCeti.Mean.not_isLeftInvariant_eval`, `TauCeti.Mean.not_isRightInvariant_eval`,
  `TauCeti.Mean.exists_isConjInvariant_not_isLeftInvariant_not_isRightInvariant`,
  `TauCeti.Mean.exists_not_isConjInvariant_of_mul_ne`,
  `TauCeti.Mean.exists_not_isConjInvariant_perm_fin_add_three`:
  right-, bi-, and conjugation-invariant means with nontrivial discrete separation witnesses.
- `TauCeti.Mean.isRightInvariant_uniform`, `TauCeti.Mean.isBiInvariant_uniform`,
  `TauCeti.Mean.IsRightInvariant.eq_uniform`, `TauCeti.Mean.isRightInvariant_iff_eq_uniform`,
  `TauCeti.Mean.isBiInvariant_iff_eq_uniform`:
  uniqueness of right-invariant and bi-invariant means on finite topological groups.
- `TauCeti.UCB.orbitMean`, `TauCeti.Mean.IsRightInvariant.orbitMean_rightTranslation`,
  `TauCeti.Mean.conv`, `TauCeti.Mean.conv_assoc`, `TauCeti.Mean.instMonoid`,
  `TauCeti.Mean.evalMonoidHom`, `TauCeti.Mean.IsLeftInvariant.conv`,
  `TauCeti.Mean.IsRightInvariant.conv`, `TauCeti.Mean.IsLeftInvariant.isBiInvariant_conv`,
  `TauCeti.Mean.midpoint`:
  Arens orbit operators, the Arens convolution monoid on `Mean G`, invariance absorption, and
  midpoint means.
- `TauCeti.ucb_eq_rightUcb_of_discreteTopology`, `TauCeti.ucb_eq_rightUcb_of_commGroup`,
  `TauCeti.ucb_eq_rightUcb_of_compactSpace`, `TauCeti.UCB.invAlgEquivOfEq`,
  `TauCeti.Mean.invOfEq`, `TauCeti.tfae_amenable_of_ucb_eq_rightUcb`,
  `TauCeti.amenable_iff_exists_isRightInvariant_of_ucb_eq_rightUcb`,
  `TauCeti.amenable_iff_exists_isBiInvariant_of_ucb_eq_rightUcb`,
  `TauCeti.amenable_iff_exists_isBiInvariant_and_invOfEq_eq_of_ucb_eq_rightUcb`,
  `TauCeti.amenable_iff_exists_isRightInvariant`, `TauCeti.amenable_iff_exists_isBiInvariant`:
  two-sided uniform-continuity coincidence, inversion involutions on `UCB G` and `Mean G`, and the
  four-way von Neumann–Day bi-invariance equivalence.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction BigOperators

namespace TauCeti

/-! ### Conjugation on `UCB G` and sums of right translates -/

namespace UCB

section Conj

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The isometric linear conjugation action `g ↦ C_g = L_g ∘ R_g` on `UCB G`, given pointwise by
`(C_g f)(x) = f (g⁻¹ * x * g)`, as a group homomorphism `G →* (UCB G ≃ₗᵢ[ℝ] UCB G)`. -/
def conj : G →* (UCB G ≃ₗᵢ[ℝ] UCB G) where
  toFun g := leftTranslation g * rightTranslation g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    exact (commute_leftTranslation_rightTranslation h g).mul_mul_mul_comm _ _

/-- Definitional factorization of `UCB.conj g` as `leftTranslation g * rightTranslation g`. -/
theorem conj_def (g : G) : conj g = leftTranslation g * rightTranslation g := (rfl)

/-- Applying `UCB.conj g` is applying `rightTranslation g` followed by `leftTranslation g`. -/
theorem conj_eq_leftTranslation_rightTranslation (g : G) (f : UCB G) :
    conj g f = leftTranslation g (rightTranslation g f) := (rfl)

/-- Applying `UCB.conj g` also equals `leftTranslation g` followed by `rightTranslation g`. -/
theorem conj_eq_rightTranslation_leftTranslation (g : G) (f : UCB G) :
    conj g f = rightTranslation g (leftTranslation g f) :=
  leftTranslation_rightTranslation g g f

/-- Pointwise evaluation of `UCB.conj g f` at `x : G`. -/
@[simp, grind =]
theorem conj_apply (g : G) (f : UCB G) (x : G) :
    (conj g f : G →ᵇ ℝ) x = (f : G →ᵇ ℝ) (g⁻¹ * x * g) := by
  simp [conj_eq_leftTranslation_rightTranslation]

/-- The inverse of `UCB.conj g` is `UCB.conj g⁻¹`. -/
@[simp]
theorem conj_symm (g : G) : (conj g).symm = conj g⁻¹ := by rw [map_inv, LinearIsometryEquiv.inv_def]

/-- Conjugation fixes the constant function `1` in `UCB G`. -/
@[simp]
theorem conj_apply_one (g : G) : conj g 1 = 1 := ext fun _ ↦ by simp

/-- Conjugation fixes every constant function in `UCB G`. -/
@[simp]
theorem conj_apply_algebraMap (g : G) (c : ℝ) :
    conj g (algebraMap ℝ (UCB G) c) = algebraMap ℝ (UCB G) c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugation preserves and reflects the pointwise order on `UCB G`. -/
@[simp]
theorem conj_le_conj_iff {g : G} {f f' : UCB G} : conj g f ≤ conj g f' ↔ f ≤ f' := by
  rw [conj_eq_leftTranslation_rightTranslation, conj_eq_leftTranslation_rightTranslation,
    leftTranslation_le_leftTranslation_iff, rightTranslation_le_rightTranslation_iff]

/-- On a finite topological group, the sum of the right translates `R_g f` of `f : UCB G` is the
constant function `∑ x, f x`. -/
theorem sum_rightTranslation [Fintype G] (f : UCB G) :
    ∑ g, rightTranslation g f = algebraMap ℝ (UCB G) (∑ x, (f : G →ᵇ ℝ) x) := by
  refine ext fun x ↦ ?_
  simp only [AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply,
    rightTranslation_apply, SubalgebraClass.coe_algebraMap,
    algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ ↦ rfl

end Conj

end UCB

/-! ### Right-invariant, bi-invariant, and conjugation-invariant means -/

namespace Mean

section Invariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A mean `m` on `UCB G` is right-invariant if `m (R_g f) = m f` for all `g` and `f`. -/
def IsRightInvariant (m : Mean G) : Prop :=
  ∀ (g : G) (f : UCB G), m (UCB.rightTranslation g f) = m f

/-- Definitional equality for `Mean.IsRightInvariant`. -/
theorem isRightInvariant_def (m : Mean G) :
    m.IsRightInvariant = ∀ (g : G) (f : UCB G), m (UCB.rightTranslation g f) = m f := (rfl)

/-- Equivalence characterization of `Mean.IsRightInvariant`. -/
@[grind =]
theorem isRightInvariant_iff {m : Mean G} :
    m.IsRightInvariant ↔ ∀ (g : G) (f : UCB G), m (UCB.rightTranslation g f) = m f := Iff.rfl

/-- A right-invariant mean takes the same value at a function and at its right translates. -/
@[simp]
theorem IsRightInvariant.apply_rightTranslation {m : Mean G} (hm : m.IsRightInvariant) (g : G)
    (f : UCB G) : m (UCB.rightTranslation g f) = m f := hm g f

/-- A mean `m` on `UCB G` is bi-invariant if it is both left-invariant and right-invariant. -/
def IsBiInvariant (m : Mean G) : Prop := m.IsLeftInvariant ∧ m.IsRightInvariant

/-- Definitional equality for `Mean.IsBiInvariant`. -/
theorem isBiInvariant_def (m : Mean G) :
    m.IsBiInvariant = (m.IsLeftInvariant ∧ m.IsRightInvariant) := (rfl)

/-- Equivalence characterization of `Mean.IsBiInvariant`. -/
@[simp, grind =]
theorem isBiInvariant_iff {m : Mean G} :
    m.IsBiInvariant ↔ m.IsLeftInvariant ∧ m.IsRightInvariant := Iff.rfl

/-- The left-invariance half of `Mean.IsBiInvariant`. -/
theorem IsBiInvariant.isLeftInvariant {m : Mean G} (hm : m.IsBiInvariant) : m.IsLeftInvariant :=
  hm.1

/-- The right-invariance half of `Mean.IsBiInvariant`. -/
theorem IsBiInvariant.isRightInvariant {m : Mean G} (hm : m.IsBiInvariant) : m.IsRightInvariant :=
  hm.2

/-- A mean `m` on `UCB G` is conjugation-invariant if `m (C_g f) = m f` for all `g` and `f`. -/
def IsConjInvariant (m : Mean G) : Prop := ∀ (g : G) (f : UCB G), m (UCB.conj g f) = m f

/-- Definitional equality for `Mean.IsConjInvariant`. -/
theorem isConjInvariant_def (m : Mean G) :
    m.IsConjInvariant = ∀ (g : G) (f : UCB G), m (UCB.conj g f) = m f := (rfl)

/-- Equivalence characterization of `Mean.IsConjInvariant`. -/
@[grind =]
theorem isConjInvariant_iff {m : Mean G} :
    m.IsConjInvariant ↔ ∀ (g : G) (f : UCB G), m (UCB.conj g f) = m f := Iff.rfl

/-- A conjugation-invariant mean takes the same value at a function and at its conjugates. -/
@[simp]
theorem IsConjInvariant.apply_conj {m : Mean G} (hm : m.IsConjInvariant) (g : G) (f : UCB G) :
    m (UCB.conj g f) = m f := hm g f

/-- Every bi-invariant mean on `UCB G` is conjugation-invariant. -/
theorem IsBiInvariant.isConjInvariant {m : Mean G} (hm : m.IsBiInvariant) : m.IsConjInvariant :=
  isConjInvariant_iff.2 fun g f ↦ by
    rw [UCB.conj_eq_leftTranslation_rightTranslation, hm.isLeftInvariant.apply_leftTranslation,
      hm.isRightInvariant.apply_rightTranslation]

/-- Point evaluation `Mean.eval G 1` at `1 : G` is conjugation-invariant. -/
theorem isConjInvariant_eval_one : (eval G 1).IsConjInvariant :=
  isConjInvariant_iff.2 fun g f ↦ by simp

end Invariance

section DiscreteWitnesses

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a nontrivial discrete group `G`, `Mean.eval G x` is not left-invariant. -/
theorem not_isLeftInvariant_eval [Nontrivial G] (x : G) : ¬ (eval G x).IsLeftInvariant := by
  intro hm
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hval := isLeftInvariant_iff.1 hm g
    ((UCB.discreteAlgEquiv G).symm
      (BoundedContinuousFunction.indicator {x} (isClopen_discrete {x})))
  have hne : g⁻¹ * x ≠ x := by simpa [inv_eq_one] using hg
  simp [UCB.coe_discreteAlgEquiv_symm, BoundedContinuousFunction.indicator_apply, hne] at hval

/-- On a nontrivial discrete group `G`, `Mean.eval G x` is not right-invariant. -/
theorem not_isRightInvariant_eval [Nontrivial G] (x : G) : ¬ (eval G x).IsRightInvariant := by
  intro hm
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hval := isRightInvariant_iff.1 hm g
    ((UCB.discreteAlgEquiv G).symm
      (BoundedContinuousFunction.indicator {x} (isClopen_discrete {x})))
  have hne : x * g ≠ x := by simpa using hg
  simp [UCB.coe_discreteAlgEquiv_symm, BoundedContinuousFunction.indicator_apply, hne] at hval

/-- On a nontrivial discrete group `G`, `Mean.eval G x` is not bi-invariant. -/
theorem not_isBiInvariant_eval [Nontrivial G] (x : G) : ¬ (eval G x).IsBiInvariant :=
  fun hm ↦ not_isLeftInvariant_eval x hm.isLeftInvariant

/-- On any nontrivial discrete group `G`, `Mean.eval G 1` is conjugation-invariant yet neither
left-invariant nor right-invariant, strictly separating `IsConjInvariant` from one- and two-sided
translation invariance. -/
theorem exists_isConjInvariant_not_isLeftInvariant_not_isRightInvariant [Nontrivial G] :
    ∃ m : Mean G, m.IsConjInvariant ∧ ¬ m.IsLeftInvariant ∧ ¬ m.IsRightInvariant :=
  ⟨eval G 1, isConjInvariant_eval_one, not_isLeftInvariant_eval 1, not_isRightInvariant_eval 1⟩

/-- On a discrete group `G`, if `g⁻¹ * x * g ≠ x`, then point evaluation `Mean.eval G x` is not
conjugation-invariant. -/
theorem not_isConjInvariant_eval_of_conj_ne {g x : G} (hgx : g⁻¹ * x * g ≠ x) :
    ¬ (eval G x).IsConjInvariant := by
  intro hm
  have hval := isConjInvariant_iff.1 hm g
    ((UCB.discreteAlgEquiv G).symm
      (BoundedContinuousFunction.indicator {x} (isClopen_discrete {x})))
  simp [UCB.coe_discreteAlgEquiv_symm, BoundedContinuousFunction.indicator_apply, hgx] at hval

/-- On a discrete group `G`, any non-commuting pair `g * x ≠ x * g` yields a mean `Mean.eval G x`
that is not conjugation-invariant. -/
theorem exists_not_isConjInvariant_of_mul_ne {g x : G} (hgx : g * x ≠ x * g) :
    ∃ m : Mean G, ¬ m.IsConjInvariant :=
  ⟨eval G x, not_isConjInvariant_eval_of_conj_ne fun h ↦
    hgx (inv_mul_eq_iff_eq_mul.1 (by rwa [mul_assoc] at h)).symm⟩

end DiscreteWitnesses

/-- On the discrete symmetric group `Equiv.Perm (Fin (n + 3))`, there exists a mean that is not
conjugation-invariant, witnessing non-tautology of `Mean.IsConjInvariant`. -/
theorem exists_not_isConjInvariant_perm_fin_add_three (n : ℕ)
    [TopologicalSpace (Equiv.Perm (Fin (n + 3)))]
    [DiscreteTopology (Equiv.Perm (Fin (n + 3)))] :
    ∃ m : Mean (Equiv.Perm (Fin (n + 3))), ¬ m.IsConjInvariant := by
  let i₀ : Fin (n + 3) := ⟨0, by omega⟩
  let i₁ : Fin (n + 3) := ⟨1, by omega⟩
  let i₂ : Fin (n + 3) := ⟨2, by omega⟩
  refine exists_not_isConjInvariant_of_mul_ne
    (g := Equiv.swap i₁ i₂) (x := Equiv.swap i₀ i₁) fun h ↦ ?_
  have h0 := Equiv.Perm.ext_iff.1 h i₀
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left] at h0
  exact h12.symm h0

section FiniteUniform

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite G]

/-- On a finite topological group `G`, the uniform mean `Mean.uniform G` is right-invariant. -/
theorem isRightInvariant_uniform : (uniform G).IsRightInvariant := by
  have := Fintype.ofFinite G
  refine isRightInvariant_iff.2 fun g f ↦ ?_
  simp only [uniform_apply, UCB.rightTranslation_apply]
  exact Fintype.expect_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

/-- On a finite topological group `G`, the uniform mean `Mean.uniform G` is bi-invariant. -/
theorem isBiInvariant_uniform : (uniform G).IsBiInvariant :=
  isBiInvariant_iff.2 ⟨isLeftInvariant_uniform, isRightInvariant_uniform⟩

/-- On a finite topological group `G`, `Mean.uniform G` is conjugation-invariant. -/
theorem isConjInvariant_uniform : (uniform G).IsConjInvariant :=
  isBiInvariant_uniform.isConjInvariant

/-- Every right-invariant mean on a finite topological group `G` equals `Mean.uniform G`. -/
theorem IsRightInvariant.eq_uniform {m : Mean G} (hm : m.IsRightInvariant) : m = uniform G := by
  have := Fintype.ofFinite G
  refine ext fun f ↦ ?_
  have h := congr(m $(UCB.sum_rightTranslation f))
  simp only [map_sum, hm.apply_rightTranslation, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_algebraMap] at h
  rw [uniform_apply_eq_sum_div_card, ← h, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- On a finite topological group `G`, `Mean.uniform G` is the unique right-invariant mean. -/
theorem isRightInvariant_iff_eq_uniform {m : Mean G} : m.IsRightInvariant ↔ m = uniform G :=
  ⟨IsRightInvariant.eq_uniform, fun h ↦ h ▸ isRightInvariant_uniform⟩

/-- Every bi-invariant mean on a finite topological group `G` equals `Mean.uniform G`. -/
theorem IsBiInvariant.eq_uniform {m : Mean G} (hm : m.IsBiInvariant) : m = uniform G :=
  hm.isLeftInvariant.eq_uniform

/-- On a finite topological group `G`, `Mean.uniform G` is the unique bi-invariant mean. -/
theorem isBiInvariant_iff_eq_uniform {m : Mean G} : m.IsBiInvariant ↔ m = uniform G :=
  ⟨IsBiInvariant.eq_uniform, fun h ↦ h ▸ isBiInvariant_uniform⟩

end FiniteUniform

end Mean

/-! ### Arens orbit operators, Arens convolution of means, and midpoint means -/

namespace UCB

section OrbitMean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem eventually_dist_orbitMean_lt (n : Mean G) (f : UCB G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ x : G,
      dist (n (leftTranslation (u * x)⁻¹ f)) (n (leftTranslation x⁻¹ f)) < ε := by
  filter_upwards [mem_ucb_iff.1 f.property (ε / 2) (half_pos hε)] with u hu x
  rw [Real.dist_eq]
  refine (n.abs_apply_sub_apply_le _ _).trans_lt ?_
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [AddSubgroupClass.coe_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun z ↦ ?_
  rw [AddSubgroupClass.coe_sub, sub_apply, leftTranslation_apply,
    leftTranslation_apply, inv_inv, inv_inv, mul_assoc, Real.norm_eq_abs]
  exact (hu (x * z)).le

private theorem norm_apply_leftTranslation_inv_le (n : Mean G) (f : UCB G) (x : G) :
    ‖n (leftTranslation x⁻¹ f)‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs]
  exact (n.abs_apply_le_norm (leftTranslation x⁻¹ f)).trans_eq (LinearIsometryEquiv.norm_map _ f)

private def orbitMeanBCF (n : Mean G) (f : UCB G) : G →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : G ↦ n (leftTranslation x⁻¹ f))
    (continuous_of_forall_eventually_dist_mul_lt fun _ hε ↦ eventually_dist_orbitMean_lt n f hε)
    ‖f‖
    (norm_apply_leftTranslation_inv_le n f)

private theorem orbitMeanBCF_mem_ucb (n : Mean G) (f : UCB G) : orbitMeanBCF n f ∈ ucb G := by
  refine mem_ucb_iff.2 fun ε hε ↦ ?_
  filter_upwards [eventually_dist_orbitMean_lt n f hε] with u hu x
  simpa only [orbitMeanBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    ← Real.dist_eq] using hu x

private theorem norm_orbitMeanBCF_le (n : Mean G) (f : UCB G) : ‖orbitMeanBCF n f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f)
    (norm_apply_leftTranslation_inv_le n f)

/-- The Arens orbit operator `T_n : UCB G →L[ℝ] UCB G` associated to a mean `n : Mean G`, defined
pointwise by `(T_n f)(x) = n (L_{x⁻¹} f)`. -/
def orbitMean (n : Mean G) : UCB G →L[ℝ] UCB G :=
  LinearMap.mkContinuous
    { toFun f := ⟨orbitMeanBCF n f, orbitMeanBCF_mem_ucb n f⟩
      map_add' f g := ext fun x ↦ by
        simp only [AddMemClass.coe_add, add_apply, orbitMeanBCF,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_add]
      map_smul' c f := ext fun x ↦ by
        simp only [SetLike.val_smul, smul_apply, orbitMeanBCF,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul, RingHom.id_apply] }
    1
    (fun f ↦ by
      rw [one_mul, AddSubgroupClass.coe_norm]
      exact norm_orbitMeanBCF_le n f)

/-- Pointwise function underlying `UCB.orbitMean n f`. -/
theorem orbitMean_def (n : Mean G) (f : UCB G) :
    ⇑(orbitMean n f : G →ᵇ ℝ) = fun x : G ↦ n (leftTranslation x⁻¹ f) := (rfl)

/-- Pointwise evaluation of the Arens orbit operator `UCB.orbitMean n f` at `x : G`. -/
@[simp, grind =]
theorem orbitMean_apply (n : Mean G) (f : UCB G) (x : G) :
    (orbitMean n f : G →ᵇ ℝ) x = n (leftTranslation x⁻¹ f) := (rfl)

/-- The Arens orbit operator `UCB.orbitMean n` is monotone for the pointwise order. -/
theorem monotone_orbitMean (n : Mean G) : Monotone (orbitMean n) :=
  fun _ _ hfg ↦ le_def.2 fun x ↦ by
    rw [orbitMean_apply, orbitMean_apply]
    exact OrderHomClass.mono n (leftTranslation_le_leftTranslation_iff.2 hfg)

/-- The Arens orbit operator fixes the constant function `1`. -/
@[simp]
theorem orbitMean_one (n : Mean G) : orbitMean n 1 = 1 :=
  ext fun x ↦ by rw [orbitMean_apply, leftTranslation_apply_one, n.map_one]; rfl

/-- The Arens orbit operator fixes every constant function. -/
@[simp]
theorem orbitMean_algebraMap (n : Mean G) (c : ℝ) :
    orbitMean n (algebraMap ℝ (UCB G) c) = algebraMap ℝ (UCB G) c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The Arens orbit operator is contractive in the supremum norm: `‖T_n f‖ ≤ ‖f‖`. -/
theorem norm_orbitMean_apply_le (n : Mean G) (f : UCB G) : ‖orbitMean n f‖ ≤ ‖f‖ := by
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
  exact norm_orbitMeanBCF_le n f

/-- The Arens orbit operator `T_n` intertwines left translation by every `g : G`:
`T_n (L_g f) = L_g (T_n f)`. -/
@[simp]
theorem orbitMean_leftTranslation (n : Mean G) (g : G) (f : UCB G) :
    orbitMean n (leftTranslation g f) = leftTranslation g (orbitMean n f) :=
  ext fun x ↦ by
    rw [orbitMean_apply, leftTranslation_apply, orbitMean_apply, mul_inv_rev, inv_inv]
    congr 1
    ext z
    simp

/-- The Arens orbit operator of point evaluation `Mean.eval G y` is right translation by `y`. -/
@[simp]
theorem orbitMean_eval (y : G) (f : UCB G) :
    orbitMean (Mean.eval G y) f = rightTranslation y f :=
  ext fun x ↦ by rw [orbitMean_apply, Mean.eval_apply, leftTranslation_apply,
    rightTranslation_apply, inv_inv]

end OrbitMean

end UCB

namespace Mean

section ArensAndMidpoint

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- When `n : Mean G` is right-invariant, its Arens orbit operator absorbs right translations:
`T_n (R_h f) = T_n f`. -/
@[simp]
theorem IsRightInvariant.orbitMean_rightTranslation {n : Mean G} (hn : n.IsRightInvariant)
    (h : G) (f : UCB G) : UCB.orbitMean n (UCB.rightTranslation h f) = UCB.orbitMean n f :=
  UCB.ext fun x ↦ by
    rw [UCB.orbitMean_apply, UCB.orbitMean_apply, UCB.leftTranslation_rightTranslation,
      hn.apply_rightTranslation]

/-- The Arens convolution `m.conv n` (`m ⋆ n`) of two means `m, n : Mean G`, defined by
`(m ⋆ n)(f) = m (T_n f)`. -/
def conv (m n : Mean G) : Mean G :=
  mk₀ (m.toPositiveLinearMap.toLinearMap ∘ₗ (UCB.orbitMean n).toLinearMap)
    (fun f hf ↦ map_nonneg m (by simpa using UCB.monotone_orbitMean n hf))
    (by simp)

/-- Evaluation of the Arens convolution `m.conv n` on a function `f : UCB G`. -/
@[simp, grind =]
theorem conv_apply (m n : Mean G) (f : UCB G) : m.conv n f = m (UCB.orbitMean n f) :=
  mk₀_apply _ _ _ f

/-- Underlying function of `Mean.conv m n`. -/
theorem conv_def (m n : Mean G) : ⇑(m.conv n) = fun f : UCB G ↦ m (UCB.orbitMean n f) :=
  funext (conv_apply m n)

/-- The Arens orbit operator converts Arens convolution of means into operator composition:
`T_{m ⋆ n} f = T_m (T_n f)`. -/
@[simp]
theorem _root_.TauCeti.UCB.orbitMean_conv (m n : Mean G) (f : UCB G) :
    UCB.orbitMean (m.conv n) f = UCB.orbitMean m (UCB.orbitMean n f) :=
  UCB.ext fun x ↦ by
    rw [UCB.orbitMean_apply, conv_apply, UCB.orbitMean_leftTranslation, UCB.orbitMean_apply]

/-- Arens convolution on `Mean G` is associative. -/
theorem conv_assoc (l m n : Mean G) : (l.conv m).conv n = l.conv (m.conv n) :=
  ext fun f ↦ by simp

/-- Point evaluation `Mean.eval G 1` is a right identity for Arens convolution. -/
@[simp]
theorem conv_eval_one (m : Mean G) : m.conv (eval G 1) = m :=
  ext fun f ↦ by simp

/-- Point evaluation `Mean.eval G 1` is a left identity for Arens convolution. -/
@[simp]
theorem eval_one_conv (n : Mean G) : (eval G 1).conv n = n :=
  ext fun f ↦ by simp

/-- Convolving a mean on the right with `Mean.eval G y` precomposes with `R_y`. -/
theorem conv_eval_apply (m : Mean G) (y : G) (f : UCB G) :
    m.conv (eval G y) f = m (UCB.rightTranslation y f) := by simp

/-- Convolving `Mean.eval G x` on the left with `n` evaluates `n` on `L_{x⁻¹} f`. -/
theorem eval_conv_apply (x : G) (n : Mean G) (f : UCB G) :
    (eval G x).conv n f = n (UCB.leftTranslation x⁻¹ f) := by simp

/-- Point evaluations multiply homomorphically under Arens convolution. -/
@[simp]
theorem eval_conv_eval (x y : G) : (eval G x).conv (eval G y) = eval G (x * y) :=
  ext fun f ↦ by simp

/-- The associative Arens convolution monoid structure on `Mean G`, with multiplication `Mean.conv`
and identity `Mean.eval G 1`. -/
instance instMonoid : Monoid (Mean G) where
  mul := conv
  mul_assoc := conv_assoc
  one := eval G 1
  one_mul := eval_one_conv
  mul_one := conv_eval_one

/-- Identity element of the Arens convolution monoid `Mean G`. -/
theorem one_def : (1 : Mean G) = eval G 1 := (rfl)

/-- Multiplication in the Arens convolution monoid `Mean G`. -/
theorem mul_def (m n : Mean G) : m * n = m.conv n := (rfl)

/-- Evaluation of the identity mean `1 : Mean G` on `f : UCB G` is `f 1`. -/
@[simp, grind =]
theorem one_apply (f : UCB G) : (1 : Mean G) f = (f : G →ᵇ ℝ) 1 := eval_apply 1 f

/-- Evaluation of the Arens product `m * n` on `f : UCB G`. -/
@[simp, grind =]
theorem mul_apply (m n : Mean G) (f : UCB G) : (m * n) f = m (UCB.orbitMean n f) :=
  conv_apply m n f

variable (G) in
/-- Point evaluation `x ↦ Mean.eval G x` as a monoid homomorphism into `Mean G`. -/
def evalMonoidHom : G →* Mean G where
  toFun := eval G
  map_one' := rfl
  map_mul' x y := (eval_conv_eval x y).symm

/-- `Mean.evalMonoidHom G` acts on `x : G` as `Mean.eval G x`. -/
@[simp, grind =]
theorem evalMonoidHom_apply (x : G) : evalMonoidHom G x = eval G x := (rfl)

/-- If `m : Mean G` is left-invariant, then `m.conv n` is left-invariant for every `n : Mean G`. -/
theorem IsLeftInvariant.conv {m : Mean G} (hm : m.IsLeftInvariant) (n : Mean G) :
    (m.conv n).IsLeftInvariant :=
  isLeftInvariant_iff.2 fun g f ↦ by
    rw [conv_apply, conv_apply, UCB.orbitMean_leftTranslation, hm.apply_leftTranslation]

/-- If `n : Mean G` is right-invariant, then `m.conv n` is right-invariant for every `m`. -/
theorem IsRightInvariant.conv {n : Mean G} (hn : n.IsRightInvariant) (m : Mean G) :
    (m.conv n).IsRightInvariant :=
  isRightInvariant_iff.2 fun h f ↦ by
    rw [conv_apply, conv_apply, hn.orbitMean_rightTranslation]

/-- If `m : Mean G` is left-invariant and `n : Mean G` is right-invariant, then their Arens
convolution `m.conv n` is bi-invariant. -/
theorem IsLeftInvariant.isBiInvariant_conv {m n : Mean G} (hm : m.IsLeftInvariant)
    (hn : n.IsRightInvariant) : (m.conv n).IsBiInvariant :=
  isBiInvariant_iff.2 ⟨hm.conv n, hn.conv m⟩

/-- The midpoint `(m + n) / 2` of two means `m, n : Mean G`, defined pointwise by
`f ↦ (m f + n f) / 2`. -/
def midpoint (m n : Mean G) : Mean G :=
  mk₀
    { toFun f := (m f + n f) / 2
      map_add' f g := by simp only [map_add]; ring
      map_smul' c f := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (fun f hf ↦ div_nonneg (add_nonneg (map_nonneg m hf) (map_nonneg n hf)) zero_le_two)
    (by simp)

/-- Evaluation of the midpoint mean `m.midpoint n` on a function `f : UCB G`. -/
@[simp, grind =]
theorem midpoint_apply (m n : Mean G) (f : UCB G) : m.midpoint n f = (m f + n f) / 2 :=
  mk₀_apply _ _ _ f

/-- Underlying function of `Mean.midpoint m n`. -/
theorem midpoint_def (m n : Mean G) : ⇑(m.midpoint n) = fun f : UCB G ↦ (m f + n f) / 2 :=
  funext (midpoint_apply m n)

/-- Midpoint of means is commutative. -/
theorem midpoint_comm (m n : Mean G) : m.midpoint n = n.midpoint m :=
  ext fun f ↦ by simp [add_comm]

/-- Midpoint of a mean with itself is the mean itself. -/
@[simp]
theorem midpoint_self (m : Mean G) : m.midpoint m = m :=
  ext fun f ↦ by simp

/-- The midpoint of two left-invariant means is left-invariant. -/
theorem IsLeftInvariant.midpoint {m n : Mean G} (hm : m.IsLeftInvariant)
    (hn : n.IsLeftInvariant) : (m.midpoint n).IsLeftInvariant :=
  isLeftInvariant_iff.2 fun g f ↦ by simp [hm.apply_leftTranslation, hn.apply_leftTranslation]

/-- The midpoint of two right-invariant means is right-invariant. -/
theorem IsRightInvariant.midpoint {m n : Mean G} (hm : m.IsRightInvariant)
    (hn : n.IsRightInvariant) : (m.midpoint n).IsRightInvariant :=
  isRightInvariant_iff.2 fun g f ↦ by simp [hm.apply_rightTranslation, hn.apply_rightTranslation]

/-- The midpoint of two bi-invariant means is bi-invariant. -/
theorem IsBiInvariant.midpoint {m n : Mean G} (hm : m.IsBiInvariant)
    (hn : n.IsBiInvariant) : (m.midpoint n).IsBiInvariant :=
  isBiInvariant_iff.2
    ⟨hm.isLeftInvariant.midpoint hn.isLeftInvariant,
      hm.isRightInvariant.midpoint hn.isRightInvariant⟩

/-- The midpoint of two conjugation-invariant means is conjugation-invariant. -/
theorem IsConjInvariant.midpoint {m n : Mean G} (hm : m.IsConjInvariant)
    (hn : n.IsConjInvariant) : (m.midpoint n).IsConjInvariant :=
  isConjInvariant_iff.2 fun g f ↦ by simp [hm.apply_conj, hn.apply_conj]

end ArensAndMidpoint

end Mean

/-! ### Two-sided uniform continuity and the von Neumann–Day bi-invariance equivalence -/

/-- On a discrete group, `rightUcb G` is the entire bounded-function algebra `G →ᵇ ℝ`. -/
@[simp]
theorem rightUcb_eq_top {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    rightUcb G = ⊤ := by
  ext f
  simp [mem_rightUcb_iff, nhds_discrete]

/-- On a discrete group, the subalgebras `ucb G` and `rightUcb G` coincide. -/
theorem ucb_eq_rightUcb_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : ucb G = rightUcb G := by
  rw [ucb_eq_top, rightUcb_eq_top]

/-- On a commutative topological group, the subalgebras `ucb G` and `rightUcb G` coincide. -/
theorem ucb_eq_rightUcb_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ucb G = rightUcb G := by
  ext f
  simp only [mem_ucb_iff, mem_rightUcb_iff, mul_comm]

/-- On a compact topological group, every bounded continuous function belongs to `ucb G`. -/
theorem ucb_eq_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : ucb G = ⊤ := by
  ext f
  simp only [Algebra.mem_top, iff_true]
  exact mem_ucb_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

/-- On a compact topological group, every bounded continuous function belongs to `rightUcb G`. -/
theorem rightUcb_eq_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : rightUcb G = ⊤ := by
  ext f
  simp [mem_rightUcb_iff_comp_inv, ucb_eq_top_of_compactSpace]

/-- On a compact topological group, the subalgebras `ucb G` and `rightUcb G` coincide. -/
theorem ucb_eq_rightUcb_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : ucb G = rightUcb G :=
  ucb_eq_top_of_compactSpace.trans rightUcb_eq_top_of_compactSpace.symm

namespace UCB

section InvAlgEquivOfEq

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- When `ucb G = rightUcb G`, group inversion `x ↦ x⁻¹` induces an involutive algebra
equivalence `f ↦ f^\vee` (`f^\vee(x) = f(x⁻¹)`) of `UCB G` onto itself. -/
def invAlgEquivOfEq (h : ucb G = rightUcb G) : UCB G ≃ₐ[ℝ] UCB G :=
  let e : UCB G →ₐ[ℝ] UCB G :=
    ((invEquiv G).trans (Subalgebra.equivOfEq (rightUcb G) (ucb G) h.symm)).toAlgHom
  AlgEquiv.ofAlgHom e e
    (AlgHom.ext fun f ↦ ext fun x ↦ by simp [e])
    (AlgHom.ext fun f ↦ ext fun x ↦ by simp [e])

/-- Coercion equality between `UCB.invAlgEquivOfEq h f` and `UCB.invEquiv G f`. -/
theorem invAlgEquivOfEq_def (h : ucb G = rightUcb G) (f : UCB G) :
    (invAlgEquivOfEq h f : G →ᵇ ℝ) = (invEquiv G f : G →ᵇ ℝ) := (rfl)

/-- Pointwise evaluation of `UCB.invAlgEquivOfEq h f` at `x : G`. -/
@[simp, grind =]
theorem invAlgEquivOfEq_apply (h : ucb G = rightUcb G) (f : UCB G) (x : G) :
    (invAlgEquivOfEq h f : G →ᵇ ℝ) x = (f : G →ᵇ ℝ) x⁻¹ := invEquiv_apply f x

/-- `UCB.invAlgEquivOfEq h` is its own inverse algebra equivalence. -/
@[simp]
theorem invAlgEquivOfEq_symm (h : ucb G = rightUcb G) :
    (invAlgEquivOfEq h).symm = invAlgEquivOfEq h := (rfl)

/-- Applying `UCB.invAlgEquivOfEq h` twice is the identity on `UCB G`. -/
@[simp]
theorem invAlgEquivOfEq_invAlgEquivOfEq (h : ucb G = rightUcb G) (f : UCB G) :
    invAlgEquivOfEq h (invAlgEquivOfEq h f) = f :=
  ext fun x ↦ by simp

/-- `UCB.invAlgEquivOfEq h` preserves and reflects the pointwise order on `UCB G`. -/
@[simp]
theorem invAlgEquivOfEq_le_invAlgEquivOfEq_iff (h : ucb G = rightUcb G) {f g : UCB G} :
    invAlgEquivOfEq h f ≤ invAlgEquivOfEq h g ↔ f ≤ g :=
  invEquiv_le_invEquiv_iff

/-- `UCB.invAlgEquivOfEq h` preserves the supremum norm on underlying bounded continuous
functions. -/
@[simp]
theorem norm_coe_invAlgEquivOfEq (h : ucb G = rightUcb G) (f : UCB G) :
    ‖(invAlgEquivOfEq h f : G →ᵇ ℝ)‖ = ‖(f : G →ᵇ ℝ)‖ := by
  simp only [invAlgEquivOfEq_def, norm_invEquiv]

/-- `UCB.invAlgEquivOfEq h` preserves the supremum norm on `UCB G`. -/
theorem norm_invAlgEquivOfEq (h : ucb G = rightUcb G) (f : UCB G) :
    ‖invAlgEquivOfEq h f‖ = ‖f‖ :=
  norm_coe_invAlgEquivOfEq h f

/-- Inversion exchanges left translation by `g` with right translation by `g`. -/
@[simp]
theorem invAlgEquivOfEq_leftTranslation (h : ucb G = rightUcb G) (g : G) (f : UCB G) :
    invAlgEquivOfEq h (leftTranslation g f) = rightTranslation g (invAlgEquivOfEq h f) :=
  ext fun x ↦ by simp

/-- Inversion exchanges right translation by `g` with left translation by `g`. -/
@[simp]
theorem invAlgEquivOfEq_rightTranslation (h : ucb G = rightUcb G) (g : G) (f : UCB G) :
    invAlgEquivOfEq h (rightTranslation g f) = leftTranslation g (invAlgEquivOfEq h f) :=
  ext fun x ↦ by simp

/-- Inversion commutes with conjugation on `UCB G`. -/
@[simp]
theorem invAlgEquivOfEq_conj (h : ucb G = rightUcb G) (g : G) (f : UCB G) :
    invAlgEquivOfEq h (conj g f) = conj g (invAlgEquivOfEq h f) :=
  ext fun x ↦ by simp [mul_assoc]

end InvAlgEquivOfEq

end UCB

namespace Mean

section InvOfEq

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- When `ucb G = rightUcb G`, group inversion induces an involutive equivalence `m ↦ m^\vee` on
`Mean G`, defined by `m^\vee(f) = m(f^\vee)`. -/
def invOfEq (h : ucb G = rightUcb G) : Mean G ≃ Mean G :=
  let toMean (m : Mean G) : Mean G :=
    mk₀ (m.toPositiveLinearMap.toLinearMap ∘ₗ (UCB.invAlgEquivOfEq h).toLinearMap)
      (fun f hf ↦ map_nonneg m
        (by simpa using (UCB.invAlgEquivOfEq_le_invAlgEquivOfEq_iff h).2 hf))
      (by simp)
  { toFun := toMean
    invFun := toMean
    left_inv m := ext fun f ↦ by simp [toMean]
    right_inv m := ext fun f ↦ by simp [toMean] }

/-- Evaluation of the inverted mean `m.invOfEq h` on a function `f : UCB G`. -/
@[simp, grind =]
theorem invOfEq_apply (h : ucb G = rightUcb G) (m : Mean G) (f : UCB G) :
    m.invOfEq h f = m (UCB.invAlgEquivOfEq h f) := mk₀_apply _ _ _ f

/-- Underlying function of `Mean.invOfEq h m`. -/
theorem invOfEq_def (h : ucb G = rightUcb G) (m : Mean G) :
    ⇑(m.invOfEq h) = fun f : UCB G ↦ m (UCB.invAlgEquivOfEq h f) := funext (invOfEq_apply h m)

/-- `Mean.invOfEq h` is symmetric as an equivalence on `Mean G`. -/
@[simp]
theorem invOfEq_symm (h : ucb G = rightUcb G) : (invOfEq h).symm = invOfEq h := (rfl)

/-- Applying `Mean.invOfEq h` twice is the identity on `Mean G`. -/
@[simp]
theorem invOfEq_invOfEq (h : ucb G = rightUcb G) (m : Mean G) :
    (m.invOfEq h).invOfEq h = m :=
  (invOfEq h).left_inv m

/-- Inverting point evaluation `Mean.eval G x` yields `Mean.eval G x⁻¹`. -/
@[simp]
theorem invOfEq_eval (h : ucb G = rightUcb G) (x : G) :
    (eval G x).invOfEq h = eval G x⁻¹ :=
  ext fun f ↦ by simp

/-- Under `ucb G = rightUcb G`, the inverted mean `m.invOfEq h` is right-invariant if and only if
`m` is left-invariant. -/
theorem isRightInvariant_invOfEq_iff (h : ucb G = rightUcb G) {m : Mean G} :
    (m.invOfEq h).IsRightInvariant ↔ m.IsLeftInvariant := by
  rw [isRightInvariant_iff, isLeftInvariant_iff]
  refine ⟨fun hm g f ↦ ?_, fun hm g f ↦ ?_⟩
  · simpa [invOfEq_apply, UCB.invAlgEquivOfEq_rightTranslation] using
      hm g (UCB.invAlgEquivOfEq h f)
  · simp [invOfEq_apply, UCB.invAlgEquivOfEq_rightTranslation, hm g]

/-- Under `ucb G = rightUcb G`, the inverted mean `m.invOfEq h` is left-invariant if and only if
`m` is right-invariant. -/
theorem isLeftInvariant_invOfEq_iff (h : ucb G = rightUcb G) {m : Mean G} :
    (m.invOfEq h).IsLeftInvariant ↔ m.IsRightInvariant := by
  simpa using (isRightInvariant_invOfEq_iff h (m := m.invOfEq h)).symm

/-- Under `ucb G = rightUcb G`, `m.invOfEq h` is bi-invariant iff `m` is bi-invariant. -/
theorem isBiInvariant_invOfEq_iff (h : ucb G = rightUcb G) {m : Mean G} :
    (m.invOfEq h).IsBiInvariant ↔ m.IsBiInvariant := by
  rw [isBiInvariant_iff, isBiInvariant_iff, isLeftInvariant_invOfEq_iff,
    isRightInvariant_invOfEq_iff, and_comm]

/-- Under `ucb G = rightUcb G`, `m.invOfEq h` is conjugation-invariant iff `m` is. -/
theorem isConjInvariant_invOfEq_iff (h : ucb G = rightUcb G) {m : Mean G} :
    (m.invOfEq h).IsConjInvariant ↔ m.IsConjInvariant := by
  rw [isConjInvariant_iff, isConjInvariant_iff]
  refine ⟨fun hm g f ↦ ?_, fun hm g f ↦ ?_⟩
  · simpa [invOfEq_apply, UCB.invAlgEquivOfEq_conj] using hm g (UCB.invAlgEquivOfEq h f)
  · simp [invOfEq_apply, UCB.invAlgEquivOfEq_conj, hm g]

/-- Inverting a left-invariant mean produces a right-invariant mean. -/
theorem IsLeftInvariant.isRightInvariant_invOfEq (h : ucb G = rightUcb G) {m : Mean G}
    (hm : m.IsLeftInvariant) : (m.invOfEq h).IsRightInvariant :=
  (isRightInvariant_invOfEq_iff h).2 hm

/-- Inverting a right-invariant mean produces a left-invariant mean. -/
theorem IsRightInvariant.isLeftInvariant_invOfEq (h : ucb G = rightUcb G) {m : Mean G}
    (hm : m.IsRightInvariant) : (m.invOfEq h).IsLeftInvariant :=
  (isLeftInvariant_invOfEq_iff h).2 hm

/-- Inverting a bi-invariant mean produces a bi-invariant mean. -/
theorem IsBiInvariant.invOfEq (h : ucb G = rightUcb G) {m : Mean G} (hm : m.IsBiInvariant) :
    (m.invOfEq h).IsBiInvariant :=
  (isBiInvariant_invOfEq_iff h).2 hm

/-- Mean inversion distributes over midpoints. -/
@[simp]
theorem invOfEq_midpoint (h : ucb G = rightUcb G) (m n : Mean G) :
    (m.midpoint n).invOfEq h = (m.invOfEq h).midpoint (n.invOfEq h) :=
  ext fun f ↦ by simp

/-- Symmetrizing any mean `m` with `m.invOfEq h` produces an inversion-invariant mean. -/
theorem invOfEq_midpoint_self_invOfEq (h : ucb G = rightUcb G) (m : Mean G) :
    (m.midpoint (m.invOfEq h)).invOfEq h = m.midpoint (m.invOfEq h) := by
  rw [invOfEq_midpoint, invOfEq_invOfEq, midpoint_comm]

end InvOfEq

end Mean

section VonNeumannDayEquivalence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **von Neumann–Day Bi-Invariance Equivalence**: whenever `ucb G = rightUcb G`, the following
four conditions on the topological group `G` are equivalent:
1. `G` is amenable (`Amenable G`, i.e., admits a left-invariant mean on `UCB G`);
2. `G` admits a right-invariant mean on `UCB G`;
3. `G` admits a bi-invariant mean on `UCB G`;
4. `G` admits a bi-invariant mean `m` on `UCB G` satisfying `m.invOfEq h = m`. -/
theorem tfae_amenable_of_ucb_eq_rightUcb (h : ucb G = rightUcb G) :
    List.TFAE
      [Amenable G,
       ∃ m : Mean G, m.IsRightInvariant,
       ∃ m : Mean G, m.IsBiInvariant,
       ∃ m : Mean G, m.IsBiInvariant ∧ m.invOfEq h = m] := by
  tfae_have 1 → 4
  | ha => by
    obtain ⟨m, hm⟩ := (amenable_iff G).1 ha
    let b : Mean G := m.conv (m.invOfEq h)
    have hb : b.IsBiInvariant := hm.isBiInvariant_conv (hm.isRightInvariant_invOfEq h)
    exact ⟨b.midpoint (b.invOfEq h), hb.midpoint (hb.invOfEq h),
      Mean.invOfEq_midpoint_self_invOfEq h b⟩
  tfae_have 4 → 3
  | ⟨m, hm, _⟩ => ⟨m, hm⟩
  tfae_have 3 → 2
  | ⟨m, hm⟩ => ⟨m, hm.isRightInvariant⟩
  tfae_have 2 → 1
  | ⟨m, hm⟩ => (amenable_iff G).2 ⟨m.invOfEq h, hm.isLeftInvariant_invOfEq h⟩
  tfae_finish

/-- Under `ucb G = rightUcb G`, `G` is amenable iff `UCB G` carries a right-invariant mean. -/
theorem amenable_iff_exists_isRightInvariant_of_ucb_eq_rightUcb (h : ucb G = rightUcb G) :
    Amenable G ↔ ∃ m : Mean G, m.IsRightInvariant :=
  (tfae_amenable_of_ucb_eq_rightUcb h).out 1 2

/-- Under `ucb G = rightUcb G`, `G` is amenable iff `UCB G` carries a bi-invariant mean. -/
theorem amenable_iff_exists_isBiInvariant_of_ucb_eq_rightUcb (h : ucb G = rightUcb G) :
    Amenable G ↔ ∃ m : Mean G, m.IsBiInvariant :=
  (tfae_amenable_of_ucb_eq_rightUcb h).out 1 3

/-- Under `ucb G = rightUcb G`, `G` is amenable if and only if `UCB G` carries an
inversion-invariant bi-invariant mean. -/
theorem amenable_iff_exists_isBiInvariant_and_invOfEq_eq_of_ucb_eq_rightUcb
    (h : ucb G = rightUcb G) :
    Amenable G ↔ ∃ m : Mean G, m.IsBiInvariant ∧ m.invOfEq h = m :=
  (tfae_amenable_of_ucb_eq_rightUcb h).out 1 4

/-- Under `ucb G = rightUcb G`, any amenable topological group admits a right-invariant mean on
`UCB G`. -/
theorem Amenable.exists_isRightInvariant_of_ucb_eq_rightUcb [Amenable G]
    (h : ucb G = rightUcb G) : ∃ m : Mean G, m.IsRightInvariant :=
  (amenable_iff_exists_isRightInvariant_of_ucb_eq_rightUcb h).1 ‹_›

/-- Under `ucb G = rightUcb G`, any amenable topological group admits a bi-invariant mean on
`UCB G`. -/
theorem Amenable.exists_isBiInvariant_of_ucb_eq_rightUcb [Amenable G]
    (h : ucb G = rightUcb G) : ∃ m : Mean G, m.IsBiInvariant :=
  (amenable_iff_exists_isBiInvariant_of_ucb_eq_rightUcb h).1 ‹_›

/-- Under `ucb G = rightUcb G`, any amenable topological group admits an inversion-invariant
bi-invariant mean on `UCB G`. -/
theorem Amenable.exists_isBiInvariant_and_invOfEq_eq_of_ucb_eq_rightUcb [Amenable G]
    (h : ucb G = rightUcb G) : ∃ m : Mean G, m.IsBiInvariant ∧ m.invOfEq h = m :=
  (amenable_iff_exists_isBiInvariant_and_invOfEq_eq_of_ucb_eq_rightUcb h).1 ‹_›

end VonNeumannDayEquivalence

/-- Four-way von Neumann–Day bi-invariance equivalence specialized to discrete groups. -/
theorem tfae_amenable_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    List.TFAE
      [Amenable G,
       ∃ m : Mean G, m.IsRightInvariant,
       ∃ m : Mean G, m.IsBiInvariant,
       ∃ m : Mean G, m.IsBiInvariant ∧
         m.invOfEq ucb_eq_rightUcb_of_discreteTopology = m] :=
  tfae_amenable_of_ucb_eq_rightUcb ucb_eq_rightUcb_of_discreteTopology

/-- A discrete group `G` is amenable if and only if `UCB G` carries a right-invariant mean. -/
theorem amenable_iff_exists_isRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Amenable G ↔ ∃ m : Mean G, m.IsRightInvariant :=
  amenable_iff_exists_isRightInvariant_of_ucb_eq_rightUcb ucb_eq_rightUcb_of_discreteTopology

/-- A discrete group `G` is amenable if and only if `UCB G` carries a bi-invariant mean. -/
theorem amenable_iff_exists_isBiInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Amenable G ↔ ∃ m : Mean G, m.IsBiInvariant :=
  amenable_iff_exists_isBiInvariant_of_ucb_eq_rightUcb ucb_eq_rightUcb_of_discreteTopology

/-- A discrete group `G` is amenable if and only if `UCB G` carries an inversion-invariant
bi-invariant mean. -/
theorem amenable_iff_exists_isBiInvariant_and_invOfEq_eq {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    Amenable G ↔ ∃ m : Mean G, m.IsBiInvariant ∧
      m.invOfEq ucb_eq_rightUcb_of_discreteTopology = m :=
  amenable_iff_exists_isBiInvariant_and_invOfEq_eq_of_ucb_eq_rightUcb
    ucb_eq_rightUcb_of_discreteTopology

/-- Every amenable discrete group admits a right-invariant mean on `UCB G`. -/
theorem Amenable.exists_isRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Amenable G] : ∃ m : Mean G, m.IsRightInvariant :=
  amenable_iff_exists_isRightInvariant.1 ‹_›

/-- Every amenable discrete group admits a bi-invariant mean on `UCB G`. -/
theorem Amenable.exists_isBiInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Amenable G] : ∃ m : Mean G, m.IsBiInvariant :=
  amenable_iff_exists_isBiInvariant.1 ‹_›

/-- A compact topological group `G` is amenable iff `UCB G` carries a right-invariant mean. -/
theorem amenable_iff_exists_isRightInvariant_of_compactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    Amenable G ↔ ∃ m : Mean G, m.IsRightInvariant :=
  amenable_iff_exists_isRightInvariant_of_ucb_eq_rightUcb ucb_eq_rightUcb_of_compactSpace

/-- A compact topological group `G` is amenable iff `UCB G` carries a bi-invariant mean. -/
theorem amenable_iff_exists_isBiInvariant_of_compactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    Amenable G ↔ ∃ m : Mean G, m.IsBiInvariant :=
  amenable_iff_exists_isBiInvariant_of_ucb_eq_rightUcb ucb_eq_rightUcb_of_compactSpace

end TauCeti
