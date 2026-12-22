module

public import PaperLib.GroupTheory.SubgroupGrowth.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Fintype.Perm

/-!
# Transitive Permutation Actions, Wohlfahrt's Formula, and Hall's Free-Group Recurrence

Enumerative theory of finite-index subgroups via permutation homomorphisms `G →* Equiv.Perm (Fin n)`
and transitive permutation representations: permutation homomorphism counts (`Group.permHomCount`),
transitive permutation homomorphisms (`MonoidHom.IsTransitivePerm`, `Group.transitivePermHoms`,
`Group.transitivePermHomCount`), formal power-series generating functions (`Group.permHomExpSeries`,
`Group.subgroupGrowthShiftSeries`), the unconditional Dey–Hall pointed-coset bijection
(`Group.deyHallEquiv`), Wohlfahrt's orbit-decomposition convolution formula, Dey's differential and
logarithmic-derivative power-series identities, and Marshall Hall's recurrence, two-sided factorial
bounds, and low-index values for finite-rank free groups.

## Main declarations

- `MonoidHom.IsTransitivePerm`, `MonoidHom.isTransitivePerm_iff`,
  `MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq`,
  `MonoidHom.isTransitivePerm_comp_mulEquiv_iff`,
  `MonoidHom.isTransitivePerm_permCongrHom_comp_iff`, `MonoidHom.isTransitivePerm_conj_comp_iff`,
  `MonoidHom.exists_isTransitivePerm_multiplicative_int_fin_two`,
  `MonoidHom.exists_not_isTransitivePerm_multiplicative_int_fin_two`.
- `Group.permHomCount`, `Group.transitivePermHoms`, `MulEquiv.transitivePermHomsEquiv`,
  `Group.transitivePermHomCount`, `Group.permHomExpSeries`, `Group.subgroupGrowthShiftSeries`.
- `Group.deyHallEquiv`, `Group.coe_fst_deyHallEquiv`, `Group.mem_fst_deyHallEquiv_iff`,
  `Group.transitivePermHomCount_eq_factorial_pred_mul_subgroupGrowth`.
- `Group.permHomCount_eq_sum_choose_mul_transitivePermHomCount`,
  `Group.permHomCount_eq_sum_choose_factorial_mul_subgroupGrowth`,
  `Group.permHomCount_div_factorial_pred_eq_sum`, `Group.isUnit_permHomExpSeries`,
  `Group.derivative_permHomExpSeries`, `Group.subgroupGrowthShiftSeries_eq_inv_mul_derivative`.
- `Group.permHomCount_freeGroup`, `Group.permHomCount_freeGroup_fin`,
  `Group.sum_factorial_pow_mul_subgroupGrowth_freeGroup`,
  `Group.subgroupGrowth_freeGroup_eq_sub_sum`,
  `Group.factorial_pow_pred_le_subgroupGrowth_freeGroup`,
  `Group.subgroupGrowth_freeGroup_le_mul_factorial_pow_pred`,
  `Group.subgroupGrowth_freeGroup_two_one`, `Group.subgroupGrowth_freeGroup_two_two`,
  `Group.subgroupGrowth_freeGroup_two_three`, `Group.subgroupGrowth_freeGroup_two_four`.

## References

* Abdelmalek Abdesselam, Bernhard Heim, Markus Neuhauser, *On a mod $3$ property of $\ell
  $-tuples of pairwise commuting permutations*, arXiv:2403.01441 (2024) (source licensed under
  CC BY 4.0).
-/
public section

/-! ### Transitive Permutation Homomorphisms -/

namespace MonoidHom

section TransitivePerm
variable {G Ω : Type*} [Group G]

/-- A permutation homomorphism `φ : G →* Equiv.Perm Ω` is transitive if `Ω` is nonempty and the
`G`-action induced by `φ` connects every pair of elements of `Ω`. -/
def IsTransitivePerm (φ : G →* Equiv.Perm Ω) : Prop := Nonempty Ω ∧ ∀ x y : Ω, ∃ g : G, φ g x = y

/-- Definitional unfolding of `MonoidHom.IsTransitivePerm`. -/
theorem isTransitivePerm_def (φ : G →* Equiv.Perm Ω) :
    φ.IsTransitivePerm = (Nonempty Ω ∧ ∀ x y : Ω, ∃ g : G, φ g x = y) := by rw [IsTransitivePerm]

/-- Unfolding equivalence characterizing `MonoidHom.IsTransitivePerm φ`. -/
@[simp, grind =] theorem isTransitivePerm_iff {φ : G →* Equiv.Perm Ω} :
    φ.IsTransitivePerm ↔ Nonempty Ω ∧ ∀ x y : Ω, ∃ g : G, φ g x = y := by rw [isTransitivePerm_def]

/-- The carrier `Ω` of a transitive permutation homomorphism `φ : G →* Equiv.Perm Ω` is nonempty. -/
theorem IsTransitivePerm.nonempty {φ : G →* Equiv.Perm Ω} (hφ : φ.IsTransitivePerm) : Nonempty Ω :=
  (isTransitivePerm_iff.mp hφ).1

/-- A transitive permutation homomorphism carries any `x : Ω` to any `y : Ω`. -/
theorem IsTransitivePerm.exists_apply_eq {φ : G →* Equiv.Perm Ω} (hφ : φ.IsTransitivePerm)
    (x y : Ω) : ∃ g : G, φ g x = y := (isTransitivePerm_iff.mp hφ).2 x y

/-- Given a basepoint `x₀ : Ω`, `φ : G →* Equiv.Perm Ω` is transitive iff the `φ(G)`-orbit of `x₀`
is all of `Ω`. -/
theorem isTransitivePerm_iff_forall_exists_apply_eq {φ : G →* Equiv.Perm Ω} (x₀ : Ω) :
    φ.IsTransitivePerm ↔ ∀ y : Ω, ∃ g : G, φ g x₀ = y := by
  rw [isTransitivePerm_iff]
  refine ⟨fun ⟨_, h⟩ y ↦ h x₀ y, fun h ↦ ⟨⟨x₀⟩, fun x y ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := h x; obtain ⟨g₂, rfl⟩ := h y
  exact ⟨g₂ * g₁⁻¹, by simp [Equiv.Perm.mul_apply]⟩

/-- No permutation homomorphism on an empty type is transitive. -/
theorem not_isTransitivePerm_of_isEmpty [IsEmpty Ω] (φ : G →* Equiv.Perm Ω) :
    ¬ φ.IsTransitivePerm := fun hφ ↦ not_nonempty_iff.mpr inferInstance hφ.nonempty

/-- Transporting the permutation carrier along `e : Ω ≃ Ω'` via `Equiv.permCongrHom` preserves and
reflects `IsTransitivePerm`. -/
theorem isTransitivePerm_permCongrHom_comp_iff {Ω' : Type*} (e : Ω ≃ Ω') (φ : G →* Equiv.Perm Ω) :
    ((e.permCongrHom : Equiv.Perm Ω →* Equiv.Perm Ω').comp φ).IsTransitivePerm ↔
      φ.IsTransitivePerm := by
  simp only [isTransitivePerm_iff, e.symm.nonempty_congr]
  refine ⟨fun ⟨hΩ, h⟩ ↦ ⟨hΩ, fun x y ↦ ?_⟩, fun ⟨hΩ, h⟩ ↦ ⟨hΩ, fun x' y' ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := h (e x) (e y)
    exact ⟨g, e.injective (by simpa [Equiv.permCongrHom_coe] using hg)⟩
  · obtain ⟨g, hg⟩ := h (e.symm x') (e.symm y')
    exact ⟨g, by simpa [Equiv.permCongrHom_coe] using congrArg e hg⟩

/-- Conjugating a permutation homomorphism by `σ : Equiv.Perm Ω` via `MulAut.conj σ` preserves and
reflects `IsTransitivePerm`. -/
theorem isTransitivePerm_conj_comp_iff (σ : Equiv.Perm Ω) (φ : G →* Equiv.Perm Ω) :
    ((MulAut.conj σ : Equiv.Perm Ω →* Equiv.Perm Ω).comp φ).IsTransitivePerm ↔
      φ.IsTransitivePerm := by
  have hEq : (MulAut.conj σ : Equiv.Perm Ω →* Equiv.Perm Ω) =
      (σ.permCongrHom : Equiv.Perm Ω →* Equiv.Perm Ω) := by
    ext τ x; simp [MulAut.conj_apply, Equiv.permCongrHom_coe]
  rw [hEq]; exact isTransitivePerm_permCongrHom_comp_iff σ φ
end TransitivePerm

section Precomposition
variable {G H Ω : Type*} [Group G] [Group H]

/-- Precomposing a transitive permutation homomorphism with a surjective homomorphism preserves
transitivity. -/
theorem IsTransitivePerm.comp_of_surjective {φ : H →* Equiv.Perm Ω} (hφ : φ.IsTransitivePerm)
    {f : G →* H} (hf : Function.Surjective f) : (φ.comp f).IsTransitivePerm := by
  refine isTransitivePerm_iff.mpr ⟨hφ.nonempty, fun x y ↦ ?_⟩
  obtain ⟨h, hh⟩ := hφ.exists_apply_eq x y; obtain ⟨g, rfl⟩ := hf h; exact ⟨g, hh⟩

/-- Precomposing with a surjective homomorphism `f : G →* H` preserves and reflects
`IsTransitivePerm`. -/
theorem isTransitivePerm_comp_of_surjective_iff {φ : H →* Equiv.Perm Ω} {f : G →* H}
    (hf : Function.Surjective f) : (φ.comp f).IsTransitivePerm ↔ φ.IsTransitivePerm :=
  ⟨fun h ↦ isTransitivePerm_iff.mpr
    ⟨h.nonempty, fun x y ↦ let ⟨g, hg⟩ := h.exists_apply_eq x y; ⟨f g, hg⟩⟩,
   fun h ↦ h.comp_of_surjective hf⟩

/-- Precomposing with a group isomorphism `e : G ≃* H` preserves and reflects `IsTransitivePerm`. -/
theorem isTransitivePerm_comp_mulEquiv_iff (φ : H →* Equiv.Perm Ω) (e : G ≃* H) :
    (φ.comp (e : G →* H)).IsTransitivePerm ↔ φ.IsTransitivePerm :=
  isTransitivePerm_comp_of_surjective_iff e.surjective
end Precomposition

section Witnesses
/-- Sending `Multiplicative.ofAdd 1` to `Equiv.swap 0 1` acts transitively on `Fin 2`. -/
theorem isTransitivePerm_zpowersHom_swap_fin_two :
    (zpowersHom (Equiv.Perm (Fin 2)) (Equiv.swap 0 1)).IsTransitivePerm := by
  rw [isTransitivePerm_iff_forall_exists_apply_eq (0 : Fin 2)]; intro y; fin_cases y
  · exact ⟨1, by simp⟩
  · exact ⟨Multiplicative.ofAdd 1, by simp [zpowersHom]⟩

/-- Positive `[Nontrivial]` witness on `Multiplicative ℤ →* Equiv.Perm (Fin 2)`. -/
theorem exists_isTransitivePerm_multiplicative_int_fin_two :
    ∃ φ : Multiplicative ℤ →* Equiv.Perm (Fin 2), φ.IsTransitivePerm :=
  ⟨zpowersHom (Equiv.Perm (Fin 2)) (Equiv.swap 0 1), isTransitivePerm_zpowersHom_swap_fin_two⟩

/-- The trivial homomorphism `G →* Equiv.Perm (Fin 2)` is not transitive. -/
theorem not_isTransitivePerm_one_fin_two (G : Type*) [Group G] :
    ¬ (1 : G →* Equiv.Perm (Fin 2)).IsTransitivePerm := by
  rw [isTransitivePerm_iff_forall_exists_apply_eq (0 : Fin 2)]
  rintro h; obtain ⟨_, hg⟩ := h 1; exact Fin.zero_ne_one hg

/-- Negative `[Nontrivial]` witness on `Multiplicative ℤ →* Equiv.Perm (Fin 2)`. -/
theorem exists_not_isTransitivePerm_multiplicative_int_fin_two :
    ∃ φ : Multiplicative ℤ →* Equiv.Perm (Fin 2), ¬ φ.IsTransitivePerm :=
  ⟨1, not_isTransitivePerm_one_fin_two (Multiplicative ℤ)⟩
end Witnesses
end MonoidHom

namespace Group

/-! ### Permutation Homomorphism Counts, Transitive Slices, and Generating Series -/

section PermHomCounts
section Definitions
variable (G : Type*) [Group G]

/-- The number $h_n(G) = |\mathrm{Hom}(G, S_n)|$ of homomorphisms `G →* Equiv.Perm (Fin n)`. -/
noncomputable def permHomCount (n : ℕ) : ℕ := Nat.card (G →* Equiv.Perm (Fin n))

/-- Definitional unfolding of `Group.permHomCount`. -/
theorem permHomCount_def (n : ℕ) : permHomCount G n = Nat.card (G →* Equiv.Perm (Fin n)) := by
  rw [permHomCount]

private lemma natCard_hom_eq_one_of_subsingleton (H : Type*) [Group H] [Subsingleton H] :
    Nat.card (G →* H) = 1 := by
  have : Unique (G →* H) := ⟨⟨1⟩, fun _ ↦ MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  exact Nat.card_unique

/-- Every group `G` admits a unique homomorphism into `Equiv.Perm (Fin 0)`. -/
@[simp, grind =] theorem permHomCount_zero : permHomCount G 0 = 1 := by
  rw [permHomCount_def]; exact natCard_hom_eq_one_of_subsingleton G (Equiv.Perm (Fin 0))

/-- Every group `G` admits a unique homomorphism into `Equiv.Perm (Fin 1)`. -/
@[simp, grind =] theorem permHomCount_one : permHomCount G 1 = 1 := by
  rw [permHomCount_def]; exact natCard_hom_eq_one_of_subsingleton G (Equiv.Perm (Fin 1))

/-- The slice $\mathcal{T}_n(G)$ of transitive homomorphisms `G →* Equiv.Perm (Fin n)`. -/
def transitivePermHoms (n : ℕ) : Set (G →* Equiv.Perm (Fin n)) := {φ | φ.IsTransitivePerm}

/-- Definitional unfolding of `Group.transitivePermHoms`. -/
theorem transitivePermHoms_def (n : ℕ) : transitivePermHoms G n = {φ | φ.IsTransitivePerm} := by
  rw [transitivePermHoms]

/-- There are no transitive permutation homomorphisms on the empty type `Fin 0`. -/
@[simp, grind =] theorem transitivePermHoms_zero : transitivePermHoms G 0 = ∅ := by
  ext φ; rw [transitivePermHoms_def]
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact MonoidHom.not_isTransitivePerm_of_isEmpty φ

/-- At degree `1`, the unique homomorphism `1 : G →* Equiv.Perm (Fin 1)` is transitive. -/
theorem transitivePermHoms_one : transitivePermHoms G 1 = {1} := by
  ext φ; rw [transitivePermHoms_def]
  have hφ : φ = 1 := MonoidHom.ext fun _ ↦ Subsingleton.elim _ _
  subst hφ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true,
    MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq (0 : Fin 1)]
  exact fun _ ↦ ⟨1, Subsingleton.elim _ _⟩

/-- The number $t_n(G)$ of transitive homomorphisms `G →* Equiv.Perm (Fin n)`, guarded to `0` at
`n = 0`. -/
noncomputable def transitivePermHomCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card (transitivePermHoms G n)

/-- Definitional unfolding of `Group.transitivePermHomCount`. -/
theorem transitivePermHomCount_def (n : ℕ) :
    transitivePermHomCount G n = if n = 0 then 0 else Nat.card (transitivePermHoms G n) := by
  rw [transitivePermHomCount]

/-- At degree `0`, the guarded count `transitivePermHomCount G 0` vanishes. -/
@[simp, grind =] theorem transitivePermHomCount_zero : transitivePermHomCount G 0 = 0 := by
  simp [transitivePermHomCount_def]

/-- Every group `G` has exactly one transitive permutation homomorphism of degree `1`. -/
@[simp, grind =] theorem transitivePermHomCount_one : transitivePermHomCount G 1 = 1 := by
  rw [transitivePermHomCount_def, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
    transitivePermHoms_one, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- The exponential generating series $H_G(X) = \sum_{n \ge 0} \frac{h_n(G)}{n!} X^n \in
\mathbb{Q}\llbracket X \rrbracket$ of permutation homomorphism counts. -/
noncomputable def permHomExpSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (permHomCount G n : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `Group.permHomExpSeries`. -/
theorem permHomExpSeries_def :
    permHomExpSeries G = PowerSeries.mk fun n ↦ (permHomCount G n : ℚ) / (n.factorial : ℚ) := by
  rw [permHomExpSeries]

/-- The `n`-th coefficient of `Group.permHomExpSeries G` is `h_n(G) / n!`. -/
@[simp, grind =] theorem coeff_permHomExpSeries (n : ℕ) :
    PowerSeries.coeff n (permHomExpSeries G) = (permHomCount G n : ℚ) / (n.factorial : ℚ) := by
  rw [permHomExpSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `Group.permHomExpSeries G` equals `1`. -/
@[simp, grind =] theorem constantCoeff_permHomExpSeries :
    PowerSeries.constantCoeff (permHomExpSeries G) = 1 := by
  rw [permHomExpSeries_def, PowerSeries.constantCoeff_mk, permHomCount_zero, Nat.factorial_zero]
  norm_num

/-- The shifted subgroup growth generating series $L_G(X) = \sum_{k \ge 0} a_{k+1}(G) X^k \in
\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def subgroupGrowthShiftSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (subgroupGrowth G (k + 1) : ℚ)

/-- Definitional unfolding of `Group.subgroupGrowthShiftSeries`. -/
theorem subgroupGrowthShiftSeries_def :
    subgroupGrowthShiftSeries G = PowerSeries.mk fun k ↦ (subgroupGrowth G (k + 1) : ℚ) := by
  rw [subgroupGrowthShiftSeries]

/-- The `k`-th coefficient of `Group.subgroupGrowthShiftSeries G` is `a_{k+1}(G)`. -/
@[simp, grind =] theorem coeff_subgroupGrowthShiftSeries (k : ℕ) :
    PowerSeries.coeff k (subgroupGrowthShiftSeries G) = (subgroupGrowth G (k + 1) : ℚ) := by
  rw [subgroupGrowthShiftSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `Group.subgroupGrowthShiftSeries G` equals `1`. -/
@[simp, grind =] theorem constantCoeff_subgroupGrowthShiftSeries :
    PowerSeries.constantCoeff (subgroupGrowthShiftSeries G) = 1 := by
  rw [subgroupGrowthShiftSeries_def, PowerSeries.constantCoeff_mk, zero_add, subgroupGrowth_one,
    Nat.cast_one]
end Definitions

section SliceAndIsoAPI

/-- A homomorphism `φ : G →* Equiv.Perm (Fin n)` lies in `transitivePermHoms G n` iff it is
transitive. -/
@[simp, grind =] theorem mem_transitivePermHoms_iff {G : Type*} [Group G] {n : ℕ}
    {φ : G →* Equiv.Perm (Fin n)} :
    φ ∈ transitivePermHoms G n ↔ φ.IsTransitivePerm := by rw [transitivePermHoms_def]; rfl

/-- For `n ≠ 0`, `transitivePermHomCount G n` equals `Nat.card (transitivePermHoms G n)`. -/
theorem transitivePermHomCount_of_ne_zero {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0) :
    transitivePermHomCount G n = Nat.card (transitivePermHoms G n) := by
  simp [transitivePermHomCount_def, hn]

section Pair
variable {G H : Type*} [Group G] [Group H]

/-- Isomorphic groups have identical permutation homomorphism counts at every degree `n`. -/
theorem permHomCount_congr (e : G ≃* H) (n : ℕ) : permHomCount G n = permHomCount H n := by
  rw [permHomCount_def, permHomCount_def]; exact Nat.card_congr e.monoidHomCongrLeftEquiv

/-- A group isomorphism `e : G ≃* H` induces a bijection between transitive permutation slices. -/
def _root_.MulEquiv.transitivePermHomsEquiv (e : G ≃* H) (n : ℕ) :
    ↥(transitivePermHoms G n) ≃ ↥(transitivePermHoms H n) where
  toFun φ := ⟨φ.val.comp (e.symm : H →* G),
    mem_transitivePermHoms_iff.mpr ((MonoidHom.isTransitivePerm_comp_mulEquiv_iff φ.val e.symm).mpr
      (mem_transitivePermHoms_iff.mp φ.property))⟩
  invFun ψ := ⟨ψ.val.comp (e : G →* H),
    mem_transitivePermHoms_iff.mpr ((MonoidHom.isTransitivePerm_comp_mulEquiv_iff ψ.val e).mpr
      (mem_transitivePermHoms_iff.mp ψ.property))⟩
  left_inv φ := by ext g x; simp
  right_inv ψ := by ext h x; simp

/-- Definitional unfolding of `MulEquiv.transitivePermHomsEquiv`. -/
theorem _root_.MulEquiv.transitivePermHomsEquiv_def (e : G ≃* H) (n : ℕ) :
    e.transitivePermHomsEquiv n = {
      toFun := fun φ ↦ ⟨φ.val.comp (e.symm : H →* G), mem_transitivePermHoms_iff.mpr
        ((MonoidHom.isTransitivePerm_comp_mulEquiv_iff φ.val e.symm).mpr
          (mem_transitivePermHoms_iff.mp φ.property))⟩
      invFun := fun ψ ↦ ⟨ψ.val.comp (e : G →* H), mem_transitivePermHoms_iff.mpr
        ((MonoidHom.isTransitivePerm_comp_mulEquiv_iff ψ.val e).mpr
          (mem_transitivePermHoms_iff.mp ψ.property))⟩
      left_inv := fun φ ↦ by ext g x; simp
      right_inv := fun ψ ↦ by ext h x; simp } := by rw [MulEquiv.transitivePermHomsEquiv]

/-- Underlying homomorphism image under `MulEquiv.transitivePermHomsEquiv`. -/
@[simp, grind =] theorem _root_.MulEquiv.transitivePermHomsEquiv_apply (e : G ≃* H) (n : ℕ)
    (φ : ↥(transitivePermHoms G n)) :
    (e.transitivePermHomsEquiv n φ : H →* Equiv.Perm (Fin n)) = φ.val.comp (e.symm : H →* G) :=
        by rfl

/-- Underlying homomorphism image under `(MulEquiv.transitivePermHomsEquiv e n).symm`. -/
@[simp, grind =] theorem _root_.MulEquiv.transitivePermHomsEquiv_symm_apply (e : G ≃* H) (n : ℕ)
    (ψ : ↥(transitivePermHoms H n)) :
    ((e.transitivePermHomsEquiv n).symm ψ : G →* Equiv.Perm (Fin n)) =
      ψ.val.comp (e : G →* H) := by rfl

/-- Compatibility of `MulEquiv.transitivePermHomsEquiv` with inversion of group isomorphisms. -/
theorem _root_.MulEquiv.transitivePermHomsEquiv_symm (e : G ≃* H) (n : ℕ) :
    (e.transitivePermHomsEquiv n).symm = e.symm.transitivePermHomsEquiv n := by rfl

/-- Isomorphic groups have identical transitive permutation homomorphism counts at every `n`. -/
theorem transitivePermHomCount_congr (e : G ≃* H) (n : ℕ) :
    transitivePermHomCount G n = transitivePermHomCount H n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [transitivePermHomCount_of_ne_zero hn, transitivePermHomCount_of_ne_zero hn]
    exact Nat.card_congr (e.transitivePermHomsEquiv n)

/-- Isomorphic groups have identical exponential permutation generating series. -/
theorem permHomExpSeries_congr (e : G ≃* H) : permHomExpSeries G = permHomExpSeries H := by
  ext n; simp [permHomCount_congr e n]

/-- Isomorphic groups have identical shifted subgroup growth generating series. -/
theorem subgroupGrowthShiftSeries_congr (e : G ≃* H) :
    subgroupGrowthShiftSeries G = subgroupGrowthShiftSeries H := by
  ext k; simp [subgroupGrowth_congr e (k + 1)]
end Pair

/-- On the identity isomorphism `MulEquiv.refl G`, `transitivePermHomsEquiv` is `Equiv.refl`. -/
@[simp] theorem _root_.MulEquiv.transitivePermHomsEquiv_refl (G : Type*) [Group G] (n : ℕ) :
    (MulEquiv.refl G).transitivePermHomsEquiv n = Equiv.refl _ := by ext φ g x; simp

/-- Compatibility of `MulEquiv.transitivePermHomsEquiv` with composition of group isomorphisms. -/
theorem _root_.MulEquiv.transitivePermHomsEquiv_trans {G H K : Type*} [Group G] [Group H]
    [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) (n : ℕ) :
    (e₁.trans e₂).transitivePermHomsEquiv n =
      (e₁.transitivePermHomsEquiv n).trans (e₂.transitivePermHomsEquiv n) := by ext φ k x; simp
end SliceAndIsoAPI
end PermHomCounts

/-! ### Dey–Hall Pointed-Coset Bijection -/

section DeyHallBijection
private abbrev PointedSliceProd (G : Type*) [Group G] {n : ℕ} (hn : n ≠ 0) : Type _ :=
  ↥(subgroupsOfIndex G n) ×
    {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩}
section Helpers
variable {G : Type*} [Group G] {n : ℕ}
private noncomputable def baseQuotientEquivFin (hn : n ≠ 0)
    (H : ↥(subgroupsOfIndex G n)) : G ⧸ H.val ≃ Fin n :=
  have : H.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndex hn H.property
  let e₀ : G ⧸ H.val ≃ Fin n := Finite.equivFinOfCardEq (mem_subgroupsOfIndex_iff.mp H.property)
  e₀.trans (Equiv.swap (e₀ ((1 : G) : G ⧸ H.val)) ⟨0, Nat.pos_of_ne_zero hn⟩)

private lemma baseQuotientEquivFin_one (hn : n ≠ 0) (H : ↥(subgroupsOfIndex G n)) :
    baseQuotientEquivFin hn H ((1 : G) : G ⧸ H.val) = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
  simp [baseQuotientEquivFin]

private lemma baseQuotientEquivFin_symm_zero (hn : n ≠ 0) (H : ↥(subgroupsOfIndex G n)) :
    (baseQuotientEquivFin hn H).symm ⟨0, Nat.pos_of_ne_zero hn⟩ = ((1 : G) : G ⧸ H.val) := by
  rw [← baseQuotientEquivFin_one hn H, Equiv.symm_apply_apply]

private def permStabilizer {Ω : Type*} (φ : G →* Equiv.Perm Ω) (x₀ : Ω) : Subgroup G where
  carrier := {g : G | φ g x₀ = x₀}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by change φ (a * b) x₀ = x₀; rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change φ a⁻¹ x₀ = x₀; simpa [map_inv, Equiv.Perm.inv_def] using congrArg (φ a).symm (Eq.symm ha)

private noncomputable def orbitEquiv (hn : n ≠ 0) (φ : ↥(transitivePermHoms G n)) :
    G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩ ≃ Fin n :=
  Equiv.ofBijective
    (Quotient.lift (fun g : G ↦ φ.val g ⟨0, Nat.pos_of_ne_zero hn⟩) fun g₁ g₂ hrel ↦ by
      have hmem : φ.val (g₁⁻¹ * g₂) ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ :=
        QuotientGroup.leftRel_apply.mp hrel
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at hmem
      exact hmem.symm)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change φ.val g₁ _ = φ.val g₂ _ at hEq; rw [QuotientGroup.eq]; change φ.val (g₁⁻¹ * g₂) _ = _
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hEq, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply],
     fun y ↦ by
      obtain ⟨g, hg⟩ := ((MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq
        ⟨0, Nat.pos_of_ne_zero hn⟩).mp (mem_transitivePermHoms_iff.mp φ.property)) y
      exact ⟨(g : G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩), hg⟩⟩

private lemma orbitEquiv_mk (hn : n ≠ 0) (φ : ↥(transitivePermHoms G n)) (g : G) :
    orbitEquiv hn φ (g : G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩) =
      φ.val g ⟨0, Nat.pos_of_ne_zero hn⟩ := rfl

private def deyHallFst (hn : n ≠ 0) (φ : ↥(transitivePermHoms G n)) : ↥(subgroupsOfIndex G n) :=
  ⟨permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩, by
    rw [mem_subgroupsOfIndex_iff, Subgroup.index, Nat.card_congr (orbitEquiv hn φ), Nat.card_fin]⟩

private noncomputable def deyHallSnd (hn : n ≠ 0) (φ : ↥(transitivePermHoms G n)) :
    {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩} :=
  ⟨(baseQuotientEquivFin hn (deyHallFst hn φ)).symm.trans (orbitEquiv hn φ), by
    change orbitEquiv hn φ
      ((baseQuotientEquivFin hn (deyHallFst hn φ)).symm ⟨0, Nat.pos_of_ne_zero hn⟩) = _
    rw [baseQuotientEquivFin_symm_zero hn (deyHallFst hn φ)]
    change orbitEquiv hn φ ((1 : G) : G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩) = _
    rw [orbitEquiv_mk, map_one, Equiv.Perm.one_apply]⟩

private noncomputable def deyHallRawHom (hn : n ≠ 0) (p : PointedSliceProd G hn) :
    G →* Equiv.Perm (Fin n) :=
  let γ : G ⧸ p.1.val ≃ Fin n := (baseQuotientEquivFin hn p.1).trans p.2.val
  { toFun := fun g ↦ γ.symm.trans ((MulAction.toPerm g).trans γ)
    map_one' := by ext y; simp [MulAction.toPerm_apply]
    map_mul' := fun g₁ g₂ ↦ by ext y; simp [MulAction.toPerm_apply, mul_smul] }

private lemma deyHallRawHom_apply (hn : n ≠ 0) (p : PointedSliceProd G hn) (g : G) (y : Fin n) :
    deyHallRawHom hn p g y =
      p.2.val (baseQuotientEquivFin hn p.1
        (g • (baseQuotientEquivFin hn p.1).symm (p.2.val.symm y))) := rfl

private lemma deyHallRawHom_apply_zero (hn : n ≠ 0) (p : PointedSliceProd G hn) (g : G) :
    deyHallRawHom hn p g ⟨0, Nat.pos_of_ne_zero hn⟩ =
      p.2.val (baseQuotientEquivFin hn p.1 (g : G ⧸ p.1.val)) := by
  have hsymm : p.2.val.symm ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
    simpa using congrArg p.2.val.symm p.2.property.symm
  have hsmul : g • ((1 : G) : G ⧸ p.1.val) = (g : G ⧸ p.1.val) := by
    change ((g * 1 : G) : G ⧸ p.1.val) = (g : G ⧸ p.1.val); rw [mul_one]
  rw [deyHallRawHom_apply, hsymm, baseQuotientEquivFin_symm_zero, hsmul]

private noncomputable def deyHallInvFun (hn : n ≠ 0) (p : PointedSliceProd G hn) :
    ↥(transitivePermHoms G n) :=
  ⟨deyHallRawHom hn p, by
    rw [mem_transitivePermHoms_iff,
      MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq ⟨0, Nat.pos_of_ne_zero hn⟩]
    intro y
    obtain ⟨q, hq⟩ := (baseQuotientEquivFin hn p.1).surjective (p.2.val.symm y)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, by rw [deyHallRawHom_apply_zero, hq, Equiv.apply_symm_apply]⟩⟩

private lemma deyHallInvFun_injective (hn : n ≠ 0) :
    Function.Injective (deyHallInvFun (G := G) hn) := by
  rintro ⟨H₁, σ₁⟩ ⟨H₂, σ₂⟩ hEq
  have hRaw : deyHallRawHom hn (H₁, σ₁) = deyHallRawHom hn (H₂, σ₂) := congrArg Subtype.val hEq
  have hbase : ∀ g : G, σ₁.val (baseQuotientEquivFin hn H₁ (g : G ⧸ H₁.val)) =
      σ₂.val (baseQuotientEquivFin hn H₂ (g : G ⧸ H₂.val)) := fun g ↦ by
    rw [← deyHallRawHom_apply_zero hn (H₁, σ₁) g, ← deyHallRawHom_apply_zero hn (H₂, σ₂) g, hRaw]
  have hmem : ∀ (H : ↥(subgroupsOfIndex G n)) (σ : Equiv.Perm (Fin n)),
      σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ → ∀ g : G,
      g ∈ H.val ↔ σ (baseQuotientEquivFin hn H (g : G ⧸ H.val)) = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
    intro H σ hσ g
    rw [← hσ, σ.injective.eq_iff, ← baseQuotientEquivFin_one hn H,
      (baseQuotientEquivFin hn H).injective.eq_iff, QuotientGroup.eq]
    simp
  have hH : H₁ = H₂ := by
      ext g; rw [hmem H₁ σ₁.val σ₁.property g, hmem H₂ σ₂.val σ₂.property g, hbase g]
  subst hH; refine Prod.ext rfl (Subtype.ext (Equiv.ext fun y ↦ ?_))
  obtain ⟨q, rfl⟩ := (baseQuotientEquivFin hn H₁).surjective y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hbase g

private lemma deyHall_left_inv (hn : n ≠ 0) (φ : ↥(transitivePermHoms G n)) :
    deyHallInvFun hn (deyHallFst hn φ, deyHallSnd hn φ) = φ := by
  refine Subtype.ext (MonoidHom.ext fun g ↦ Equiv.ext fun y ↦ ?_)
  obtain ⟨q, rfl⟩ := (orbitEquiv hn φ).surjective y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  let eB : G ⧸ (deyHallFst hn φ).val ≃ Fin n := baseQuotientEquivFin hn (deyHallFst hn φ)
  let eO : G ⧸ (deyHallFst hn φ).val ≃ Fin n := orbitEquiv hn φ
  let qx : G ⧸ (deyHallFst hn φ).val := (x : G ⧸ (deyHallFst hn φ).val)
  change eO (eB.symm (eB (g • eB.symm (eB (eO.symm (eO qx)))))) = φ.val g (eO qx)
  rw [eO.symm_apply_apply, eB.symm_apply_apply, eB.symm_apply_apply]
  have hsmul : g • qx = ((g * x : G) : G ⧸ (deyHallFst hn φ).val) := rfl
  rw [hsmul]
  change orbitEquiv hn φ ((g * x : G) : G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩) =
    φ.val g (orbitEquiv hn φ (x : G ⧸ permStabilizer φ.val ⟨0, Nat.pos_of_ne_zero hn⟩))
  rw [orbitEquiv_mk, orbitEquiv_mk, map_mul, Equiv.Perm.mul_apply]
end Helpers

/-- The Dey–Hall pointed-coset bijection for any group `G` and `n ≠ 0`: transitive permutation
homomorphisms `G →* Equiv.Perm (Fin n)` correspond bijectively to pairs `(H, σ)` consisting of an
index-`n` subgroup `H ≤ G` (the stabilizer of `0`) and a relabeling `σ : Equiv.Perm (Fin n)`
fixing `0`. -/
noncomputable def deyHallEquiv (G : Type*) [Group G] {n : ℕ} (hn : n ≠ 0) :
    ↥(transitivePermHoms G n) ≃ ↥(subgroupsOfIndex G n) ×
      {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩} where
  toFun φ := (deyHallFst hn φ, deyHallSnd hn φ)
  invFun := deyHallInvFun hn
  left_inv := deyHall_left_inv hn
  right_inv p := deyHallInvFun_injective hn (deyHall_left_inv hn (deyHallInvFun hn p))

/-- The underlying carrier of the subgroup component of `Group.deyHallEquiv G hn φ` is the
stabilizer of `0 : Fin n`. -/
@[simp, grind =] theorem coe_fst_deyHallEquiv (G : Type*) [Group G] {n : ℕ} (hn : n ≠ 0)
    (φ : ↥(transitivePermHoms G n)) :
    ((deyHallEquiv G hn φ).1.val : Set G) =
      {g : G | φ.val g ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩} := by rfl

/-- Membership characterization for the subgroup component of `Group.deyHallEquiv G hn φ`. -/
@[simp, grind =] theorem mem_fst_deyHallEquiv_iff {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (φ : ↥(transitivePermHoms G n)) (g : G) :
    g ∈ (deyHallEquiv G hn φ).1.val ↔
      φ.val g ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ := by rfl

/-- Under `(deyHallEquiv G hn).symm`, the stabilizer of `0` in `G` recovers the subgroup `p.1.1`. -/
theorem deyHallEquiv_symm_apply_zero_eq_zero_iff (G : Type*) [Group G] {n : ℕ} (hn : n ≠ 0)
    (p : ↥(subgroupsOfIndex G n) ×
      {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩})
    (g : G) : ((deyHallEquiv G hn).symm p).val g ⟨0, Nat.pos_of_ne_zero hn⟩ =
      ⟨0, Nat.pos_of_ne_zero hn⟩ ↔ g ∈ p.1.val := by
  have hp := (deyHallEquiv G hn).apply_symm_apply p
  have hmem := mem_fst_deyHallEquiv_iff hn ((deyHallEquiv G hn).symm p) g
  rw [hp] at hmem; exact hmem.symm

/-- Unconditionally for every group `G` and every `n : ℕ`,
`transitivePermHomCount G n = (n - 1)! * subgroupGrowth G n`. -/
theorem transitivePermHomCount_eq_factorial_pred_mul_subgroupGrowth (G : Type*) [Group G]
    (n : ℕ) : transitivePermHomCount G n = (n - 1).factorial * subgroupGrowth G n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [transitivePermHomCount_of_ne_zero hn, subgroupGrowth_of_ne_zero hn,
      Nat.card_congr (deyHallEquiv G hn), Nat.card_prod,
      natCard_perm_fixed_eq_factorial_pred (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n), mul_comm]
end DeyHallBijection

/-! ### Wohlfahrt's Convolution Formula and Dey's Power-Series Identity -/

section WohlfahrtFormula
private lemma finite_permHom (G : Type*) [Group G] [Group.FG G] (n : ℕ) :
    Finite (G →* Equiv.Perm (Fin n)) := by
  obtain ⟨S, _, hSgen⟩ := Group.rank_spec G
  have hres : Function.Injective (fun (φ : G →* Equiv.Perm (Fin n)) (s : ↥S) ↦ φ s.val) :=
    fun φ₁ φ₂ h ↦ by
      have htop : (⊤ : Subgroup G) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
        rw [← hSgen, Subgroup.closure_le]; exact fun s hs ↦ congrFun h ⟨s, hs⟩
      exact MonoidHom.ext fun g ↦ htop (Subgroup.mem_top g)
  exact Finite.of_injective _ hres
section OrbitHelpers
variable {G : Type*} [Group G]
private noncomputable def baseOrbit {n : ℕ} (hn : n ≠ 0)
    (φ : G →* Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun y : Fin n ↦ ∃ g : G, φ g ⟨0, Nat.pos_of_ne_zero hn⟩ = y

private lemma mem_baseOrbit_iff {n : ℕ} (hn : n ≠ 0) (φ : G →* Equiv.Perm (Fin n)) (y : Fin n) :
    y ∈ baseOrbit hn φ ↔ ∃ g : G, φ g ⟨0, Nat.pos_of_ne_zero hn⟩ = y := by
  classical simp [baseOrbit]

private lemma zero_mem_baseOrbit {n : ℕ} (hn : n ≠ 0) (φ : G →* Equiv.Perm (Fin n)) :
    ⟨0, Nat.pos_of_ne_zero hn⟩ ∈ baseOrbit hn φ := (mem_baseOrbit_iff hn φ _).mpr ⟨1, by simp⟩

private lemma apply_mem_baseOrbit_iff {n : ℕ} (hn : n ≠ 0) (φ : G →* Equiv.Perm (Fin n))
    (g : G) (y : Fin n) : φ g y ∈ baseOrbit hn φ ↔ y ∈ baseOrbit hn φ := by
  rw [mem_baseOrbit_iff, mem_baseOrbit_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨g * h, ?_⟩⟩
  · rw [map_mul, map_inv, Equiv.Perm.mul_apply, hh, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rw [map_mul, Equiv.Perm.mul_apply, hh]

private def restrictPermIn {n k : ℕ} {Ω : Finset (Fin n)} (ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω})
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ y : Fin n, σ y ∈ Ω ↔ y ∈ Ω) : Equiv.Perm (Fin k) where
  toFun i := ι₁.symm ⟨σ (ι₁ i).val, (hσ _).mpr (ι₁ i).property⟩
  invFun i := ι₁.symm ⟨σ.symm (ι₁ i).val, by
    have h := (hσ (σ.symm (ι₁ i).val)).mp; rw [σ.apply_symm_apply] at h; exact h (ι₁ i).property⟩
  left_inv i := by simp
  right_inv i := by simp

private def restrictPermOut {n m : ℕ} {Ω : Finset (Fin n)} (ι₂ : Fin m ≃ {y : Fin n // y ∉ Ω})
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ y : Fin n, σ y ∈ Ω ↔ y ∈ Ω) : Equiv.Perm (Fin m) where
  toFun j := ι₂.symm ⟨σ (ι₂ j).val, mt (hσ _).mp (ι₂ j).property⟩
  invFun j := ι₂.symm ⟨σ.symm (ι₂ j).val, fun hmem ↦ (ι₂ j).property (by
    have h := (hσ _).mpr hmem; rwa [σ.apply_symm_apply] at h)⟩
  left_inv j := by simp
  right_inv j := by simp

private def patchHom {n k m : ℕ} {Ω : Finset (Fin n)} (ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω})
    (ι₂ : Fin m ≃ {y : Fin n // y ∉ Ω})
    (p : ↥(transitivePermHoms G k) × (G →* Equiv.Perm (Fin m))) : G →* Equiv.Perm (Fin n) :=
  let s : Fin k ⊕ Fin m ≃ Fin n := (ι₁.sumCongr ι₂).trans (Equiv.sumCompl (· ∈ Ω))
  { toFun := fun g ↦ s.symm.trans (((p.1.val g).sumCongr (p.2 g)).trans s)
    map_one' := by ext y; simp
    map_mul' := fun g₁ g₂ ↦ by
      ext y; obtain ⟨z, rfl⟩ := s.surjective y; cases z <;> simp [Equiv.Perm.mul_apply] }

private lemma patchHom_apply_in {n k m : ℕ} {Ω : Finset (Fin n)}
    (ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω}) (ι₂ : Fin m ≃ {y : Fin n // y ∉ Ω})
    (p : ↥(transitivePermHoms G k) × (G →* Equiv.Perm (Fin m))) (g : G) (i : Fin k) :
    patchHom ι₁ ι₂ p g (ι₁ i).val = (ι₁ (p.1.val g i)).val := by
  let s : Fin k ⊕ Fin m ≃ Fin n := (ι₁.sumCongr ι₂).trans (Equiv.sumCompl (· ∈ Ω))
  have hs : s (Sum.inl i) = (ι₁ i).val := rfl; rw [← hs]
  change s (((p.1.val g).sumCongr (p.2 g)) (s.symm (s (Sum.inl i)))) = (ι₁ (p.1.val g i)).val
  rw [Equiv.symm_apply_apply]; rfl

private lemma patchHom_apply_out {n k m : ℕ} {Ω : Finset (Fin n)}
    (ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω}) (ι₂ : Fin m ≃ {y : Fin n // y ∉ Ω})
    (p : ↥(transitivePermHoms G k) × (G →* Equiv.Perm (Fin m))) (g : G) (j : Fin m) :
    patchHom ι₁ ι₂ p g (ι₂ j).val = (ι₂ (p.2 g j)).val := by
  let s : Fin k ⊕ Fin m ≃ Fin n := (ι₁.sumCongr ι₂).trans (Equiv.sumCompl (· ∈ Ω))
  have hs : s (Sum.inr j) = (ι₂ j).val := rfl; rw [← hs]
  change s (((p.1.val g).sumCongr (p.2 g)) (s.symm (s (Sum.inr j)))) = (ι₂ (p.2 g j)).val
  rw [Equiv.symm_apply_apply]; rfl

private def orbitFiberEquivOfEquivs {n k m : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {Ω : Finset (Fin n)}
    (ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω}) (ι₂ : Fin m ≃ {y : Fin n // y ∉ Ω})
    (hi₀ : (ι₁ ⟨0, Nat.pos_of_ne_zero hk⟩).val = ⟨0, Nat.pos_of_ne_zero hn⟩) :
    {φ : G →* Equiv.Perm (Fin n) // baseOrbit hn φ = Ω} ≃
      ↥(transitivePermHoms G k) × (G →* Equiv.Perm (Fin m)) where
  toFun φ :=
    have hstab : ∀ (g : G) (y : Fin n), φ.val g y ∈ Ω ↔ y ∈ Ω := fun g y ↦ by
      have h := apply_mem_baseOrbit_iff hn φ.val g y; rwa [φ.property] at h
    ⟨⟨{ toFun := fun g ↦ restrictPermIn ι₁ (φ.val g) (hstab g)
        map_one' := by ext i; simp [restrictPermIn]
        map_mul' := fun g₁ g₂ ↦ by ext i; simp [restrictPermIn, Equiv.Perm.mul_apply] }, by
      rw [mem_transitivePermHoms_iff,
        MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq ⟨0, Nat.pos_of_ne_zero hk⟩]
      intro i
      have hy : (ι₁ i).val ∈ baseOrbit hn φ.val := φ.property.symm ▸ (ι₁ i).property
      obtain ⟨g, hg⟩ := (mem_baseOrbit_iff hn φ.val _).mp hy
      refine ⟨g, ?_⟩
      change ι₁.symm ⟨φ.val g (ι₁ ⟨0, Nat.pos_of_ne_zero hk⟩).val, _⟩ = i; simp [hi₀, hg]⟩,
     { toFun := fun g ↦ restrictPermOut ι₂ (φ.val g) (hstab g)
       map_one' := by ext j; simp [restrictPermOut]
       map_mul' := fun g₁ g₂ ↦ by ext j; simp [restrictPermOut, Equiv.Perm.mul_apply] }⟩
  invFun p :=
    ⟨patchHom ι₁ ι₂ p, by
      ext y; rw [mem_baseOrbit_iff]; constructor
      · rintro ⟨g, rfl⟩; rw [← hi₀, patchHom_apply_in]; exact (ι₁ _).property
      · intro hy
        obtain ⟨g, hg⟩ := ((MonoidHom.isTransitivePerm_iff_forall_exists_apply_eq
          ⟨0, Nat.pos_of_ne_zero hk⟩).mp (mem_transitivePermHoms_iff.mp p.1.property))
              (ι₁.symm ⟨y, hy⟩)
        exact ⟨g, by rw [← hi₀, patchHom_apply_in, hg, Equiv.apply_symm_apply]⟩⟩
  left_inv φ := by
    refine Subtype.ext (MonoidHom.ext fun g ↦ Equiv.ext fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · obtain ⟨i, hi⟩ := ι₁.surjective ⟨y, hy⟩
      have hy' : y = (ι₁ i).val := (congrArg Subtype.val hi).symm
      rw [hy', patchHom_apply_in]; change (ι₁ (ι₁.symm ⟨φ.val g (ι₁ i).val, _⟩)).val = _; simp
    · obtain ⟨j, hj⟩ := ι₂.surjective ⟨y, hy⟩
      have hy' : y = (ι₂ j).val := (congrArg Subtype.val hj).symm
      rw [hy', patchHom_apply_out]; change (ι₂ (ι₂.symm ⟨φ.val g (ι₂ j).val, _⟩)).val = _; simp
  right_inv := by
    rintro ⟨φ₁, φ₂⟩
    refine Prod.ext (Subtype.ext (MonoidHom.ext fun g ↦ Equiv.ext fun i ↦ ?_))
      (MonoidHom.ext fun g ↦ Equiv.ext fun j ↦ ?_)
    · change ι₁.symm ⟨patchHom ι₁ ι₂ (φ₁, φ₂) g (ι₁ i).val, _⟩ =
        φ₁.val g i; simp [patchHom_apply_in]
    · change ι₂.symm ⟨patchHom ι₁ ι₂ (φ₁, φ₂) g (ι₂ j).val, _⟩ = φ₂ g j; simp [patchHom_apply_out]

private lemma natCard_orbitFiber_eq {n k : ℕ} (hn : n ≠ 0) {Ω : Finset (Fin n)}
    (hx₀ : ⟨0, Nat.pos_of_ne_zero hn⟩ ∈ Ω) (hk : Ω.card = k) :
    Nat.card {φ : G →* Equiv.Perm (Fin n) // baseOrbit hn φ = Ω} =
      transitivePermHomCount G k * permHomCount G (n - k) := by
  have hk0 : k ≠ 0 := hk ▸ Finset.card_ne_zero.mpr ⟨_, hx₀⟩
  let z₀ : {y : Fin n // y ∈ Ω} := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, hx₀⟩
  let e₀ : {y : Fin n // y ∈ Ω} ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])
  let ι₁ : Fin k ≃ {y : Fin n // y ∈ Ω} :=
    (Equiv.swap (e₀ z₀) ⟨0, Nat.pos_of_ne_zero hk0⟩).trans e₀.symm
  have hi₀ : (ι₁ ⟨0, Nat.pos_of_ne_zero hk0⟩).val = ⟨0, Nat.pos_of_ne_zero hn⟩ := by simp [ι₁, z₀]
  let ι₂ : Fin (n - k) ≃ {y : Fin n // y ∉ Ω} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hk])).symm
  rw [Nat.card_congr (orbitFiberEquivOfEquivs hn hk0 ι₁ ι₂ hi₀), Nat.card_prod,
    transitivePermHomCount_of_ne_zero hk0, permHomCount_def]

private def pointedSubsets (n : ℕ) (hn : n ≠ 0) (k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun Ω : Finset (Fin n) ↦ ⟨0, Nat.pos_of_ne_zero hn⟩ ∈ Ω ∧ Ω.card = k

private lemma card_pointedSubsets {n k : ℕ} (hn : n ≠ 0) (hk : 1 ≤ k) :
    (pointedSubsets n hn k).card = (n - 1).choose (k - 1) := by
  let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hcard_erase : ((Finset.univ : Finset (Fin n)).erase x₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_fin]
  rw [← hcard_erase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun Ω _ ↦ Ω.erase x₀) ?_ ?_ ?_
  · intro Ω hΩ
    simp only [pointedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hΩ
    rw [Finset.mem_powersetCard]
    refine ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
    rw [Finset.card_erase_of_mem hΩ.1, hΩ.2]
  · intro Ω₁ hΩ₁ Ω₂ hΩ₂ hEq
    simp only [pointedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hΩ₁ hΩ₂
    rw [← Finset.insert_erase hΩ₁.1, ← Finset.insert_erase hΩ₂.1, hEq]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hx₀ : x₀ ∉ S := fun hx ↦ (Finset.mem_erase.mp (hS.1 hx)).1 rfl
    refine ⟨insert x₀ S, ?_, Finset.erase_insert hx₀⟩
    simp only [pointedSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_insert_self x₀ S, by rw [Finset.card_insert_of_notMem hx₀, hS.2]; omega⟩
end OrbitHelpers

/-- Wohlfahrt's orbit-decomposition convolution identity in terms of transitive permutation counts:
for a finitely generated group `G` and `n ≠ 0`,
`permHomCount G n = ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * transitivePermHomCount G k *
permHomCount G (n - k)`. -/
theorem permHomCount_eq_sum_choose_mul_transitivePermHomCount (G : Type*) [Group G] [Group.FG G]
    {n : ℕ} (hn : n ≠ 0) : permHomCount G n = ∑ k ∈ Finset.Icc 1 n,
      (n - 1).choose (k - 1) * transitivePermHomCount G k * permHomCount G (n - k) := by
  classical
  have : Finite (G →* Equiv.Perm (Fin n)) := finite_permHom G n
  let _ : Fintype (G →* Equiv.Perm (Fin n)) := Fintype.ofFinite _
  rw [permHomCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (G →* Equiv.Perm (Fin n))),
      baseOrbit hn φ ∈ (Finset.Icc 1 n).biUnion (pointedSubsets n hn) := fun φ _ ↦ by
    rw [Finset.mem_biUnion]
    refine ⟨(baseOrbit hn φ).card, Finset.mem_Icc.mpr
      ⟨Finset.one_le_card.mpr ⟨_, zero_mem_baseOrbit hn φ⟩,
       (baseOrbit hn φ).card_le_univ.trans_eq (Fintype.card_fin n)⟩, ?_⟩
    simp [pointedSubsets, zero_mem_baseOrbit hn φ]
  have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint (pointedSubsets n hn) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun Ω h₁ h₂ ↦ hne (by
      simp only [pointedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact h₁.2.symm.trans h₂.2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfiber : ∀ Ω ∈ pointedSubsets n hn k,
      ({φ ∈ (Finset.univ : Finset (G →* Equiv.Perm (Fin n))) | baseOrbit hn φ = Ω}).card =
        transitivePermHomCount G k * permHomCount G (n - k) := fun Ω hΩ ↦ by
    simp only [pointedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hΩ
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_orbitFiber_eq hn hΩ.1 hΩ.2
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    card_pointedSubsets hn (Finset.mem_Icc.mp hk).1, mul_assoc]

/-- Wohlfahrt's convolution formula expressing `permHomCount G n` recursively in terms of
`subgroupGrowth G k` for a finitely generated group `G` and `n ≠ 0`. -/
theorem permHomCount_eq_sum_choose_factorial_mul_subgroupGrowth (G : Type*) [Group G] [Group.FG G]
    {n : ℕ} (hn : n ≠ 0) : permHomCount G n = ∑ k ∈ Finset.Icc 1 n,
      (n - 1).choose (k - 1) * (k - 1).factorial * subgroupGrowth G k * permHomCount G (n - k) := by
  rw [permHomCount_eq_sum_choose_mul_transitivePermHomCount G hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [transitivePermHomCount_eq_factorial_pred_mul_subgroupGrowth G k]; ring

/-- Normalized rational Wohlfahrt identity for a finitely generated group `G` and `n ≠ 0`:
`h_n(G) / (n - 1)! = ∑_{k=1}^n a_k(G) * (h_{n - k}(G) / (n - k)!)`. -/
theorem permHomCount_div_factorial_pred_eq_sum (G : Type*) [Group G] [Group.FG G] {n : ℕ}
    (hn : n ≠ 0) : (permHomCount G n : ℚ) / ((n - 1).factorial : ℚ) = ∑ k ∈ Finset.Icc 1 n,
      (subgroupGrowth G k : ℚ) * ((permHomCount G (n - k) : ℚ) / ((n - k).factorial : ℚ)) := by
  have hfn0 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hfn0, permHomCount_eq_sum_choose_factorial_mul_subgroupGrowth G hn,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hsub : n - 1 - (k - 1) = n - k := by omega
  have hchoose : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial =
      (n - 1).factorial := by rw [← hsub]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hchooseQ : (((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ)) *
      ((n - k).factorial : ℚ) = ((n - 1).factorial : ℚ) := by exact_mod_cast hchoose
  have hfk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  calc
    ((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) * (subgroupGrowth G k : ℚ) *
        (permHomCount G (n - k) : ℚ)
      = (subgroupGrowth G k : ℚ) * (permHomCount G (n - k) : ℚ) *
          ((((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ)) *
            ((n - k).factorial : ℚ)) / ((n - k).factorial : ℚ) := by field_simp [hfk0]
    _ = (subgroupGrowth G k : ℚ) *
          ((permHomCount G (n - k) : ℚ) / ((n - k).factorial : ℚ)) *
          ((n - 1).factorial : ℚ) := by rw [hchooseQ]; ring

/-- For every group `G`, the exponential permutation generating series `permHomExpSeries G` has
constant coefficient `1` and is therefore a unit in `PowerSeries ℚ`. -/
theorem isUnit_permHomExpSeries (G : Type*) [Group G] : IsUnit (permHomExpSeries G) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_permHomExpSeries]; exact isUnit_one

/-- Dey's formal power-series differential equation for a finitely generated group `G`:
`d/dX (permHomExpSeries G) = subgroupGrowthShiftSeries G * permHomExpSeries G`. -/
theorem derivative_permHomExpSeries (G : Type*) [Group G] [Group.FG G] :
    PowerSeries.derivative (permHomExpSeries G) =
      subgroupGrowthShiftSeries G * permHomExpSeries G := by
  ext m
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hLHS : PowerSeries.coeff m (PowerSeries.derivative (permHomExpSeries G)) =
      (permHomCount G (m + 1) : ℚ) / (m.factorial : ℚ) := by
    rw [PowerSeries.coeff_derivative, coeff_permHomExpSeries, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
  rw [hLHS, show (m.factorial : ℚ) = ((m + 1 - 1).factorial : ℚ) from rfl,
    permHomCount_div_factorial_pred_eq_sum G (Nat.succ_ne_zero m), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_subgroupGrowthShiftSeries, coeff_permHomExpSeries]
  refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro j _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    rw [show k - 1 + 1 = k by omega, show m - (k - 1) = m + 1 - k by omega]

/-- Logarithmic-derivative formula for the shifted subgroup growth series of a finitely generated
group `G`: `subgroupGrowthShiftSeries G = (permHomExpSeries G)⁻¹ * d/dX (permHomExpSeries G)`. -/
theorem subgroupGrowthShiftSeries_eq_inv_mul_derivative (G : Type*) [Group G] [Group.FG G] :
    subgroupGrowthShiftSeries G =
      (permHomExpSeries G)⁻¹ * PowerSeries.derivative (permHomExpSeries G) := by
  have hc : PowerSeries.constantCoeff (permHomExpSeries G) ≠ 0 := by
    rw [constantCoeff_permHomExpSeries]; exact one_ne_zero
  rw [derivative_permHomExpSeries, mul_comm (subgroupGrowthShiftSeries G), ← mul_assoc,
    PowerSeries.inv_mul_cancel _ hc, one_mul]
end WohlfahrtFormula

/-! ### Marshall Hall's Free-Group Recurrence and Two-Sided Factorial Bounds -/

section FreeGroupGrowth
/-- For a free group on a finite basis `B`, `permHomCount (FreeGroup B) n = (n!) ^ |B|`. -/
theorem permHomCount_freeGroup (B : Type*) [Fintype B] (n : ℕ) :
    permHomCount (FreeGroup B) n = (n.factorial) ^ Fintype.card B := by
  rw [permHomCount_def, Nat.card_congr FreeGroup.lift.symm, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- For the rank-`r` free group `FreeGroup (Fin r)`,
`permHomCount (FreeGroup (Fin r)) n = (n!) ^ r`. -/
@[simp] theorem permHomCount_freeGroup_fin (r n : ℕ) :
    permHomCount (FreeGroup (Fin r)) n = (n.factorial) ^ r := by
  rw [permHomCount_freeGroup, Fintype.card_fin]

/-- Marshall Hall's convolution sum for `FreeGroup (Fin r)` (`1 ≤ r`, `n ≠ 0`):
`∑_{k=1}^n ((n - k)!)^{r - 1} * a_k(F_r) = n * (n!)^{r - 1}`. -/
theorem sum_factorial_pow_mul_subgroupGrowth_freeGroup {r n : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, ((n - k).factorial) ^ (r - 1) * subgroupGrowth (FreeGroup (Fin r)) k =
      n * (n.factorial) ^ (r - 1) := by
  have hW := permHomCount_eq_sum_choose_factorial_mul_subgroupGrowth (FreeGroup (Fin r)) hn
  simp only [permHomCount_freeGroup_fin] at hW
  have hLHS : (n.factorial) ^ r = (n - 1).factorial * (n * (n.factorial) ^ (r - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    nth_rw 1 [← Nat.mul_factorial_pred hn]; ring
  have hRHS : ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * (k - 1).factorial *
      subgroupGrowth (FreeGroup (Fin r)) k * ((n - k).factorial) ^ r = (n - 1).factorial *
        ∑ k ∈ Finset.Icc 1 n,
          ((n - k).factorial) ^ (r - 1) * subgroupGrowth (FreeGroup (Fin r)) k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hsub : n - 1 - (k - 1) = n - k := by omega
    have hchoose : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial =
        (n - 1).factorial := by rw [← hsub]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hpow : ((n - k).factorial) ^ r = (n - k).factorial * ((n - k).factorial) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    rw [hpow]
    calc (n - 1).choose (k - 1) * (k - 1).factorial * subgroupGrowth (FreeGroup (Fin r)) k *
        ((n - k).factorial * ((n - k).factorial) ^ (r - 1))
      _ = ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) *
          (((n - k).factorial) ^ (r - 1) * subgroupGrowth (FreeGroup (Fin r)) k) := by ring
      _ = (n - 1).factorial *
          (((n - k).factorial) ^ (r - 1) * subgroupGrowth (FreeGroup (Fin r)) k) := by rw [hchoose]
  rw [hLHS, hRHS] at hW
  exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - 1)) hW).symm

/-- Marshall Hall's explicit recurrence for the index-`n` subgroup count of `FreeGroup (Fin r)`
(`1 ≤ r`, `n ≠ 0`). -/
theorem subgroupGrowth_freeGroup_eq_sub_sum {r n : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) :
    subgroupGrowth (FreeGroup (Fin r)) n = n * (n.factorial) ^ (r - 1) -
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - k).factorial) ^ (r - 1) * subgroupGrowth (FreeGroup (Fin r)) k := by
  have hsum := sum_factorial_pow_mul_subgroupGrowth_freeGroup hr hn
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotMem, Nat.sub_self, Nat.factorial_zero, one_pow, one_mul] at hsum
  exact eq_tsub_of_add_eq hsum

/-- Upper bound `a_n(F_r) ≤ n * (n!)^{r - 1}` for `FreeGroup (Fin r)` (`1 ≤ r`, `n ≠ 0`). -/
theorem subgroupGrowth_freeGroup_le_mul_factorial_pow_pred {r n : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) :
    subgroupGrowth (FreeGroup (Fin r)) n ≤ n * (n.factorial) ^ (r - 1) := by
  rw [subgroupGrowth_freeGroup_eq_sub_sum hr hn]; exact Nat.sub_le _ _

private lemma multiplicative_int_hom_ext {H : Type*} [Group H] {f₁ f₂ : Multiplicative ℤ →* H}
    (h : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) : f₁ = f₂ :=
  (zpowersHom H).symm.injective (by simpa [zpowersHom] using h)

/-- Lower factorial bound `(n!)^{r - 1} ≤ a_n(F_r)` for `FreeGroup (Fin r)` (`1 ≤ r`, `n ≠ 0`). -/
theorem factorial_pow_pred_le_subgroupGrowth_freeGroup {r n : ℕ} (hr : 1 ≤ r) (hn : n ≠ 0) :
    (n.factorial) ^ (r - 1) ≤ subgroupGrowth (FreeGroup (Fin r)) n := by
  let i₀ : Fin r := ⟨0, hr⟩
  let ι : Multiplicative ℤ →* FreeGroup (Fin r) := zpowersHom (FreeGroup (Fin r)) (FreeGroup.of i₀)
  have hι1 : ι (Multiplicative.ofAdd 1) = FreeGroup.of i₀ := by simp [ι, zpowersHom]
  let liftPair : ↥(transitivePermHoms (Multiplicative ℤ) n) ×
      ({i : Fin r // i ≠ i₀} → Equiv.Perm (Fin n)) → (FreeGroup (Fin r) →* Equiv.Perm (Fin n)) :=
    fun p ↦ FreeGroup.lift fun i ↦
      if hi : i = i₀ then p.1.val (Multiplicative.ofAdd 1) else p.2 ⟨i, hi⟩
  have hcomp : ∀ p, (liftPair p).comp ι = p.1.val := fun p ↦
    multiplicative_int_hom_ext (by simp [liftPair, hι1])
  let Φ : ↥(transitivePermHoms (Multiplicative ℤ) n) ×
      ({i : Fin r // i ≠ i₀} → Equiv.Perm (Fin n)) →
      ↥(transitivePermHoms (FreeGroup (Fin r)) n) :=
    fun p ↦ ⟨liftPair p, by
      rw [mem_transitivePermHoms_iff]
      refine MonoidHom.isTransitivePerm_iff.mpr ⟨(mem_transitivePermHoms_iff.mp
          p.1.property).nonempty,
        fun x y ↦ ?_⟩
      obtain ⟨z, hz⟩ := (mem_transitivePermHoms_iff.mp p.1.property).exists_apply_eq x y
      exact ⟨ι z, by simpa [← hcomp p] using hz⟩⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨ψ₁, f₁⟩ ⟨ψ₂, f₂⟩ hEq
    have hL : liftPair (ψ₁, f₁) = liftPair (ψ₂, f₂) := congrArg Subtype.val hEq
    have hψ : ψ₁ = ψ₂ := Subtype.ext (by rw [← hcomp (ψ₁, f₁), ← hcomp (ψ₂, f₂), hL])
    have hf : f₁ = f₂ := funext fun j ↦ by
      simpa [liftPair, j.property] using DFunLike.congr_fun hL (FreeGroup.of j.val)
    exact Prod.ext hψ hf
  have : Finite (FreeGroup (Fin r) →* Equiv.Perm (Fin n)) := finite_permHom (FreeGroup (Fin r)) n
  have hcard_compl : Nat.card ({i : Fin r // i ≠ i₀} → Equiv.Perm (Fin n)) =
      (n.factorial) ^ (r - 1) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      Nat.card_eq_fintype_card]
    have : Unique {i : Fin r // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun y ↦ Subtype.ext y.property⟩
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_Z : Nat.card ↥(transitivePermHoms (Multiplicative ℤ) n) = (n - 1).factorial := by
    rw [← transitivePermHomCount_of_ne_zero hn,
      transitivePermHomCount_eq_factorial_pred_mul_subgroupGrowth,
      subgroupGrowth_multiplicative_int hn, mul_one]
  have hle : (n - 1).factorial * (n.factorial) ^ (r - 1) ≤
      (n - 1).factorial * subgroupGrowth (FreeGroup (Fin r)) n := by
    calc (n - 1).factorial * (n.factorial) ^ (r - 1)
      _ = Nat.card (↥(transitivePermHoms (Multiplicative ℤ) n) ×
          ({i : Fin r // i ≠ i₀} → Equiv.Perm (Fin n))) := by
        rw [Nat.card_prod, hcard_Z, hcard_compl]
      _ ≤ Nat.card ↥(transitivePermHoms (FreeGroup (Fin r)) n) := Nat.card_le_card_of_injective Φ hΦ
      _ = (n - 1).factorial * subgroupGrowth (FreeGroup (Fin r)) n := by
        rw [← transitivePermHomCount_of_ne_zero hn,
          transitivePermHomCount_eq_factorial_pred_mul_subgroupGrowth]
  exact Nat.le_of_mul_le_mul_left hle (Nat.factorial_pos (n - 1))

private lemma subgroupGrowth_freeGroup_fintype_eq (B : Type*) [Fintype B] (k : ℕ) :
    subgroupGrowth (FreeGroup B) k = subgroupGrowth (FreeGroup (Fin (Fintype.card B))) k := by
  classical exact subgroupGrowth_congr (FreeGroup.freeGroupCongr (Fintype.equivFin B)) k

/-- Marshall Hall's convolution sum for a free group on an arbitrary finite basis `B`
(`1 ≤ Fintype.card B`, `n ≠ 0`). -/
theorem sum_factorial_pow_mul_subgroupGrowth_freeGroup_fintype {B : Type*} [Fintype B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hn : n ≠ 0) : ∑ k ∈ Finset.Icc 1 n,
      ((n - k).factorial) ^ (Fintype.card B - 1) * subgroupGrowth (FreeGroup B) k =
      n * (n.factorial) ^ (Fintype.card B - 1) := by
  simp_rw [subgroupGrowth_freeGroup_fintype_eq B]
  exact sum_factorial_pow_mul_subgroupGrowth_freeGroup hB hn

/-- Marshall Hall's subgroup growth recurrence for a free group on an arbitrary finite basis `B`
(`1 ≤ Fintype.card B`, `n ≠ 0`). -/
theorem subgroupGrowth_freeGroup_fintype_eq_sub_sum {B : Type*} [Fintype B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hn : n ≠ 0) :
    subgroupGrowth (FreeGroup B) n = n * (n.factorial) ^ (Fintype.card B - 1) -
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((n - k).factorial) ^ (Fintype.card B - 1) * subgroupGrowth (FreeGroup B) k := by
  simp_rw [subgroupGrowth_freeGroup_fintype_eq B]; exact subgroupGrowth_freeGroup_eq_sub_sum hB hn

/-- Lower factorial bound `(n!)^{|B| - 1} ≤ a_n(FreeGroup B)` (`1 ≤ Fintype.card B`, `n ≠ 0`). -/
theorem factorial_pow_pred_le_subgroupGrowth_freeGroup_fintype {B : Type*} [Fintype B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hn : n ≠ 0) :
    (n.factorial) ^ (Fintype.card B - 1) ≤ subgroupGrowth (FreeGroup B) n := by
  rw [subgroupGrowth_freeGroup_fintype_eq B]
  exact factorial_pow_pred_le_subgroupGrowth_freeGroup hB hn

/-- Upper factorial bound `a_n(FreeGroup B) ≤ n * (n!)^{|B| - 1}` (`1 ≤ |B|`, `n ≠ 0`). -/
theorem subgroupGrowth_freeGroup_fintype_le_mul_factorial_pow_pred {B : Type*} [Fintype B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hn : n ≠ 0) :
    subgroupGrowth (FreeGroup B) n ≤ n * (n.factorial) ^ (Fintype.card B - 1) := by
  rw [subgroupGrowth_freeGroup_fintype_eq B]
  exact subgroupGrowth_freeGroup_le_mul_factorial_pow_pred hB hn

/-- On the rank-`2` free group `FreeGroup (Fin 2)`, `a_1(F_2) = 1`. -/
theorem subgroupGrowth_freeGroup_two_one : subgroupGrowth (FreeGroup (Fin 2)) 1 = 1 :=
  subgroupGrowth_one

/-- On the rank-`2` free group `FreeGroup (Fin 2)`, `a_2(F_2) = 3`. -/
@[simp, grind =] theorem subgroupGrowth_freeGroup_two_two :
    subgroupGrowth (FreeGroup (Fin 2)) 2 = 3 := by
  rw [subgroupGrowth_freeGroup_eq_sub_sum (by decide : 1 ≤ 2) (by decide : 2 ≠ 0)]
  simp [Nat.factorial]

/-- On the rank-`2` free group `FreeGroup (Fin 2)`, `a_3(F_2) = 13`. -/
@[simp, grind =] theorem subgroupGrowth_freeGroup_two_three :
    subgroupGrowth (FreeGroup (Fin 2)) 3 = 13 := by
  rw [subgroupGrowth_freeGroup_eq_sub_sum (by decide : 1 ≤ 2) (by decide : 3 ≠ 0)]
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide]; simp [Nat.factorial]

/-- On the rank-`2` free group `FreeGroup (Fin 2)`, `a_4(F_2) = 71`. -/
@[simp, grind =] theorem subgroupGrowth_freeGroup_two_four :
    subgroupGrowth (FreeGroup (Fin 2)) 4 = 71 := by
  rw [subgroupGrowth_freeGroup_eq_sub_sum (by decide : 1 ≤ 2) (by decide : 4 ≠ 0)]
  rw [show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide]; simp [Nat.factorial]
end FreeGroupGrowth
end Group

end
