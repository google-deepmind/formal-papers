module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions

import PaperLib.Combinatorics.PointPlaneIncidence.RudnevProof

/-!
# Projective Point–Hyperplane Incidences, Collinearity Multiplicity, and Rudnev Partitioning

This module develops combinatorial point–hyperplane incidence geometry in projective spaces over
arbitrary fields and division rings, together with the predicate hierarchy, quantitative
partitioning reductions, and canonical `megatheorem` for Rudnev's three-dimensional point–plane
incidence theorem:

1. **Point–hyperplane incidence degree and total incidences (`Projectivization.incidentDegree`,
   `Projectivization.hyperplaneIncidences`)**: defined without `[DecidableEq]` via `Set.ncard` and
   `Projectivization.orthogonal`, with `Finset.filter` characterizations under decidability,
   projective duality (`Projectivization.hyperplaneIncidences_comm`), fiber double counting
   (`Projectivization.sum_incidentDegree_left`, `Projectivization.sum_incidentDegree_right`),
   disjoint-union additivity, union subadditivity, and witnesses on `ℙ ℚ (Fin 2 → ℚ)`.
2. **Collinearity multiplicity (`Projectivization.maxCollinear`)**: maximum cardinality of a
   collinear subset `L ⊆ P` in `ℙ K V` over a division ring `K`, guarded against `sSup` junk values
   via nonemptiness and `#P` upper bounds, with attainment
   (`Projectivization.exists_subset_isCollinear_card_eq`), full-collinearity characterization
   (`Projectivization.maxCollinear_eq_card_iff`), linear-equivalence invariance
   (`Projectivization.maxCollinear_map_linearEquiv`), and witnesses on `ℙ ℚ (Fin 3 → ℚ)`.
3. **Rudnev point–plane predicates and partitioning (`Projectivization.PointPlaneBound`,
   `Projectivization.RudnevPointPlaneBound`, `Projectivization.RudnevUniformPointPlaneBound`,
   `Projectivization.RudnevPointPlaneMegatheorem`, `Projectivization.rudnevPartitionConst`)**:
   global and characteristic-cutoff (`#P ≤ p ^ 2`) bounds on `ℙ F (Fin 4 → F)`, dual-pencil
   sharpness and `1 / 2 ≤ C_rud` lower bounds, symmetric `min (#P) (#Q) ≤ p ^ 2` partitioning,
   and `#P ≤ C₀ * p ^ 2` partitioning with scaling constant `2 * C_rud * (C₀ + 1)`.
4. **Canonical Rudnev megatheorem and consequences
   (`Projectivization.rudnev_point_plane_incidence`,
   `Projectivization.exists_uniform_pointPlaneBound_charZero`,
   `Projectivization.exists_pointPlaneBound_of_charZero`,
   `Projectivization.rudnevPointPlaneMegatheorem`,
   `Projectivization.exists_rudnevPointPlaneBound_of_charP`,
   `Projectivization.exists_const_hyperplaneIncidences_le_of_charZero`,
   `Projectivization.exists_const_hyperplaneIncidences_le_of_card_le_mul_sq`)**: canonical
   `megatheorem` declaration of Rudnev's 2018 3D point–plane incidence theorem together with
   `@[megatheorem_corollary]` consequences for characteristic zero, `#P ≤ p ^ 2` cutoff upgrade,
   and unrestricted-ratio / `#P ≤ C₀ * p ^ 2` partitioning.

## Main declarations

- `Projectivization.incidentDegree`, `Projectivization.incidentDegree_eq_card_filter`,
  `Projectivization.incidentDegree_le_card`, `Projectivization.incidentDegree_mono`,
  `Projectivization.incidentDegree_disjUnion`.
- `Projectivization.hyperplaneIncidences`, `Projectivization.hyperplaneIncidences_eq_card_filter`,
  `Projectivization.hyperplaneIncidences_comm`, `Projectivization.sum_incidentDegree_left`,
  `Projectivization.sum_incidentDegree_right`, `Projectivization.hyperplaneIncidences_mono`,
  `Projectivization.hyperplaneIncidences_le_card_mul_card`,
  `Projectivization.hyperplaneIncidences_disjUnion_left`,
  `Projectivization.hyperplaneIncidences_disjUnion_right`,
  `Projectivization.hyperplaneIncidences_union_left_le`,
  `Projectivization.hyperplaneIncidences_union_right_le`.
- `Projectivization.IsCollinear.image_map`, `Projectivization.maxCollinear`,
  `Projectivization.maxCollinear_le_iff`, `Projectivization.card_le_maxCollinear`,
  `Projectivization.exists_subset_isCollinear_card_eq`, `Projectivization.maxCollinear_pair`,
  `Projectivization.one_le_maxCollinear`, `Projectivization.two_le_maxCollinear`,
  `Projectivization.maxCollinear_le_card`, `Projectivization.maxCollinear_eq_card_iff`,
  `Projectivization.maxCollinear_mono`, `Projectivization.maxCollinear_map_linearEquiv`.
- `Projectivization.PointPlaneBound`, `Projectivization.RudnevPointPlaneBound`,
  `Projectivization.RudnevUniformPointPlaneBound`,
  `Projectivization.RudnevPointPlaneMegatheorem`,
  `Projectivization.RudnevPointPlaneBound.one_half_le`,
  `Projectivization.PointPlaneBound.one_half_le`,
  `Projectivization.rudnevPointPlaneBound_max_one`,
  `Projectivization.pointPlaneBound_of_finite`,
  `Projectivization.hyperplaneIncidences_dual_lines_eq_maxCollinear_mul_card`.
- `Projectivization.hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_min_card_le`,
  `Projectivization.rudnevPartitionConst`,
  `Projectivization.hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq`.
- `Projectivization.rudnev_point_plane_incidence`,
  `Projectivization.exists_uniform_pointPlaneBound_charZero`,
  `Projectivization.exists_pointPlaneBound_of_charZero`,
  `Projectivization.rudnevPointPlaneMegatheorem`,
  `Projectivization.exists_rudnevPointPlaneBound_of_charP`,
  `Projectivization.exists_const_hyperplaneIncidences_le_of_charZero`,
  `Projectivization.exists_const_hyperplaneIncidences_le_of_card_le_mul_sq`.
-/

@[expose] public section

open Finset

namespace Projectivization

open scoped LinearAlgebra.Projectivization

private lemma stdBasis_ne_zero {F : Type*} [Field F] {n : ℕ} (i : Fin n) :
    (Pi.single i 1 : Fin n → F) ≠ 0 := fun h ↦
  (one_ne_zero (α := F)) (by simpa using congr_fun h i)

private lemma mk_stdBasis_ne {F : Type*} [Field F] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    mk F (Pi.single i 1 : Fin n → F) (stdBasis_ne_zero i) ≠
      mk F (Pi.single j 1 : Fin n → F) (stdBasis_ne_zero j) := by
  rw [ne_eq, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  exact (one_ne_zero (α := F)) (by simpa [hij] using (congr_fun ha i).symm)

/-! ### Point–hyperplane incidence degree and total incidences -/

section HyperplaneIncidences

variable {F m : Type*} [Field F] [Fintype m]

/-- The point–hyperplane incidence degree of `p : ℙ F (m → F)` relative to a finite family
`Q : Finset (ℙ F (m → F))` of projective hyperplanes represented in dual homogeneous coordinates
via `Projectivization.orthogonal`. -/
noncomputable def incidentDegree (Q : Finset (ℙ F (m → F))) (p : ℙ F (m → F)) : ℕ :=
  {q : ℙ F (m → F) | q ∈ Q ∧ p.orthogonal q}.ncard

/-- Definitional unfolding of `Projectivization.incidentDegree`. -/
lemma incidentDegree_def (Q : Finset (ℙ F (m → F))) (p : ℙ F (m → F)) :
    incidentDegree Q p = {q : ℙ F (m → F) | q ∈ Q ∧ p.orthogonal q}.ncard := rfl

/-- Under decidability of `p.orthogonal`, `incidentDegree Q p` equals the cardinality of the
filtered subset `{q ∈ Q | p.orthogonal q}`. -/
lemma incidentDegree_eq_card_filter (Q : Finset (ℙ F (m → F))) (p : ℙ F (m → F))
    [DecidablePred fun q : ℙ F (m → F) ↦ p.orthogonal q] :
    incidentDegree Q p = #{q ∈ Q | p.orthogonal q} := by
  have hset : {q : ℙ F (m → F) | q ∈ Q ∧ p.orthogonal q} =
      ↑({q ∈ Q | p.orthogonal q} : Finset (ℙ F (m → F))) := by ext q; simp
  rw [incidentDegree_def, hset, Set.ncard_coe_finset]

/-- The incidence degree of any point `p` in the empty hyperplane family is `0`. -/
@[simp, grind =]
lemma incidentDegree_empty (p : ℙ F (m → F)) :
    incidentDegree (∅ : Finset (ℙ F (m → F))) p = 0 := by
  classical rw [incidentDegree_eq_card_filter]; simp

/-- If `p` is orthogonal to `q`, then `incidentDegree {q} p = 1`. -/
@[simp, grind =]
lemma incidentDegree_singleton_of_orthogonal {p q : ℙ F (m → F)} (h : p.orthogonal q) :
    incidentDegree {q} p = 1 := by
  classical
  rw [incidentDegree_eq_card_filter, Finset.filter_singleton, ite_eq_left h, card_singleton]

/-- If `p` is not orthogonal to `q`, then `incidentDegree {q} p = 0`. -/
@[simp, grind =]
lemma incidentDegree_singleton_of_not_orthogonal {p q : ℙ F (m → F)} (h : ¬ p.orthogonal q) :
    incidentDegree {q} p = 0 := by
  classical
  rw [incidentDegree_eq_card_filter, Finset.filter_singleton, ite_eq_right h, card_empty]

/-- The incidence degree of `p` in `Q` is bounded above by `#Q`. -/
lemma incidentDegree_le_card (Q : Finset (ℙ F (m → F))) (p : ℙ F (m → F)) :
    incidentDegree Q p ≤ #Q := by
  classical rw [incidentDegree_eq_card_filter]; exact Finset.card_filter_le Q _

/-- `incidentDegree` is monotone under inclusion of the hyperplane family `Q`. -/
@[gcongr]
lemma incidentDegree_mono {Q₁ Q₂ : Finset (ℙ F (m → F))} {p : ℙ F (m → F)} (hQ : Q₁ ⊆ Q₂) :
    incidentDegree Q₁ p ≤ incidentDegree Q₂ p := by
  classical
  rw [incidentDegree_eq_card_filter, incidentDegree_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hQ)

/-- Incidence degree is additive across disjoint unions of hyperplane families. -/
lemma incidentDegree_disjUnion {Q₁ Q₂ : Finset (ℙ F (m → F))} (hQ : Disjoint Q₁ Q₂)
    (p : ℙ F (m → F)) :
    incidentDegree (Q₁.disjUnion Q₂ hQ) p = incidentDegree Q₁ p + incidentDegree Q₂ p := by
  classical simp only [incidentDegree_eq_card_filter, Finset.filter_disjUnion, card_disjUnion]

/-- The total number of point–hyperplane incidences `|{(p, q) ∈ P × Q : p.orthogonal q}|` between
finite projective families `P, Q : Finset (ℙ F (m → F))`. -/
noncomputable def hyperplaneIncidences (P Q : Finset (ℙ F (m → F))) : ℕ :=
  {x : ℙ F (m → F) × ℙ F (m → F) | x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.orthogonal x.2}.ncard

/-- Definitional unfolding of `Projectivization.hyperplaneIncidences`. -/
lemma hyperplaneIncidences_def (P Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences P Q =
      {x : ℙ F (m → F) × ℙ F (m → F) | x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.orthogonal x.2}.ncard := rfl

/-- Under decidability of orthogonality on pairs, `hyperplaneIncidences P Q` equals the cardinality
of the filtered Cartesian product `{x ∈ P ×ˢ Q | x.1.orthogonal x.2}`. -/
lemma hyperplaneIncidences_eq_card_filter (P Q : Finset (ℙ F (m → F)))
    [DecidablePred fun x : ℙ F (m → F) × ℙ F (m → F) ↦ x.1.orthogonal x.2] :
    hyperplaneIncidences P Q = #{x ∈ P ×ˢ Q | x.1.orthogonal x.2} := by
  have hset : {x : ℙ F (m → F) × ℙ F (m → F) | x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.orthogonal x.2} =
      ↑({x ∈ P ×ˢ Q | x.1.orthogonal x.2} : Finset (ℙ F (m → F) × ℙ F (m → F))) := by
    ext ⟨p, q⟩; simp [and_assoc]
  rw [hyperplaneIncidences_def, hset, Set.ncard_coe_finset]

/-- The empty point family has `0` point–hyperplane incidences with any hyperplane family `Q`. -/
@[simp, grind =]
lemma hyperplaneIncidences_empty_left (Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences ∅ Q = 0 := by
  classical rw [hyperplaneIncidences_eq_card_filter]; simp

/-- Any point family `P` has `0` point–hyperplane incidences with the empty hyperplane family. -/
@[simp, grind =]
lemma hyperplaneIncidences_empty_right (P : Finset (ℙ F (m → F))) :
    hyperplaneIncidences P ∅ = 0 := by
  classical rw [hyperplaneIncidences_eq_card_filter]; simp

/-- Projective point–hyperplane duality: `I(P, Q) = I(Q, P)` by symmetry of the dot product. -/
theorem hyperplaneIncidences_comm (P Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences P Q = hyperplaneIncidences Q P := by
  classical
  rw [hyperplaneIncidences_eq_card_filter, hyperplaneIncidences_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ x.swap) (fun ⟨p, q⟩ hx ↦ ?_)
    (fun ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h ↦ ?_) (fun ⟨q, p⟩ hx ↦ ⟨(p, q), ?_, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, orthogonal_comm.mp hx.2⟩
  · rwa [Prod.swap_inj] at h
  · simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, orthogonal_comm.mp hx.2⟩

/-- Double counting incidences by point fibers: `∑ p ∈ P, incidentDegree Q p = I(P, Q)`. -/
theorem sum_incidentDegree_left (P Q : Finset (ℙ F (m → F))) :
    ∑ p ∈ P, incidentDegree Q p = hyperplaneIncidences P Q := by
  classical
  simp_rw [incidentDegree_eq_card_filter, hyperplaneIncidences_eq_card_filter,
    Finset.card_filter, Finset.sum_product]

/-- Double counting incidences by hyperplane fibers: `∑ q ∈ Q, incidentDegree P q = I(P, Q)`. -/
theorem sum_incidentDegree_right (P Q : Finset (ℙ F (m → F))) :
    ∑ q ∈ Q, incidentDegree P q = hyperplaneIncidences P Q := by
  rw [hyperplaneIncidences_comm, sum_incidentDegree_left]

/-- Incidences between a singleton point family `{p}` and `Q` equal `incidentDegree Q p`. -/
lemma hyperplaneIncidences_singleton_left (p : ℙ F (m → F)) (Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences {p} Q = incidentDegree Q p := by
  rw [← sum_incidentDegree_left, Finset.sum_singleton]

/-- Incidences between `P` and a singleton hyperplane family `{q}` equal `incidentDegree P q`. -/
lemma hyperplaneIncidences_singleton_right (P : Finset (ℙ F (m → F))) (q : ℙ F (m → F)) :
    hyperplaneIncidences P {q} = incidentDegree P q := by
  rw [← sum_incidentDegree_right, Finset.sum_singleton]

/-- Incidences between two singleton families coincide with the singleton incidence degree. -/
lemma hyperplaneIncidences_singleton (p q : ℙ F (m → F)) :
    hyperplaneIncidences {p} {q} = incidentDegree {q} p :=
  hyperplaneIncidences_singleton_left p {q}

/-- If `p` is orthogonal to `q`, then `hyperplaneIncidences {p} {q} = 1`. -/
@[simp, grind =]
lemma hyperplaneIncidences_singleton_of_orthogonal {p q : ℙ F (m → F)} (h : p.orthogonal q) :
    hyperplaneIncidences {p} {q} = 1 := by
  rw [hyperplaneIncidences_singleton, incidentDegree_singleton_of_orthogonal h]

/-- If `p` is not orthogonal to `q`, then `hyperplaneIncidences {p} {q} = 0`. -/
@[simp, grind =]
lemma hyperplaneIncidences_singleton_of_not_orthogonal {p q : ℙ F (m → F)}
    (h : ¬ p.orthogonal q) : hyperplaneIncidences {p} {q} = 0 := by
  rw [hyperplaneIncidences_singleton, incidentDegree_singleton_of_not_orthogonal h]

/-- `hyperplaneIncidences` is monotone in both the point and hyperplane families. -/
@[gcongr]
theorem hyperplaneIncidences_mono {P₁ P₂ Q₁ Q₂ : Finset (ℙ F (m → F))}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    hyperplaneIncidences P₁ Q₁ ≤ hyperplaneIncidences P₂ Q₂ := by
  classical
  rw [hyperplaneIncidences_eq_card_filter, hyperplaneIncidences_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hQ))

/-- Trivial Cartesian product bound `I(P, Q) ≤ #P * #Q`. -/
theorem hyperplaneIncidences_le_card_mul_card (P Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences P Q ≤ #P * #Q := by
  classical rw [hyperplaneIncidences_eq_card_filter, ← card_product]; exact card_filter_le _ _

/-- When every point of `P` is orthogonal to every hyperplane of `Q`, all `#P * #Q` pairs are
incident. -/
theorem hyperplaneIncidences_eq_card_mul_card_of_forall_orthogonal
    {P Q : Finset (ℙ F (m → F))} (h : ∀ p ∈ P, ∀ q ∈ Q, p.orthogonal q) :
    hyperplaneIncidences P Q = #P * #Q := by
  classical
  rw [hyperplaneIncidences_eq_card_filter, Finset.filter_true_of_mem, Finset.card_product]
  rintro ⟨p, q⟩ hpq; rw [Finset.mem_product] at hpq; exact h p hpq.1 q hpq.2

/-- Additivity of `hyperplaneIncidences` across a disjoint union in the left argument. -/
theorem hyperplaneIncidences_disjUnion_left {P₁ P₂ : Finset (ℙ F (m → F))}
    (Q : Finset (ℙ F (m → F))) (hP : Disjoint P₁ P₂) :
    hyperplaneIncidences (P₁.disjUnion P₂ hP) Q =
      hyperplaneIncidences P₁ Q + hyperplaneIncidences P₂ Q := by
  rw [← sum_incidentDegree_left, Finset.sum_disjUnion, sum_incidentDegree_left,
    sum_incidentDegree_left]

/-- Additivity of `hyperplaneIncidences` across a disjoint union in the right argument. -/
theorem hyperplaneIncidences_disjUnion_right (P : Finset (ℙ F (m → F)))
    {Q₁ Q₂ : Finset (ℙ F (m → F))} (hQ : Disjoint Q₁ Q₂) :
    hyperplaneIncidences P (Q₁.disjUnion Q₂ hQ) =
      hyperplaneIncidences P Q₁ + hyperplaneIncidences P Q₂ := by
  rw [← sum_incidentDegree_right, Finset.sum_disjUnion, sum_incidentDegree_right,
    sum_incidentDegree_right]

/-- Union subadditivity of `hyperplaneIncidences` in the left argument. -/
theorem hyperplaneIncidences_union_left_le [DecidableEq (ℙ F (m → F))]
    (P₁ P₂ Q : Finset (ℙ F (m → F))) :
    hyperplaneIncidences (P₁ ∪ P₂) Q ≤ hyperplaneIncidences P₁ Q + hyperplaneIncidences P₂ Q := by
  rw [← sum_incidentDegree_left, ← sum_incidentDegree_left, ← sum_incidentDegree_left]
  have h := Finset.sum_union_inter (s₁ := P₁) (s₂ := P₂) (f := fun p ↦ incidentDegree Q p)
  omega

/-- Union subadditivity of `hyperplaneIncidences` in the right argument. -/
theorem hyperplaneIncidences_union_right_le [DecidableEq (ℙ F (m → F))]
    (P Q₁ Q₂ : Finset (ℙ F (m → F))) :
    hyperplaneIncidences P (Q₁ ∪ Q₂) ≤ hyperplaneIncidences P Q₁ + hyperplaneIncidences P Q₂ := by
  rw [hyperplaneIncidences_comm P (Q₁ ∪ Q₂), hyperplaneIncidences_comm P Q₁,
    hyperplaneIncidences_comm P Q₂]
  exact hyperplaneIncidences_union_left_le Q₁ Q₂ P

end HyperplaneIncidences

section IncidenceWitnesses

/-- Positive and negative non-vacuity witnesses for `incidentDegree` on `ℙ ℚ (Fin 2 → ℚ)`: the
standard coordinate points `[1 : 0]` and `[0 : 1]` satisfy `incidentDegree {[0 : 1]} [1 : 0] = 1`
and `incidentDegree {[1 : 0]} [1 : 0] = 0`. -/
theorem exists_incidentDegree_singleton_pos_and_zero_rat :
    ∃ p q₁ q₂ : ℙ ℚ (Fin 2 → ℚ),
      incidentDegree {q₁} p = 1 ∧ incidentDegree {q₂} p = 0 :=
  ⟨mk ℚ _ (stdBasis_ne_zero 0), mk ℚ _ (stdBasis_ne_zero 1), mk ℚ _ (stdBasis_ne_zero 0),
    incidentDegree_singleton_of_orthogonal (by rw [orthogonal_mk]; simp),
    incidentDegree_singleton_of_not_orthogonal (by rw [orthogonal_mk]; simp)⟩

end IncidenceWitnesses

/-! ### Collinearity multiplicity on projective spaces -/

section MaxCollinear

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Collinearity of projective point sets is preserved under the projective map induced by any
injective `K`-linear map `f : V →ₗ[K] W`. -/
theorem IsCollinear.image_map {W : Type*} [AddCommGroup W] [Module K W]
    {S : Set (ℙ K V)} (hS : IsCollinear S) (f : V →ₗ[K] W) (hf : Function.Injective f) :
    IsCollinear (Projectivization.map f hf '' S) := by
  obtain ⟨M, hMfin, hMrank, hSM⟩ := hS
  let e := Submodule.equivMapOfInjective f hf M.submodule
  have : Module.Finite K M.submodule := hMfin
  refine ⟨(M.submodule.map f).projectivization, ?_, ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]; exact Module.Finite.equiv e
  · rw [Subspace.submodule.apply_symm_apply, ← e.finrank_eq]; exact hMrank
  · rintro _ ⟨x, hx, rfl⟩
    induction x using Projectivization.ind with | h v hv =>
    simp only [Projectivization.map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact Submodule.mem_map_of_mem ((Subspace.mem_submodule_iff M hv).mpr (hSM hx))

private lemma collinearCardSet_nonempty (P : Finset (ℙ K V)) :
    {k : ℕ | ∃ L : Finset (ℙ K V), L ⊆ P ∧ IsCollinear (L : Set (ℙ K V)) ∧ #L = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset P, by simp, Finset.card_empty⟩

private lemma collinearCardSet_bddAbove (P : Finset (ℙ K V)) :
    BddAbove {k : ℕ | ∃ L : Finset (ℙ K V), L ⊆ P ∧ IsCollinear (L : Set (ℙ K V)) ∧ #L = k} :=
  ⟨#P, by rintro k ⟨L, hLP, -, rfl⟩; exact Finset.card_le_card hLP⟩

/-- Maximum collinearity multiplicity of a finite point set `P : Finset (ℙ K V)`: the supremum
(attained maximum) of `#L` over all collinear subsets `L ⊆ P`. -/
noncomputable def maxCollinear (P : Finset (ℙ K V)) : ℕ :=
  sSup {k : ℕ | ∃ L : Finset (ℙ K V), L ⊆ P ∧ IsCollinear (L : Set (ℙ K V)) ∧ #L = k}

/-- Definitional unfolding of `Projectivization.maxCollinear`. -/
lemma maxCollinear_def (P : Finset (ℙ K V)) :
    maxCollinear P =
      sSup {k : ℕ | ∃ L : Finset (ℙ K V), L ⊆ P ∧ IsCollinear (L : Set (ℙ K V)) ∧ #L = k} := rfl

/-- `maxCollinear P ≤ k` holds if and only if every collinear subset `L ⊆ P` has `#L ≤ k`. -/
theorem maxCollinear_le_iff {P : Finset (ℙ K V)} {k : ℕ} :
    maxCollinear P ≤ k ↔ ∀ L : Finset (ℙ K V), L ⊆ P → IsCollinear (L : Set (ℙ K V)) → #L ≤ k := by
  rw [maxCollinear_def, csSup_le_iff (collinearCardSet_bddAbove P) (collinearCardSet_nonempty P)]
  refine ⟨fun h L hLP hL ↦ h #L ⟨L, hLP, hL, rfl⟩, ?_⟩
  rintro h _ ⟨L, hLP, hL, rfl⟩; exact h L hLP hL

/-- Every collinear subset `L ⊆ P` has cardinality at most `maxCollinear P`. -/
theorem card_le_maxCollinear {P L : Finset (ℙ K V)} (hLP : L ⊆ P)
    (hL : IsCollinear (L : Set (ℙ K V))) : #L ≤ maxCollinear P :=
  le_csSup (collinearCardSet_bddAbove P) ⟨L, hLP, hL, rfl⟩

/-- The supremum defining `maxCollinear P` is attained by a collinear subset `L ⊆ P`. -/
theorem exists_subset_isCollinear_card_eq (P : Finset (ℙ K V)) :
    ∃ L ⊆ P, IsCollinear (L : Set (ℙ K V)) ∧ #L = maxCollinear P :=
  Nat.sSup_mem (collinearCardSet_nonempty P) (collinearCardSet_bddAbove P)

/-- `maxCollinear P` never exceeds `#P`. -/
theorem maxCollinear_le_card (P : Finset (ℙ K V)) : maxCollinear P ≤ #P :=
  maxCollinear_le_iff.mpr fun _ hLP _ ↦ Finset.card_le_card hLP

/-- `maxCollinear P = #P` holds if and only if the entire point set `P` is collinear. -/
theorem maxCollinear_eq_card_iff {P : Finset (ℙ K V)} :
    maxCollinear P = #P ↔ IsCollinear (P : Set (ℙ K V)) := by
  refine ⟨fun h ↦ ?_, fun hP ↦ le_antisymm (maxCollinear_le_card P)
    (card_le_maxCollinear Subset.rfl hP)⟩
  obtain ⟨L, hLP, hLcol, hLcard⟩ := exists_subset_isCollinear_card_eq P
  obtain rfl : L = P := Finset.eq_of_subset_of_card_le hLP (hLcard.trans h).ge
  exact hLcol

/-- The empty point set has projective collinearity multiplicity `0`. -/
@[simp, grind =]
theorem maxCollinear_empty : maxCollinear (∅ : Finset (ℙ K V)) = 0 := by
  simpa using nonpos_iff_eq_zero.mp (maxCollinear_le_card (∅ : Finset (ℙ K V)))

/-- A singleton point set has projective collinearity multiplicity `1`. -/
@[simp, grind =]
theorem maxCollinear_singleton (a : ℙ K V) : maxCollinear ({a} : Finset (ℙ K V)) = 1 := by
  rw [← Finset.card_singleton a]; exact maxCollinear_eq_card_iff.mpr (by simp)

/-- Two distinct projective points span a projective line and therefore have `maxCollinear = 2`. -/
theorem maxCollinear_pair {a b : ℙ K V} [DecidableEq (ℙ K V)] (hab : a ≠ b) :
    maxCollinear {a, b} = 2 := by
  rw [← Finset.card_pair hab]
  exact maxCollinear_eq_card_iff.mpr (by simpa using isCollinear_pair a b)

/-- A nonempty point set has collinearity multiplicity at least `1`. -/
theorem one_le_maxCollinear {P : Finset (ℙ K V)} (hP : P.Nonempty) : 1 ≤ maxCollinear P := by
  obtain ⟨a, ha⟩ := hP
  simpa using card_le_maxCollinear (Finset.singleton_subset_iff.mpr ha) (by simp)

/-- `maxCollinear P = 0` holds if and only if `P` is empty. -/
@[simp]
theorem maxCollinear_eq_zero_iff {P : Finset (ℙ K V)} : maxCollinear P = 0 ↔ P = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ maxCollinear_empty⟩
  by_contra hne
  have h1 := one_le_maxCollinear (Finset.ne_empty_iff_nonempty.mp hne); omega

/-- Any point set with at least two points has collinearity multiplicity at least `2`. -/
theorem two_le_maxCollinear {P : Finset (ℙ K V)} (hP : 1 < #P) : 2 ≤ maxCollinear P := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hP
  have hsub : {a, b} ⊆ P := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  exact (Finset.card_pair hab).symm.trans_le
    (card_le_maxCollinear hsub (by simpa using isCollinear_pair a b))

/-- `maxCollinear` is monotone under finset inclusion. -/
@[gcongr]
theorem maxCollinear_mono {P₁ P₂ : Finset (ℙ K V)} (hP : P₁ ⊆ P₂) :
    maxCollinear P₁ ≤ maxCollinear P₂ :=
  maxCollinear_le_iff.mpr fun _ hLP₁ hL ↦ card_le_maxCollinear (hLP₁.trans hP) hL

private lemma maxCollinear_le_map_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (P : Finset (ℙ K V)) :
    maxCollinear P ≤
      maxCollinear (P.map ⟨Projectivization.map e.toLinearMap e.injective,
        Projectivization.map_injective e.toLinearMap e.injective⟩) := by
  let emb : ℙ K V ↪ ℙ K W := ⟨Projectivization.map e.toLinearMap e.injective,
    Projectivization.map_injective e.toLinearMap e.injective⟩
  obtain ⟨L, hLP, hLcol, hLcard⟩ := exists_subset_isCollinear_card_eq P
  rw [← hLcard, ← Finset.card_map emb]
  refine card_le_maxCollinear (Finset.map_subset_map.mpr hLP) ?_
  rw [Finset.coe_map]; exact hLcol.image_map e.toLinearMap e.injective

/-- `maxCollinear` is invariant under the projective bijection induced by any linear equivalence
`e : V ≃ₗ[K] W`. -/
theorem maxCollinear_map_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (P : Finset (ℙ K V)) :
    maxCollinear (P.map ⟨Projectivization.map e.toLinearMap e.injective,
      Projectivization.map_injective e.toLinearMap e.injective⟩) = maxCollinear P := by
  let emb : ℙ K V ↪ ℙ K W := ⟨Projectivization.map e.toLinearMap e.injective,
    Projectivization.map_injective e.toLinearMap e.injective⟩
  let embSymm : ℙ K W ↪ ℙ K V := ⟨Projectivization.map e.symm.toLinearMap e.symm.injective,
    Projectivization.map_injective e.symm.toLinearMap e.symm.injective⟩
  refine le_antisymm ?_ (maxCollinear_le_map_linearEquiv e P)
  have hle := maxCollinear_le_map_linearEquiv e.symm (P.map emb)
  have hcomp : (P.map emb).map embSymm = P := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, emb, embSymm]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have hyx : Projectivization.map e.symm.toLinearMap e.symm.injective
          (Projectivization.map e.toLinearMap e.injective y) = y := by
        induction y using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      rwa [← hxy, hyx]
    · intro hx
      refine ⟨Projectivization.map e.toLinearMap e.injective x, ⟨x, hx, rfl⟩, ?_⟩
      induction x using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  rwa [hcomp] at hle

end MaxCollinear

section MaxCollinearWitnesses

/-- Nontrivial separation witness on `ℙ ℚ (Fin 3 → ℚ)`: the three standard coordinate points form
a 3-element point set with `maxCollinear P = 2`, while three distinct points on a coordinate line
form a 3-element point set with `maxCollinear P' = 3`. -/
theorem exists_card_three_maxCollinear_two_and_three_rat :
    (∃ P : Finset (ℙ ℚ (Fin 3 → ℚ)), #P = 3 ∧ maxCollinear P = 2) ∧
      ∃ P' : Finset (ℙ ℚ (Fin 3 → ℚ)), #P' = 3 ∧ maxCollinear P' = 3 := by
  classical
  have hv₀₁ : (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℚ) ≠ 0 := fun h ↦
    (one_ne_zero (α := ℚ)) (by simpa using congr_fun h 0)
  let p₀ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ _ (stdBasis_ne_zero 0)
  let p₁ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ _ (stdBasis_ne_zero 1)
  let p₂ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ _ (stdBasis_ne_zero 2)
  let p₀₁ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ _ hv₀₁
  have hp₀₁_ne : p₀ ≠ p₁ := mk_stdBasis_ne (by decide)
  have hp₀₂_ne : p₀ ≠ p₂ := mk_stdBasis_ne (by decide)
  have hp₁₂_ne : p₁ ≠ p₂ := mk_stdBasis_ne (by decide)
  have hp₀_s : p₀ ≠ p₀₁ := by
    rw [ne_eq, mk_eq_mk_iff']; rintro ⟨a, ha⟩
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; simp at h0 h1; linarith
  have hp₁_s : p₁ ≠ p₀₁ := by
    rw [ne_eq, mk_eq_mk_iff']; rintro ⟨a, ha⟩
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; simp at h0 h1; linarith
  constructor
  · let P : Finset (ℙ ℚ (Fin 3 → ℚ)) := {p₀, p₁, p₂}
    have hcard : #P = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp₀₁_ne, hp₀₂_ne]), Finset.card_pair hp₁₂_ne]
    refine ⟨P, hcard, ?_⟩
    have hge : 2 ≤ maxCollinear P := two_le_maxCollinear (by omega)
    have hle : maxCollinear P ≤ #P := maxCollinear_le_card P
    have hnotcol : ¬ IsCollinear (P : Set (ℙ ℚ (Fin 3 → ℚ))) := by
      rintro ⟨M, -, hfinrank, hsub⟩
      have hm₀ : (Pi.single 0 1 : Fin 3 → ℚ) ∈ M.submodule :=
        (Subspace.mem_submodule_iff M (stdBasis_ne_zero 0)).mpr (hsub (mem_insert_self _ _))
      have hm₁ : (Pi.single 1 1 : Fin 3 → ℚ) ∈ M.submodule :=
        (Subspace.mem_submodule_iff M (stdBasis_ne_zero 1)).mpr
          (hsub (mem_insert_of_mem (mem_insert_self _ _)))
      have hm₂ : (Pi.single 2 1 : Fin 3 → ℚ) ∈ M.submodule :=
        (Subspace.mem_submodule_iff M (stdBasis_ne_zero 2)).mpr
          (hsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      have htop : M.submodule = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
          ext i; fin_cases i <;> simp
        rw [hx]
        exact add_mem (add_mem (M.submodule.smul_mem _ hm₀) (M.submodule.smul_mem _ hm₁))
          (M.submodule.smul_mem _ hm₂)
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfinrank; omega
    have hne : maxCollinear P ≠ #P := mt maxCollinear_eq_card_iff.mp hnotcol
    omega
  · let P' : Finset (ℙ ℚ (Fin 3 → ℚ)) := {p₀, p₁, p₀₁}
    have hcard : #P' = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp₀₁_ne, hp₀_s]), Finset.card_pair hp₁_s]
    have hcol : maxCollinear P' = #P' := maxCollinear_eq_card_iff.mpr <| by
      refine ⟨(Submodule.span ℚ {Pi.single 0 1, Pi.single 1 1}).projectivization, ?_, ?_, ?_⟩
      · rw [Subspace.submodule.apply_symm_apply]
        exact Module.Finite.span_of_finite _ (Set.toFinite _)
      · rw [Subspace.submodule.apply_symm_apply]
        exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      · intro x hx
        simp only [P', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [p₀, p₁, p₀₁, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    exact ⟨P', hcard, hcol.trans hcard⟩

end MaxCollinearWitnesses

/-! ### Rudnev point–plane incidence predicates and partitioned bounds -/

section RudnevBounds

universe u

/-- Global (unrestricted) Rudnev-type point–plane incidence bound on `ℙ F (Fin 4 → F)` with
constant `C_rud > 0`: for all `P, Q` with `#P ≤ #Q`,
`I(P, Q) ≤ C_rud * (#Q * √(#P) + maxCollinear P * #Q)`. -/
def PointPlaneBound (F : Type*) [Field F] (C_rud : ℝ) : Prop :=
  0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q →
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))

/-- Definitional unfolding of `Projectivization.PointPlaneBound`. -/
lemma pointPlaneBound_def (F : Type*) [Field F] (C_rud : ℝ) :
    PointPlaneBound F C_rud = (0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q →
      (hyperplaneIncidences P Q : ℝ) ≤
        C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))) := rfl

/-- Characterization of `Projectivization.PointPlaneBound` as positivity of `C_rud` together with
the unrestricted `#P ≤ #Q` point–plane incidence inequality. -/
@[grind =]
lemma pointPlaneBound_iff {F : Type*} [Field F] {C_rud : ℝ} :
    PointPlaneBound F C_rud ↔ 0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q →
      (hyperplaneIncidences P Q : ℝ) ≤
        C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := Iff.rfl

/-- Positivity of the constant in `PointPlaneBound`. -/
lemma PointPlaneBound.pos {F : Type*} [Field F] {C_rud : ℝ} (h : PointPlaneBound F C_rud) :
    0 < C_rud := h.1

/-- Elimination rule for `PointPlaneBound`. -/
lemma PointPlaneBound.apply {F : Type*} [Field F] {C_rud : ℝ} (h : PointPlaneBound F C_rud)
    {P Q : Finset (ℙ F (Fin 4 → F))} (hPQ : #P ≤ #Q) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := h.2 P Q hPQ

/-- Monotonicity of `PointPlaneBound` in the constant `C_rud`. -/
lemma PointPlaneBound.mono_const {F : Type*} [Field F] {C₁ C₂ : ℝ}
    (h : PointPlaneBound F C₁) (hC : C₁ ≤ C₂) : PointPlaneBound F C₂ :=
  ⟨h.pos.trans_le hC, fun _ _ hPQ ↦
    (h.apply hPQ).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- Characteristic-cutoff Rudnev point–plane incidence bound on `ℙ F (Fin 4 → F)` with cutoff `p`
and constant `C_rud > 0`: for all `P, Q` with `#P ≤ #Q` and `#P ≤ p ^ 2`,
`I(P, Q) ≤ C_rud * (#Q * √(#P) + maxCollinear P * #Q)`. -/
def RudnevPointPlaneBound (F : Type*) [Field F] (p : ℕ) (C_rud : ℝ) : Prop :=
  0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q → #P ≤ p ^ 2 →
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))

/-- Definitional unfolding of `Projectivization.RudnevPointPlaneBound`. -/
lemma rudnevPointPlaneBound_def (F : Type*) [Field F] (p : ℕ) (C_rud : ℝ) :
    RudnevPointPlaneBound F p C_rud =
      (0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q → #P ≤ p ^ 2 →
        (hyperplaneIncidences P Q : ℝ) ≤
          C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))) := rfl

/-- Characterization of `Projectivization.RudnevPointPlaneBound` as positivity of `C_rud` together
with the cutoff-`p` point–plane incidence inequality. -/
@[grind =]
lemma rudnevPointPlaneBound_iff {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ} :
    RudnevPointPlaneBound F p C_rud ↔
      0 < C_rud ∧ ∀ P Q : Finset (ℙ F (Fin 4 → F)), #P ≤ #Q → #P ≤ p ^ 2 →
        (hyperplaneIncidences P Q : ℝ) ≤
          C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := Iff.rfl

/-- An unrestricted `PointPlaneBound` implies `RudnevPointPlaneBound` at every cutoff `p`. -/
lemma PointPlaneBound.rudnevPointPlaneBound {F : Type*} [Field F] {C_rud : ℝ}
    (h : PointPlaneBound F C_rud) (p : ℕ) : RudnevPointPlaneBound F p C_rud :=
  ⟨h.pos, fun _ _ hPQ _ ↦ h.apply hPQ⟩

/-- Positivity of the constant in `RudnevPointPlaneBound`. -/
lemma RudnevPointPlaneBound.pos {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (h : RudnevPointPlaneBound F p C_rud) : 0 < C_rud := h.1

/-- Elimination rule for `RudnevPointPlaneBound`. -/
lemma RudnevPointPlaneBound.apply {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (h : RudnevPointPlaneBound F p C_rud) {P Q : Finset (ℙ F (Fin 4 → F))}
    (hPQ : #P ≤ #Q) (hP : #P ≤ p ^ 2) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) :=
  h.2 P Q hPQ hP

/-- Monotonicity of `RudnevPointPlaneBound` in the constant `C_rud`. -/
lemma RudnevPointPlaneBound.mono_const {F : Type*} [Field F] {p : ℕ} {C₁ C₂ : ℝ}
    (h : RudnevPointPlaneBound F p C₁) (hC : C₁ ≤ C₂) : RudnevPointPlaneBound F p C₂ :=
  ⟨h.pos.trans_le hC, fun _ _ hPQ hP ↦
    (h.apply hPQ hP).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- Antitonicity of `RudnevPointPlaneBound` in the cutoff parameter `p`. -/
lemma RudnevPointPlaneBound.anti_cutoff {F : Type*} [Field F] {p₁ p₂ : ℕ} {C_rud : ℝ}
    (hp : p₁ ≤ p₂) (h : RudnevPointPlaneBound F p₂ C_rud) :
    RudnevPointPlaneBound F p₁ C_rud :=
  ⟨h.pos, fun _ _ hPQ hP ↦ h.apply hPQ (hP.trans (Nat.pow_le_pow_left hp 2))⟩

/-- Uniform Rudnev point–plane incidence bound across all positive-characteristic fields in
`Type u` with constant `C_rud > 0`. In Rudnev's proof, point–plane incidences in `ℙ³(F)` translate
to line–line intersections on the Klein quadric in `ℙ⁵(F)` under the characteristic cutoff
`#P ≤ p ^ 2`. -/
def RudnevUniformPointPlaneBound (C_rud : ℝ) : Prop :=
  0 < C_rud ∧
    ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 → RudnevPointPlaneBound F p C_rud

/-- Definitional unfolding of `Projectivization.RudnevUniformPointPlaneBound`. -/
lemma rudnevUniformPointPlaneBound_def (C_rud : ℝ) :
    RudnevUniformPointPlaneBound.{u} C_rud =
      (0 < C_rud ∧
        ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 → RudnevPointPlaneBound F p C_rud) :=
  rfl

/-- Characterization of `Projectivization.RudnevUniformPointPlaneBound` as positivity of `C_rud`
and `RudnevPointPlaneBound F p C_rud` across all positive-characteristic fields in `Type u`. -/
@[grind =]
lemma rudnevUniformPointPlaneBound_iff {C_rud : ℝ} :
    RudnevUniformPointPlaneBound.{u} C_rud ↔
      0 < C_rud ∧
        ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 → RudnevPointPlaneBound F p C_rud :=
  Iff.rfl

/-- Positivity of the constant in `RudnevUniformPointPlaneBound`. -/
lemma RudnevUniformPointPlaneBound.pos {C_rud : ℝ} (h : RudnevUniformPointPlaneBound.{u} C_rud) :
    0 < C_rud := h.1

/-- Specialization of `RudnevUniformPointPlaneBound` to a field `F` of positive characteristic
`p ≠ 0`. -/
lemma RudnevUniformPointPlaneBound.rudnevPointPlaneBound {C_rud : ℝ}
    (h : RudnevUniformPointPlaneBound.{u} C_rud)
    (F : Type u) [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) :
    RudnevPointPlaneBound F p C_rud := h.2 F p hp

/-- Specialization of `RudnevUniformPointPlaneBound.{0}` to the prime field `ZMod p`. -/
lemma RudnevUniformPointPlaneBound.rudnevPointPlaneBound_zmod {C_rud : ℝ}
    (hU : RudnevUniformPointPlaneBound.{0} C_rud) (p : ℕ) [Fact p.Prime] :
    RudnevPointPlaneBound (ZMod p) p C_rud :=
  hU.rudnevPointPlaneBound (ZMod p) p (Fact.out : p.Prime).ne_zero

/-- Rudnev's point–plane incidence megatheorem in universe `u`: existence of an absolute constant
`C_rud > 0` satisfying `RudnevUniformPointPlaneBound.{u} C_rud`. -/
def RudnevPointPlaneMegatheorem : Prop :=
  ∃ C_rud : ℝ, RudnevUniformPointPlaneBound.{u} C_rud

/-- Definitional unfolding of `Projectivization.RudnevPointPlaneMegatheorem`. -/
lemma rudnevPointPlaneMegatheorem_def :
    RudnevPointPlaneMegatheorem.{u} = ∃ C_rud : ℝ, RudnevUniformPointPlaneBound.{u} C_rud := rfl

/-- Characterization of `Projectivization.RudnevPointPlaneMegatheorem` as existence of a uniform
Rudnev constant `C_rud` across positive-characteristic fields in `Type u`. -/
@[grind =]
lemma rudnevPointPlaneMegatheorem_iff :
    RudnevPointPlaneMegatheorem.{u} ↔ ∃ C_rud : ℝ, RudnevUniformPointPlaneBound.{u} C_rud :=
  Iff.rfl

end RudnevBounds

/-! ### Klein quadric / dual-pencil sharpness and non-vacuity witnesses -/

section RudnevSharpnessAndWitnesses

/-- Any constant `C_rud` satisfying `RudnevPointPlaneBound F p C_rud` at cutoff `1 ≤ p` over any
field `F` satisfies `1 / 2 ≤ C_rud`, witnessed by a single incident point–plane pair. -/
theorem RudnevPointPlaneBound.one_half_le {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (hp : 1 ≤ p) (h : RudnevPointPlaneBound F p C_rud) : (1 : ℝ) / 2 ≤ C_rud := by
  let p₀ : ℙ F (Fin 4 → F) := mk F _ (stdBasis_ne_zero 0)
  let q₀ : ℙ F (Fin 4 → F) := mk F _ (stdBasis_ne_zero 1)
  have horth : p₀.orthogonal q₀ := by rw [orthogonal_mk]; simp
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have hinc := h.apply (P := {p₀}) (Q := {q₀}) (by simp) (by simpa using h1)
  rw [hyperplaneIncidences_singleton_of_orthogonal horth, Finset.card_singleton,
    Finset.card_singleton, maxCollinear_singleton] at hinc
  norm_num at hinc; linarith

/-- Any constant `C_rud` satisfying `PointPlaneBound F C_rud` satisfies `1 / 2 ≤ C_rud` (so in
particular `PointPlaneBound F (1 / 4)` is false despite `0 < 1 / 4`). -/
theorem PointPlaneBound.one_half_le {F : Type*} [Field F] {C_rud : ℝ}
    (h : PointPlaneBound F C_rud) : (1 : ℝ) / 2 ≤ C_rud :=
  (h.rudnevPointPlaneBound 1).one_half_le le_rfl

/-- Unconditional per-cutoff witness: for every field `F` and every `p : ℕ`,
`RudnevPointPlaneBound F p (max (p : ℝ) 1)` holds via `#P = √(#P) * √(#P) ≤ p * √(#P)`. -/
theorem rudnevPointPlaneBound_max_one (F : Type*) [Field F] (p : ℕ) :
    RudnevPointPlaneBound F p (max (p : ℝ) 1) := by
  refine ⟨lt_of_lt_of_le one_pos (le_max_right (p : ℝ) 1), fun P Q _ hP ↦ ?_⟩
  have htriv : (hyperplaneIncidences P Q : ℝ) ≤ (#P : ℝ) * (#Q : ℝ) := by
    exact_mod_cast hyperplaneIncidences_le_card_mul_card P Q
  have hsqrt : Real.sqrt (#P : ℝ) ≤ (p : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hP)
  have hmul : (#P : ℝ) ≤ (p : ℝ) * Real.sqrt (#P : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg #P)).symm.trans_le
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))
  calc
    (hyperplaneIncidences P Q : ℝ) ≤ (#P : ℝ) * (#Q : ℝ) := htriv
    _ ≤ ((p : ℝ) * Real.sqrt (#P : ℝ)) * (#Q : ℝ) :=
      mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
    _ = (p : ℝ) * ((#Q : ℝ) * Real.sqrt (#P : ℝ)) := by ring
    _ ≤ max (p : ℝ) 1 * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) :=
      mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
        (by positivity) (by positivity)

/-- Over any finite field `F`, `PointPlaneBound F` holds with constant
`max (Nat.card (ℙ F (Fin 4 → F)) : ℝ) 1`. -/
theorem pointPlaneBound_of_finite (F : Type*) [Field F] [Finite F] :
    PointPlaneBound F (max (Nat.card (ℙ F (Fin 4 → F)) : ℝ) 1) := by
  classical
  let N := Nat.card (ℙ F (Fin 4 → F))
  refine ⟨lt_of_lt_of_le one_pos (le_max_right (N : ℝ) 1), fun P Q hPQ ↦ ?_⟩
  have hfin : Finite (ℙ F (Fin 4 → F)) := Finite.of_surjective _ Quotient.mk''_surjective
  let _ : Fintype (ℙ F (Fin 4 → F)) := Fintype.ofFinite _
  have hPN : #P ≤ N := by
    rw [show N = Fintype.card (ℙ F (Fin 4 → F)) from Nat.card_eq_fintype_card]
    exact Finset.card_le_univ P
  exact (rudnevPointPlaneBound_max_one F N).apply hPQ (hPN.trans (Nat.le_self_pow two_ne_zero N))

/-- Dual-line / plane-pencil sharpness in `ℙ F (Fin 4 → F)`: for any finite subset `P` contained in
the projective line `span {e₀, e₁}` and any finite subset `Q` contained in the dual projective line
`span {e₂, e₃}`, `P` is collinear (`maxCollinear P = #P`) and every point–plane pair is incident,
achieving `I(P, Q) = maxCollinear P * #Q` and demonstrating necessity of the collinearity term. -/
theorem hyperplaneIncidences_dual_lines_eq_maxCollinear_mul_card
    {F : Type*} [Field F] {P Q : Finset (ℙ F (Fin 4 → F))}
    (hP : (P : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (0 : Fin 4) 1, Pi.single 1 1} :
        Set (Fin 4 → F))).projectivization)
    (hQ : (Q : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (2 : Fin 4) 1, Pi.single 3 1} :
        Set (Fin 4 → F))).projectivization) :
    IsCollinear (P : Set (ℙ F (Fin 4 → F))) ∧ maxCollinear P = #P ∧
      hyperplaneIncidences P Q = maxCollinear P * #Q := by
  have hPcol : IsCollinear (P : Set (ℙ F (Fin 4 → F))) := by
    refine ⟨(Submodule.span F ({Pi.single (0 : Fin 4) 1, Pi.single 1 1} :
      Set (Fin 4 → F))).projectivization, ?_, ?_, hP⟩
    · rw [Subspace.submodule.apply_symm_apply]
      exact Module.Finite.span_of_finite _ (Set.toFinite _)
    · rw [Subspace.submodule.apply_symm_apply]
      exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  have hM : maxCollinear P = #P := maxCollinear_eq_card_iff.mpr hPcol
  refine ⟨hPcol, hM, hM ▸ hyperplaneIncidences_eq_card_mul_card_of_forall_orthogonal
    fun p hp q hq ↦ ?_⟩
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  have hv_mem := (Submodule.mk_mem_projectivization_iff _ hv).mp (hP hp)
  have hw_mem := (Submodule.mk_mem_projectivization_iff _ hw).mp (hQ hq)
  rw [Submodule.mem_span_pair] at hv_mem hw_mem
  obtain ⟨a, b, rfl⟩ := hv_mem; obtain ⟨c, d, rfl⟩ := hw_mem
  rw [orthogonal_mk]; simp [Fin.sum_univ_four, dotProduct]

end RudnevSharpnessAndWitnesses

/-! ### Balanced point partitioning and unrestricted-ratio Rudnev bounds -/

section RudnevPartitioning

private lemma finset_subadditive_le_mul_of_card_le_mul {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf_empty : f ∅ ≤ 0) (hf_union : ∀ A B : Finset α, f (A ∪ B) ≤ f A + f B)
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ} :
    ∀ {k : ℕ} {P : Finset α}, #P ≤ k * m → (∀ S ⊆ P, #S ≤ m → f S ≤ B) → f P ≤ (k : ℝ) * B
  | 0, P, hcard, _ => by
    simp only [zero_mul, nonpos_iff_eq_zero, Finset.card_eq_zero] at hcard
    subst hcard; simpa using hf_empty
  | k + 1, P, hcard, hsmall => by
    by_cases hPm : #P ≤ m
    · exact (hsmall P Subset.rfl hPm).trans
        ((one_mul B).symm.trans_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k) hB))
    · obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (not_le.mp hPm))
      have hsdiff_card : #(P \ S) ≤ k * m := by
        rw [Finset.card_sdiff_of_subset hSP, hScard]; rw [Nat.succ_mul] at hcard; omega
      have hrec : f (P \ S) ≤ (k : ℝ) * B :=
        finset_subadditive_le_mul_of_card_le_mul hf_empty hf_union hB hsdiff_card
          fun T hTP hTm ↦ hsmall T (hTP.trans Finset.sdiff_subset) hTm
      calc
        f P = f (S ∪ (P \ S)) := by rw [Finset.union_sdiff_of_subset hSP]
        _ ≤ f S + f (P \ S) := hf_union S (P \ S)
        _ ≤ B + (k : ℝ) * B := add_le_add (hsmall S hSP hScard.le) hrec
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- Symmetric point–plane incidence bound under `min (#P) (#Q) ≤ p ^ 2`: when `#P ≤ #Q` this
follows directly from `RudnevPointPlaneBound`, and when `#Q < #P` it follows by partitioning `P`
into `#P / #Q + 1` subsets of cardinality at most `#Q ≤ p ^ 2`. -/
theorem hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_min_card_le
    {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (hRud : RudnevPointPlaneBound F p C_rud)
    {P Q : Finset (ℙ F (Fin 4 → F))} (hmin : min (#P) (#Q) ≤ p ^ 2) :
    (hyperplaneIncidences P Q : ℝ) ≤
      2 * C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
        (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := by
  let R : ℝ := (#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
    (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))
  have hCpos : 0 < C_rud := hRud.pos
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hPQ : #P ≤ #Q
  · have hP_le : #P ≤ p ^ 2 := by rwa [Nat.min_eq_left hPQ] at hmin
    have hterm : (#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ) ≤ R := by
      have h1 : 0 ≤ (#P : ℝ) * Real.sqrt (#Q : ℝ) := by positivity
      have h2 : 0 ≤ (maxCollinear P : ℝ) * (#P : ℝ) := by positivity
      dsimp [R]; linarith
    exact (hRud.apply hPQ hP_le).trans
      ((mul_le_mul_of_nonneg_left hterm hCpos.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) hR_nonneg))
  · classical
    have hQP : #Q < #P := not_le.mp hPQ
    rcases Nat.eq_zero_or_pos #Q with hQ0 | hQpos
    · calc
        (hyperplaneIncidences P Q : ℝ) = 0 := by simp [Finset.card_eq_zero.mp hQ0]
        _ ≤ 2 * C_rud * R := mul_nonneg (by positivity) hR_nonneg
    · have hQ_le : #Q ≤ p ^ 2 := by rwa [Nat.min_eq_right hQP.le] at hmin
      let k : ℕ := #P / #Q + 1
      let B : ℝ := C_rud * ((#Q : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))
      have hP_le_km : #P ≤ k * #Q :=
        (Nat.lt_mul_div_succ #P hQpos).le.trans_eq (Nat.mul_comm #Q k)
      have hpart : (hyperplaneIncidences P Q : ℝ) ≤ (k : ℝ) * B := by
        refine finset_subadditive_le_mul_of_card_le_mul
          (f := fun S ↦ (hyperplaneIncidences S Q : ℝ)) (by simp)
          (fun A C ↦ by exact_mod_cast hyperplaneIncidences_union_left_le A C Q)
          (by positivity) hP_le_km fun S hSP hSQ ↦
            (hRud.apply hSQ (hSQ.trans hQ_le)).trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hSQ))
            (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast maxCollinear_mono hSP)
            (Nat.cast_nonneg _))
      have hkQ : (k : ℝ) * (#Q : ℝ) ≤ 2 * (#P : ℝ) := by
        have hdiv : #P / #Q * #Q ≤ #P := Nat.div_mul_le_self #P #Q
        have hkQ_nat : k * #Q ≤ 2 * #P := by
          have : k * #Q = #P / #Q * #Q + #Q := by rw [add_mul, one_mul]
          omega
        exact_mod_cast hkQ_nat
      calc
        (hyperplaneIncidences P Q : ℝ) ≤ (k : ℝ) * B := hpart
        _ = C_rud * ((k : ℝ) * (#Q : ℝ)) * (Real.sqrt (#Q : ℝ) + (maxCollinear P : ℝ)) := by
          dsimp [B]; ring
        _ ≤ C_rud * (2 * (#P : ℝ)) * (Real.sqrt (#Q : ℝ) + (maxCollinear P : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkQ hCpos.le) (by positivity)
        _ = 2 * C_rud * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear P : ℝ) * (#P : ℝ)) := by
          ring
        _ ≤ 2 * C_rud * R := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 0 ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := by positivity
          have h2 : 0 ≤ (maxCollinear P : ℝ) * (#Q : ℝ) := by positivity
          dsimp [R]; linarith

/-- Scaling constant `2 * C_rud * (C₀ + 1)` governing Rudnev point–plane incidence bounds under
the relaxed cutoff `#P ≤ C₀ * p ^ 2`. -/
noncomputable def rudnevPartitionConst (C_rud C₀ : ℝ) : ℝ := 2 * C_rud * (C₀ + 1)

/-- Definitional unfolding of `Projectivization.rudnevPartitionConst`. -/
lemma rudnevPartitionConst_def (C_rud C₀ : ℝ) :
    rudnevPartitionConst C_rud C₀ = 2 * C_rud * (C₀ + 1) := rfl

/-- `rudnevPartitionConst 0 C₀` evaluates to `0`. -/
@[simp, grind =]
lemma rudnevPartitionConst_zero_left (C₀ : ℝ) : rudnevPartitionConst 0 C₀ = 0 := by
  simp [rudnevPartitionConst_def]

/-- `rudnevPartitionConst C_rud 0` evaluates to `2 * C_rud`. -/
@[simp, grind =]
lemma rudnevPartitionConst_zero_right (C_rud : ℝ) : rudnevPartitionConst C_rud 0 = 2 * C_rud := by
  simp [rudnevPartitionConst_def]

/-- `rudnevPartitionConst C_rud (-1)` evaluates to `0`. -/
@[simp, grind =]
lemma rudnevPartitionConst_neg_one_right (C_rud : ℝ) : rudnevPartitionConst C_rud (-1) = 0 := by
  simp [rudnevPartitionConst_def]

/-- `rudnevPartitionConst C_rud C₀ = 0` holds if and only if `C_rud = 0` or `C₀ = -1`. -/
@[simp]
lemma rudnevPartitionConst_eq_zero_iff {C_rud C₀ : ℝ} :
    rudnevPartitionConst C_rud C₀ = 0 ↔ C_rud = 0 ∨ C₀ = -1 := by
  rw [rudnevPartitionConst_def, mul_eq_zero, mul_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ((h2 | hC) | hC₀)
    · norm_num at h2
    · exact Or.inl hC
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> simp

/-- Positivity of `rudnevPartitionConst C_rud C₀` whenever `0 < C_rud` and `-1 < C₀`. -/
lemma rudnevPartitionConst_pos_of_neg_one_lt {C_rud C₀ : ℝ}
    (hC : 0 < C_rud) (hC₀ : -1 < C₀) : 0 < rudnevPartitionConst C_rud C₀ := by
  rw [rudnevPartitionConst_def]
  have h1 : 0 < C₀ + 1 := by linarith
  positivity

/-- Positivity of `rudnevPartitionConst C_rud C₀` for `0 < C_rud` and nonnegative ratio
`0 ≤ C₀`. -/
lemma rudnevPartitionConst_pos {C_rud C₀ : ℝ} (hC : 0 < C_rud) (hC₀ : 0 ≤ C₀) :
    0 < rudnevPartitionConst C_rud C₀ :=
  rudnevPartitionConst_pos_of_neg_one_lt hC (by linarith)

/-- Partitioned Rudnev point–plane incidence bound under `#P ≤ C₀ * p ^ 2`: partitioning `P` into
at most `C₀ + 1` subsets of cardinality at most `p ^ 2` and applying the symmetric
`min (#P) (#Q) ≤ p ^ 2` bound yields the `rudnevPartitionConst C_rud C₀` scaling. -/
theorem hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
    {F : Type*} [Field F] {p : ℕ} {C_rud C₀ : ℝ}
    (hRud : RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {P Q : Finset (ℙ F (Fin 4 → F))} (hP : (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (hyperplaneIncidences P Q : ℝ) ≤
      rudnevPartitionConst C_rud C₀ *
        ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
          (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := by
  let R : ℝ := (#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
    (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))
  have hCpos : 0 < C_rud := hRud.pos
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hP_small : #P ≤ p ^ 2
  · refine (hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_min_card_le hRud
      (P := P) (Q := Q) ((min_le_left #P #Q).trans hP_small)).trans ?_
    rw [rudnevPartitionConst_def]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hR_nonneg
  · classical
    have hp2_lt : p ^ 2 < #P := not_le.mp hP_small
    have hp2_pos : 0 < p ^ 2 := by
      rcases eq_or_ne p 0 with rfl | hp_ne
      · have hP_pos : (0 : ℝ) < (#P : ℝ) := by exact_mod_cast hp2_lt
        have hP_le0 : (#P : ℝ) ≤ 0 := by simpa using hP
        linarith
      · positivity
    let q : ℕ := #P / p ^ 2
    let k : ℕ := q + 1
    have hP_le_km : #P ≤ k * p ^ 2 :=
      (Nat.lt_mul_div_succ #P hp2_pos).le.trans_eq (Nat.mul_comm (p ^ 2) k)
    have hpart : (hyperplaneIncidences P Q : ℝ) ≤ (k : ℝ) * (2 * C_rud * R) := by
      refine finset_subadditive_le_mul_of_card_le_mul
        (f := fun S ↦ (hyperplaneIncidences S Q : ℝ)) (by simp)
        (fun A C ↦ by exact_mod_cast hyperplaneIncidences_union_left_le A C Q)
        (by positivity) hP_le_km fun S hSP hSm ↦ ?_
      refine (hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_min_card_le hRud
        (P := S) (Q := Q) ((min_le_left #S #Q).trans hSm)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hScard : (#S : ℝ) ≤ (#P : ℝ) := by exact_mod_cast Finset.card_le_card hSP
      have hSsqrt : Real.sqrt (#S : ℝ) ≤ Real.sqrt (#P : ℝ) := Real.sqrt_le_sqrt hScard
      have hScol : (maxCollinear S : ℝ) ≤ (maxCollinear P : ℝ) := by
        exact_mod_cast maxCollinear_mono hSP
      have h1 := mul_le_mul_of_nonneg_left hSsqrt (Nat.cast_nonneg #Q)
      have h2 := mul_le_mul_of_nonneg_right hScard (Real.sqrt_nonneg (#Q : ℝ))
      have h3 : (maxCollinear S : ℝ) * ((#S : ℝ) + (#Q : ℝ)) ≤
          (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ)) :=
        mul_le_mul hScol (add_le_add hScard le_rfl) (by positivity) (by positivity)
      dsimp [R]; linarith
    have hq_le : (q : ℝ) ≤ C₀ :=
      le_of_mul_le_mul_right
        ((by exact_mod_cast Nat.div_mul_le_self #P (p ^ 2) :
          (q : ℝ) * (p : ℝ) ^ 2 ≤ (#P : ℝ)).trans hP)
        (by exact_mod_cast hp2_pos)
    have hk_le : (k : ℝ) ≤ C₀ + 1 := by
      change ((q + 1 : ℕ) : ℝ) ≤ C₀ + 1; push_cast; linarith
    calc
      (hyperplaneIncidences P Q : ℝ) ≤ (k : ℝ) * (2 * C_rud * R) := hpart
      _ ≤ (C₀ + 1) * (2 * C_rud * R) := mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = rudnevPartitionConst C_rud C₀ * R := by rw [rudnevPartitionConst_def]; ring

end RudnevPartitioning

/-! ### Canonical Rudnev megatheorem and consequences -/

section RudnevMegatheorem

universe u

/-- **Rudnev's three-dimensional point–plane incidence theorem** (Rudnev 2018, *Combinatorica*
38(1), 219–254, Theorem 3): there exists an absolute constant `C > 0` such that for every
field `F` of characteristic `p` (`CharP F p`, with `p = 0` or `p` prime) and all finite point
and plane families `P, Q : Finset (ℙ F (Fin 4 → F))` satisfying `#P ≤ #Q` and (when `p ≠ 0`)
`#P < p ^ 2`, the incidence count satisfies
`I(P, Q) ≤ C * (#Q * √(#P) + maxCollinear P * #Q)`. -/
theorem rudnev_point_plane_incidence :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (P Q : Finset (ℙ F (Fin 4 → F))),
        #P ≤ #Q → (p ≠ 0 → #P < p ^ 2) →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence_orthogonal.{u}
  refine ⟨C, hCpos, fun F _ p _ P Q hPQ hp ↦ ?_⟩
  classical
  rw [hyperplaneIncidences_eq_card_filter]
  exact hC F p P Q (maxCollinear P) hPQ hp fun _ hLP hL ↦ card_le_maxCollinear hLP hL

/-- Uniform global point–plane incidence bound across all characteristic-zero fields in `Type u`,
obtained by specializing `rudnev_point_plane_incidence` to `p = 0`. -/
theorem exists_uniform_pointPlaneBound_charZero :
    ∃ C : ℝ, ∀ (F : Type u) [Field F] [CharZero F], PointPlaneBound F C := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  refine ⟨C, fun F _ _ ↦ ⟨hCpos, fun P Q hPQ ↦ ?_⟩⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact hC F 0 P Q hPQ fun h ↦ (h rfl).elim

/-- Every field `F` of characteristic zero admits a global `PointPlaneBound F C`. -/
theorem exists_pointPlaneBound_of_charZero (F : Type u) [Field F] [CharZero F] :
    ∃ C : ℝ, PointPlaneBound F C := by
  obtain ⟨C, hC⟩ := exists_uniform_pointPlaneBound_charZero.{u}
  exact ⟨C, hC F⟩

/-- Rudnev's uniform positive-characteristic point–plane incidence theorem with inclusive cutoff
`#P ≤ p ^ 2`, upgrading `#P < p ^ 2` in `rudnev_point_plane_incidence` by peeling one point when
`#P = p ^ 2`. -/
theorem rudnevPointPlaneMegatheorem : RudnevPointPlaneMegatheorem.{u} := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  refine ⟨C + 1, by linarith, fun F _ p _ hp ↦ ⟨by linarith, fun P Q hPQ hP ↦ ?_⟩⟩
  set R : ℝ := (#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ)
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hPlt : #P < p ^ 2
  · exact (hC F p P Q hPQ fun _ ↦ hPlt).trans
      (mul_le_mul_of_nonneg_right (by linarith) hR_nonneg)
  · classical
    have hPeq : #P = p ^ 2 := le_antisymm hP (not_lt.mp hPlt)
    have hPpos : 0 < #P := by
      rw [hPeq]
      exact pow_pos (Nat.pos_of_ne_zero hp) 2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hPpos
    let P' : Finset (ℙ F (Fin 4 → F)) := P.erase x
    have hP'sub : P' ⊆ P := Finset.erase_subset x P
    have hP'card : #P' = #P - 1 := Finset.card_erase_of_mem hx
    have hP'lt : #P' < p ^ 2 := by omega
    have hP'Q : #P' ≤ #Q := (Finset.card_le_card hP'sub).trans hPQ
    have hsplit : hyperplaneIncidences P Q = hyperplaneIncidences P' Q + incidentDegree Q x := by
      rw [← sum_incidentDegree_left, ← sum_incidentDegree_left, add_comm]
      exact (Finset.add_sum_erase P (fun y ↦ incidentDegree Q y) hx).symm
    have hdeg : (incidentDegree Q x : ℝ) ≤ (maxCollinear P : ℝ) * (#Q : ℝ) := by
      have h1 : incidentDegree Q x ≤ #Q := incidentDegree_le_card Q x
      have h2 : 1 ≤ maxCollinear P := one_le_maxCollinear ⟨x, hx⟩
      have h3 : incidentDegree Q x ≤ maxCollinear P * #Q :=
        h1.trans (Nat.le_mul_of_pos_left #Q h2)
      exact_mod_cast h3
    have hP'inc : (hyperplaneIncidences P' Q : ℝ) ≤ C * R := by
      refine (hC F p P' Q hP'Q fun _ ↦ hP'lt).trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
      have hsqrt : Real.sqrt (#P' : ℝ) ≤ Real.sqrt (#P : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_card hP'sub)
      have hcoll : (maxCollinear P' : ℝ) ≤ (maxCollinear P : ℝ) := by
        exact_mod_cast maxCollinear_mono hP'sub
      exact add_le_add (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hcoll (Nat.cast_nonneg _))
    have hdeg_le_R : (incidentDegree Q x : ℝ) ≤ R := by
      have hqsqrt : 0 ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := by positivity
      dsimp [R]; linarith
    calc
      (hyperplaneIncidences P Q : ℝ)
          = (hyperplaneIncidences P' Q : ℝ) + (incidentDegree Q x : ℝ) := by
        exact_mod_cast hsplit
      _ ≤ C * R + R := add_le_add hP'inc hdeg_le_R
      _ = (C + 1) * R := by ring

/-- Every field `F` of positive characteristic `p ≠ 0` admits a cutoff-`p`
`RudnevPointPlaneBound F p C`. -/
theorem exists_rudnevPointPlaneBound_of_charP (F : Type u) [Field F] (p : ℕ) [CharP F p]
    (hp : p ≠ 0) : ∃ C : ℝ, RudnevPointPlaneBound F p C := by
  obtain ⟨C, hC⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨C, hC.rudnevPointPlaneBound F p hp⟩

/-- Uniform unrestricted-ratio point–plane incidence bound across all characteristic-zero fields
in `Type u`. -/
theorem exists_const_hyperplaneIncidences_le_of_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P Q : Finset (ℙ F (Fin 4 → F))),
        (hyperplaneIncidences P Q : ℝ) ≤
          C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
            (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  refine ⟨2 * C, by positivity, fun F _ _ P Q ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  have hPB : PointPlaneBound F C :=
    ⟨hCpos, fun P' Q' hPQ' ↦ hC F 0 P' Q' hPQ' fun h ↦ (h rfl).elim⟩
  exact hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_min_card_le
    (hPB.rudnevPointPlaneBound (min (#P) (#Q))) (Nat.le_self_pow two_ne_zero _)

/-- Uniform unrestricted-ratio point–plane incidence bound across all positive-characteristic
fields in `Type u` under the scaled cardinality hypothesis `#P ≤ C₀ * p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_of_card_le_mul_sq {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P Q : Finset (ℙ F (Fin 4 → F))), (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
              (maxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := by
  obtain ⟨C_rud, hU⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨rudnevPartitionConst C_rud C₀, rudnevPartitionConst_pos hU.pos hC₀,
    fun F _ p _ hp P Q hP ↦
      hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
        (hU.rudnevPointPlaneBound F p hp) hC₀ hP⟩

end RudnevMegatheorem

end Projectivization
