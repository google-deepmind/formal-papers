module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# All-Even Point Sets, Directional Projections, and Height-Rigidity: Definitions

Core definitions and basic APIs for directional hyperplane and line projection counts,
secant and singly-determined directions, all-even and line-all-even point sets in $\mathbb{R}^d$,
admissible height functions and height-rigidity in $\mathbb{R}^2$, and the open conjectures of
Seoane-Sepúlveda and Kalmanovich--Nivasch in $\mathbb{R}^3$.

## Main declarations

* `EuclideanGeometry.AreParallelVec`: nonzero-scalar parallelism of vectors in a real vector space,
  with equivalence-relation and `Projectivization.mk` APIs.
* `EuclideanGeometry.planeProjectionCount`: number of distinct hyperplanes orthogonal to a
  projective direction $\ell \in \mathbb{P}(\mathbb{R}^d)$ meeting a finite set $S$.
* `EuclideanGeometry.lineProjectionCount`: number of distinct affine lines parallel to
  $\ell \in \mathbb{P}(\mathbb{R}^d)$ meeting a finite set $S$.
* `EuclideanGeometry.secantDirections`, `EuclideanGeometry.SinglyDetermines`: the finite set of
  projective directions determined by pairs of distinct points of $S$, and directions determined
  by a unique unordered pair.
* `EuclideanGeometry.IsAllEven`, `EuclideanGeometry.IsLineAllEven`: predicates asserting that
  every projective direction has even hyperplane- or line-projection count on $S$.
* `EuclideanGeometry.embedFinTwo`: canonical linear isometric embedding
  $\mathbb{R}^2 \hookrightarrow \mathbb{R}^d$ for $d \ge 2$.
* `EuclideanGeometry.IsAdmissibleHeight`, `EuclideanGeometry.liftPoint`,
  `EuclideanGeometry.liftPointSet`, `EuclideanGeometry.IsHeightRigid`: parallelism-preserving
  height functions on planar finite sets, spatial lifts to $\mathbb{R}^3$, and height-rigidity.
* `EuclideanGeometry.SeoaneSepulvedaConjecture`,
  `EuclideanGeometry.KalmanovichNivaschLineConjecture`: canonical open conjectures on the
  nonexistence of all-even and affinely spanning line-all-even sets in $\mathbb{R}^3$.

## References

* Daniel Kalmanovich, Gabriel Nivasch, *All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*,
  arXiv:2610.38864 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Parallelism of Vectors -/

section ParallelVec

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Two vectors $u, v \in E$ are parallel (`AreParallelVec u v`) if $u = c \cdot v$ for some
nonzero real scalar $c \in \mathbb{R} \setminus \{0\}$. -/
def AreParallelVec (u v : E) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ u = c • v

/-- Definitional unfolding of `EuclideanGeometry.AreParallelVec`. -/
theorem areParallelVec_def (u v : E) :
    AreParallelVec u v = ∃ c : ℝ, c ≠ 0 ∧ u = c • v :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.AreParallelVec`. -/
@[grind =]
theorem areParallelVec_iff {u v : E} :
    AreParallelVec u v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v :=
  Iff.rfl

@[simp]
theorem areParallelVec_refl (u : E) : AreParallelVec u u :=
  ⟨1, one_ne_zero, (one_smul ℝ u).symm⟩

/-- Symmetry of vector parallelism. -/
theorem AreParallelVec.symm {u v : E} (h : AreParallelVec u v) : AreParallelVec v u := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- Transitivity of vector parallelism. -/
theorem AreParallelVec.trans {u v w : E} (h₁ : AreParallelVec u v) (h₂ : AreParallelVec v w) :
    AreParallelVec u w := by
  rcases h₁ with ⟨c₁, hc₁, rfl⟩
  rcases h₂ with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (mul_smul c₁ c₂ w).symm⟩

/-- Two nonzero vectors determine the same point in $\mathbb{P}(E)$ if and only if they are
parallel. -/
theorem projectivization_mk_eq_iff_areParallelVec (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv ↔ AreParallelVec u v := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rintro rfl
    exact hu (zero_smul ℝ v)
  · rintro ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩

/-- An injective linear map preserves and reflects vector parallelism. -/
theorem areParallelVec_map_iff (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (u v : E) :
    AreParallelVec (f u) (f v) ↔ AreParallelVec u v := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, hf ?_⟩
    rwa [map_smul]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, map_smul f c v⟩

end ParallelVec

/-! ### Directional Hyperplane and Line Projection Counts -/

section ProjectionCounts

variable {d : ℕ}

/-- The number of distinct affine hyperplanes orthogonal to $\ell \in \mathbb{P}(\mathbb{R}^d)$
that intersect $S$, defined as the cardinality of $\{\langle p, u \rangle \mid p \in S\}$ for any
nonzero representative $u$ of $\ell$. -/
noncomputable def planeProjectionCount (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Projectivization.lift
    (fun u : { v : EuclideanSpace ℝ (Fin d) // v ≠ 0 } ↦
      ((fun p ↦ ⟪p, (u : EuclideanSpace ℝ (Fin d))⟫) ''
        (S : Set (EuclideanSpace ℝ (Fin d)))).ncard)
    (fun a b t hab ↦ by
      have ht : t ≠ 0 := by
        rintro rfl
        exact a.property (by simpa using hab)
      have himg : ((fun p ↦ ⟪p, (a : EuclideanSpace ℝ (Fin d))⟫) ''
          (S : Set (EuclideanSpace ℝ (Fin d)))) =
          (fun r : ℝ ↦ r * t) '' ((fun p ↦ ⟪p, (b : EuclideanSpace ℝ (Fin d))⟫) ''
            (S : Set (EuclideanSpace ℝ (Fin d)))) := by
        ext r
        simp only [Set.mem_image, SetLike.mem_coe, hab, real_inner_smul_right]
        exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟪p, (b : EuclideanSpace ℝ (Fin d))⟫, ⟨p, hp, rfl⟩,
          h ▸ mul_comm _ _⟩, fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h ▸ mul_comm _ _⟩⟩
      rw [himg]
      exact Set.ncard_image_of_injective _ (mul_left_injective₀ ht)) ℓ

/-- Definitional unfolding of `EuclideanGeometry.planeProjectionCount`. -/
theorem planeProjectionCount_def (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    planeProjectionCount S ℓ =
      Projectivization.lift
        (fun u : { v : EuclideanSpace ℝ (Fin d) // v ≠ 0 } ↦
          ((fun p ↦ ⟪p, (u : EuclideanSpace ℝ (Fin d))⟫) ''
            (S : Set (EuclideanSpace ℝ (Fin d)))).ncard)
        (fun a b t hab ↦ by
          have ht : t ≠ 0 := by
            rintro rfl
            exact a.property (by simpa using hab)
          have himg : ((fun p ↦ ⟪p, (a : EuclideanSpace ℝ (Fin d))⟫) ''
              (S : Set (EuclideanSpace ℝ (Fin d)))) =
              (fun r : ℝ ↦ r * t) '' ((fun p ↦ ⟪p, (b : EuclideanSpace ℝ (Fin d))⟫) ''
                (S : Set (EuclideanSpace ℝ (Fin d)))) := by
            ext r
            simp only [Set.mem_image, SetLike.mem_coe, hab, real_inner_smul_right]
            exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟪p, (b : EuclideanSpace ℝ (Fin d))⟫, ⟨p, hp, rfl⟩,
              h ▸ mul_comm _ _⟩, fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h ▸ mul_comm _ _⟩⟩
          rw [himg]
          exact Set.ncard_image_of_injective _ (mul_left_injective₀ ht)) ℓ :=
  rfl

@[simp]
theorem planeProjectionCount_mk (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) :
    planeProjectionCount S (Projectivization.mk ℝ u hu) =
      ((fun p ↦ ⟪p, u⟫) '' (S : Set (EuclideanSpace ℝ (Fin d)))).ncard :=
  rfl

/-- The hyperplane projection count never exceeds the cardinality of $S$. -/
theorem planeProjectionCount_le_card (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    planeProjectionCount S ℓ ≤ S.card := by
  induction ℓ using Projectivization.ind with
  | h u hu =>
    rw [planeProjectionCount_mk]
    exact (Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)

/-- For a nonempty finite point set $S$, every hyperplane projection count is at least $1$. -/
theorem one_le_planeProjectionCount {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    1 ≤ planeProjectionCount S ℓ := by
  induction ℓ using Projectivization.ind with
  | h u hu =>
    rw [planeProjectionCount_mk]
    exact (hS.to_set.image _).ncard_pos (S.finite_toSet.image _)

@[simp]
theorem planeProjectionCount_empty (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    planeProjectionCount (∅ : Finset (EuclideanSpace ℝ (Fin d))) ℓ = 0 := by
  induction ℓ using Projectivization.ind with
  | h u hu => simp

@[simp]
theorem planeProjectionCount_singleton (p : EuclideanSpace ℝ (Fin d))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    planeProjectionCount ({p} : Finset (EuclideanSpace ℝ (Fin d))) ℓ = 1 := by
  induction ℓ using Projectivization.ind with
  | h u hu => simp

/-- The number of distinct affine lines parallel to $\ell \in \mathbb{P}(\mathbb{R}^d)$ that
intersect $S$, defined as the cardinality of the quotient image $\pi_\ell(S)$ under the quotient
map $\pi_\ell \colon \mathbb{R}^d \to \mathbb{R}^d / \ell$. -/
noncomputable def lineProjectionCount (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (ℓ.submodule.mkQ '' (S : Set (EuclideanSpace ℝ (Fin d)))).ncard

/-- Definitional unfolding of `EuclideanGeometry.lineProjectionCount`. -/
theorem lineProjectionCount_def (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    lineProjectionCount S ℓ =
      (ℓ.submodule.mkQ '' (S : Set (EuclideanSpace ℝ (Fin d)))).ncard :=
  rfl

@[simp]
theorem lineProjectionCount_mk (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) :
    lineProjectionCount S (Projectivization.mk ℝ u hu) =
      ((ℝ ∙ u).mkQ '' (S : Set (EuclideanSpace ℝ (Fin d)))).ncard :=
  rfl

/-- The line projection count never exceeds the cardinality of $S$. -/
theorem lineProjectionCount_le_card (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    lineProjectionCount S ℓ ≤ S.card := by
  rw [lineProjectionCount_def]
  exact (Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)

/-- For a nonempty finite point set $S$, every line projection count is at least $1$. -/
theorem one_le_lineProjectionCount {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    1 ≤ lineProjectionCount S ℓ := by
  rw [lineProjectionCount_def]
  exact (hS.to_set.image _).ncard_pos (S.finite_toSet.image _)

@[simp]
theorem lineProjectionCount_empty (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    lineProjectionCount (∅ : Finset (EuclideanSpace ℝ (Fin d))) ℓ = 0 := by
  simp [lineProjectionCount_def]

@[simp]
theorem lineProjectionCount_singleton (p : EuclideanSpace ℝ (Fin d))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    lineProjectionCount ({p} : Finset (EuclideanSpace ℝ (Fin d))) ℓ = 1 := by
  simp [lineProjectionCount_def]

/-- Two distinct points share the same image under $\ell.\mathrm{submodule}.\mathrm{mkQ}$ if and
only if their difference determines the projective direction $\ell$. -/
theorem mkQ_eq_iff_projectivization_mk_eq (p q : EuclideanSpace ℝ (Fin d)) (hne : p ≠ q)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    ℓ.submodule.mkQ p = ℓ.submodule.mkQ q ↔
      Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hne.symm) = ℓ := by
  induction ℓ using Projectivization.ind with
  | h u hu =>
    rw [Projectivization.submodule_mk, eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
      Submodule.ker_mkQ, Submodule.mem_span_singleton, Projectivization.mk_eq_mk_iff']

end ProjectionCounts

/-! ### Secant Directions and Singly-Determined Directions -/

section Secants

variable {d : ℕ}

/-- The finite set of projective directions $\mathrm{span}(q - p) \in \mathbb{P}(\mathbb{R}^d)$
determined by ordered pairs of distinct points $p \neq q$ in $S$. -/
noncomputable def secantDirections (S : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact S.offDiag.attach.image fun pq ↦
    Projectivization.mk ℝ (pq.val.2 - pq.val.1)
      (sub_ne_zero.mpr (Finset.mem_offDiag.mp pq.property).2.2.symm)

/-- Definitional unfolding of `EuclideanGeometry.secantDirections`. -/
theorem secantDirections_def (S : Finset (EuclideanSpace ℝ (Fin d))) :
    secantDirections S = by
      classical
      exact S.offDiag.attach.image fun pq ↦
        Projectivization.mk ℝ (pq.val.2 - pq.val.1)
          (sub_ne_zero.mpr (Finset.mem_offDiag.mp pq.property).2.2.symm) :=
  rfl

/-- Membership characterization for `EuclideanGeometry.secantDirections`. -/
@[simp, grind =]
theorem mem_secantDirections_iff {S : Finset (EuclideanSpace ℝ (Fin d))}
    {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))} :
    ℓ ∈ secantDirections S ↔
      ∃ p ∈ S, ∃ q ∈ S, ∃ hne : p ≠ q,
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hne.symm) = ℓ := by
  classical
  simp only [secantDirections, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq, hne⟩, rfl⟩
    exact ⟨p, hp, q, hq, hne, rfl⟩
  · rintro ⟨p, hp, q, hq, hne, rfl⟩
    exact ⟨p, q, ⟨hp, hq, hne⟩, rfl⟩

/-- For any non-secant direction $\ell \notin \mathrm{secantDirections}(S)$, every point of $S$
lies on a distinct affine line parallel to $\ell$, so the line projection count equals $|S|$. -/
theorem lineProjectionCount_eq_card_of_notMem_secantDirections
    {S : Finset (EuclideanSpace ℝ (Fin d))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))}
    (hℓ : ℓ ∉ secantDirections S) :
    lineProjectionCount S ℓ = S.card := by
  rw [lineProjectionCount_def, ← Set.ncard_coe_finset S]
  refine Set.InjOn.ncard_image fun p hp q hq hpq ↦ ?_
  by_contra hne
  exact hℓ (mem_secantDirections_iff.mpr
    ⟨p, hp, q, hq, hne, (mkQ_eq_iff_projectivization_mk_eq p q hne ℓ).mp hpq⟩)

/-- A direction $\ell \in \mathbb{P}(\mathbb{R}^d)$ is *singly determined* by $S$ if there is a
unique unordered pair $\{p, q\} \subseteq S$ of distinct points whose difference spans $\ell$. -/
def SinglyDetermines (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) : Prop := by
  classical
  exact ∃ p ∈ S, ∃ q ∈ S, ∃ hne : p ≠ q,
    Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hne.symm) = ℓ ∧
    ∀ p' ∈ S, ∀ q' ∈ S, ∀ hne' : p' ≠ q',
      Projectivization.mk ℝ (q' - p') (sub_ne_zero.mpr hne'.symm) = ℓ →
        ({p', q'} : Finset _) = {p, q}

/-- Definitional unfolding of `EuclideanGeometry.SinglyDetermines`. -/
theorem singlyDetermines_def (S : Finset (EuclideanSpace ℝ (Fin d)))
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    SinglyDetermines S ℓ = by
      classical
      exact ∃ p ∈ S, ∃ q ∈ S, ∃ hne : p ≠ q,
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hne.symm) = ℓ ∧
        ∀ p' ∈ S, ∀ q' ∈ S, ∀ hne' : p' ≠ q',
          Projectivization.mk ℝ (q' - p') (sub_ne_zero.mpr hne'.symm) = ℓ →
            ({p', q'} : Finset _) = {p, q} :=
  rfl

private theorem finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have ha := (h a).mp (Or.inl rfl)
    have hb := (h b).mp (Or.inr rfl)
    have hc := (h c).mpr (Or.inl rfl)
    have hd := (h d).mpr (Or.inr rfl)
    tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> tauto

/-- Decidable-instance-free characterization of `EuclideanGeometry.SinglyDetermines`. -/
theorem singlyDetermines_iff {S : Finset (EuclideanSpace ℝ (Fin d))}
    {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))} :
    SinglyDetermines S ℓ ↔
      ∃ p ∈ S, ∃ q ∈ S, ∃ hne : p ≠ q,
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hne.symm) = ℓ ∧
        ∀ p' ∈ S, ∀ q' ∈ S, ∀ hne' : p' ≠ q',
          Projectivization.mk ℝ (q' - p') (sub_ne_zero.mpr hne'.symm) = ℓ →
            (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  classical
  simp only [singlyDetermines_def, finset_pair_eq_pair_iff]

end Secants

/-! ### All-Even and Line-All-Even Sets -/

section AllEvenPredicates

variable {d : ℕ}

/-- A finite point set $S \subset \mathbb{R}^d$ is *all-even* if $S$ is nonempty and for every
projective direction $\ell \in \mathbb{P}(\mathbb{R}^d)$, the number of affine hyperplanes
orthogonal to $\ell$ meeting $S$ is even. -/
def IsAllEven (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Nonempty ∧ ∀ ℓ, Even (planeProjectionCount S ℓ)

/-- Definitional unfolding of `EuclideanGeometry.IsAllEven`. -/
theorem isAllEven_def (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsAllEven S = (S.Nonempty ∧ ∀ ℓ, Even (planeProjectionCount S ℓ)) :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsAllEven`. -/
theorem isAllEven_iff {S : Finset (EuclideanSpace ℝ (Fin d))} :
    IsAllEven S ↔ S.Nonempty ∧ ∀ ℓ, Even (planeProjectionCount S ℓ) :=
  Iff.rfl

/-- Every all-even point set is nonempty. -/
theorem IsAllEven.nonempty {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsAllEven S) :
    S.Nonempty :=
  hS.1

/-- A finite point set $S \subset \mathbb{R}^d$ is *line-all-even* if $S$ is nonempty and for
every projective direction $\ell \in \mathbb{P}(\mathbb{R}^d)$, the number of affine lines
parallel to $\ell$ meeting $S$ is even. -/
def IsLineAllEven (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.Nonempty ∧ ∀ ℓ, Even (lineProjectionCount S ℓ)

/-- Definitional unfolding of `EuclideanGeometry.IsLineAllEven`. -/
theorem isLineAllEven_def (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsLineAllEven S = (S.Nonempty ∧ ∀ ℓ, Even (lineProjectionCount S ℓ)) :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsLineAllEven`. -/
theorem isLineAllEven_iff {S : Finset (EuclideanSpace ℝ (Fin d))} :
    IsLineAllEven S ↔ S.Nonempty ∧ ∀ ℓ, Even (lineProjectionCount S ℓ) :=
  Iff.rfl

/-- Every line-all-even point set is nonempty. -/
theorem IsLineAllEven.nonempty {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsLineAllEven S) :
    S.Nonempty :=
  hS.1

end AllEvenPredicates

/-! ### Canonical Isometric Embedding of the Plane -/

section PlanarEmbedding

/-- Canonical linear isometric embedding $\mathbb{R}^2 \hookrightarrow \mathbb{R}^d$ for
$d \ge 2$, sending $(x_0, x_1)$ to $x_0 e_0 + x_1 e_1$. -/
noncomputable def embedFinTwo {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun := fun x ↦
        x 0 • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          x 1 • EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ)
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  norm_map' := fun x ↦ by
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ)
    have hinner : ⟪e₀, e₁⟫ = 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp [e₁]
    have hn0 : ‖e₀‖ = 1 := by simp [e₀]
    have hn1 : ‖e₁‖ = 1 := by simp [e₁]
    change ‖x 0 • e₀ + x 1 • e₁‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, hinner, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      hn0, hn1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Definitional unfolding of `EuclideanGeometry.embedFinTwo`. -/
theorem embedFinTwo_def {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin 2)) :
    embedFinTwo hd x =
      x 0 • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        x 1 • EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ) :=
  rfl

theorem embedFinTwo_apply {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin 2)) :
    embedFinTwo hd x =
      x 0 • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        x 1 • EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ) :=
  rfl

@[simp]
theorem embedFinTwo_apply_zero {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin 2)) :
    (embedFinTwo hd x) ⟨0, by omega⟩ = x 0 := by
  simp [embedFinTwo_apply]

@[simp]
theorem embedFinTwo_apply_one {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin 2)) :
    (embedFinTwo hd x) ⟨1, hd⟩ = x 1 := by
  simp [embedFinTwo_apply]

/-- All coordinates of `embedFinTwo hd x` at indices `i ≥ 2` vanish. -/
theorem embedFinTwo_apply_of_two_le {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin 2))
    {i : Fin d} (hi : 2 ≤ (i : ℕ)) :
    (embedFinTwo hd x) i = 0 := by
  have h0 : (⟨0, by omega⟩ : Fin d) ≠ i := by simp [Fin.ext_iff]; omega
  have h1 : (⟨1, hd⟩ : Fin d) ≠ i := by simp [Fin.ext_iff]; omega
  simp [embedFinTwo_apply, h0, h1]

end PlanarEmbedding

/-! ### Admissible Height Functions, Spatial Lifts, and Height-Rigidity -/

section HeightRigidity

/-- A height function $z \colon A \to \mathbb{R}$ on a finite planar set $A \subset \mathbb{R}^2$
is *admissible* if whenever two secants satisfy $q - p = c(s - r)$ for $c \neq 0$, their height
differences satisfy $z(q) - z(p) = c(z(s) - z(r))$. -/
def IsAdmissibleHeight (A : Finset (EuclideanSpace ℝ (Fin 2))) (z : A → ℝ) : Prop :=
  ∀ (p q r s : A) (c : ℝ),
    c ≠ 0 → (q : EuclideanSpace ℝ (Fin 2)) - p = c • ((s : EuclideanSpace ℝ (Fin 2)) - r) →
      z q - z p = c * (z s - z r)

/-- Definitional unfolding of `EuclideanGeometry.IsAdmissibleHeight`. -/
theorem isAdmissibleHeight_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (z : A → ℝ) :
    IsAdmissibleHeight A z =
      ∀ (p q r s : A) (c : ℝ),
        c ≠ 0 → (q : EuclideanSpace ℝ (Fin 2)) - p = c • ((s : EuclideanSpace ℝ (Fin 2)) - r) →
          z q - z p = c * (z s - z r) :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsAdmissibleHeight`. -/
@[simp, grind =]
theorem isAdmissibleHeight_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} :
    IsAdmissibleHeight A z ↔
      ∀ (p q r s : A) (c : ℝ),
        c ≠ 0 → (q : EuclideanSpace ℝ (Fin 2)) - p = c • ((s : EuclideanSpace ℝ (Fin 2)) - r) →
          z q - z p = c * (z s - z r) :=
  Iff.rfl

/-- Explicit membership characterization of `EuclideanGeometry.IsAdmissibleHeight` requiring
distinct endpoints $p \neq q$ and $r \neq s$. -/
theorem isAdmissibleHeight_iff_mem {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} :
    IsAdmissibleHeight A z ↔
      ∀ p (hp : p ∈ A) q (hq : q ∈ A) r (hr : r ∈ A) s (hs : s ∈ A),
        p ≠ q → r ≠ s → ∀ c : ℝ, c ≠ 0 → q - p = c • (s - r) →
          z ⟨q, hq⟩ - z ⟨p, hp⟩ = c * (z ⟨s, hs⟩ - z ⟨r, hr⟩) := by
  constructor
  · intro hz p hp q hq r hr s hs _ _ c hc hvec
    exact hz ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨s, hs⟩ c hc hvec
  · intro hz ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨s, hs⟩ c hc hvec
    by_cases hpq : p = q
    · subst hpq
      have hsr : s = r := by
        by_contra hne
        have hzero : c • (s - r) = 0 := by simpa using hvec.symm
        rcases smul_eq_zero.mp hzero with rfl | hsub
        · exact hc rfl
        · exact hne (sub_eq_zero.mp hsub)
      subst hsr
      simp
    · have hrs : r ≠ s := by
        rintro rfl
        have hsub : q - p = 0 := by simpa using hvec
        exact hpq (sub_eq_zero.mp hsub).symm
      exact hz p hp q hq r hr s hs hpq hrs c hc hvec

/-- Lift a planar point $a = (a_0, a_1) \in \mathbb{R}^2$ and height $t \in \mathbb{R}$ to
$(a_0, a_1, t) \in \mathbb{R}^3$. -/
noncomputable def liftPoint (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a 0, a 1, t]

/-- Definitional unfolding of `EuclideanGeometry.liftPoint`. -/
theorem liftPoint_def (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftPoint a t = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a 0, a 1, t] :=
  rfl

@[simp]
theorem liftPoint_apply_zero (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftPoint a t 0 = a 0 :=
  rfl

@[simp]
theorem liftPoint_apply_one (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftPoint a t 1 = a 1 :=
  rfl

@[simp]
theorem liftPoint_apply_two (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    liftPoint a t 2 = t :=
  rfl

/-- Injectivity of `EuclideanGeometry.liftPoint` in both the planar point and the height. -/
theorem liftPoint_injective {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ}
    (h : liftPoint a₁ t₁ = liftPoint a₂ t₂) : a₁ = a₂ ∧ t₁ = t₂ := by
  have h0 : liftPoint a₁ t₁ 0 = liftPoint a₂ t₂ 0 := congrArg (· 0) h
  have h1 : liftPoint a₁ t₁ 1 = liftPoint a₂ t₂ 1 := congrArg (· 1) h
  have h2 : liftPoint a₁ t₁ 2 = liftPoint a₂ t₂ 2 := congrArg (· 2) h
  simp only [liftPoint_apply_zero, liftPoint_apply_one, liftPoint_apply_two] at h0 h1 h2
  refine ⟨?_, h2⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The spatial lift $\widetilde{A}_z = \{(a, z(a)) \mid a \in A\} \subset \mathbb{R}^3$ of a
finite planar set $A \subset \mathbb{R}^2$ along a height function $z \colon A \to \mathbb{R}$. -/
noncomputable def liftPointSet (A : Finset (EuclideanSpace ℝ (Fin 2))) (z : A → ℝ) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  A.attach.map
    ⟨fun a : A ↦ liftPoint a.val (z a), fun _ _ hab ↦ Subtype.ext (liftPoint_injective hab).1⟩

/-- Definitional unfolding of `EuclideanGeometry.liftPointSet`. -/
theorem liftPointSet_def (A : Finset (EuclideanSpace ℝ (Fin 2))) (z : A → ℝ) :
    liftPointSet A z =
      A.attach.map
        ⟨fun a : A ↦ liftPoint a.val (z a),
          fun _ _ hab ↦ Subtype.ext (liftPoint_injective hab).1⟩ :=
  rfl

/-- Membership characterization for `EuclideanGeometry.liftPointSet`. -/
@[simp, grind =]
theorem mem_liftPointSet_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ liftPointSet A z ↔
      ∃ (a : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ A), liftPoint a (z ⟨a, ha⟩) = p := by
  simp only [liftPointSet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  rfl

@[simp]
theorem card_liftPointSet (A : Finset (EuclideanSpace ℝ (Fin 2))) (z : A → ℝ) :
    (liftPointSet A z).card = A.card := by
  rw [liftPointSet_def, Finset.card_map, Finset.card_attach]

@[simp]
theorem liftPointSet_nonempty {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : A → ℝ} :
    (liftPointSet A z).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    rcases mem_liftPointSet_iff.mp hp with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨liftPoint a (z ⟨a, ha⟩), mem_liftPointSet_iff.mpr ⟨a, ha, rfl⟩⟩

/-- A finite planar set $A \subset \mathbb{R}^2$ is *height-rigid* if every admissible height
function $z \colon A \to \mathbb{R}$ is the restriction to $A$ of an affine function
$f \colon \mathbb{R}^2 \to \mathbb{R}$. -/
def IsHeightRigid (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ z : A → ℝ, IsAdmissibleHeight A z →
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ a : A, z a = f a

/-- Definitional unfolding of `EuclideanGeometry.IsHeightRigid`. -/
theorem isHeightRigid_def (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsHeightRigid A =
      ∀ z : A → ℝ, IsAdmissibleHeight A z →
        ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ a : A, z a = f a :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsHeightRigid`. -/
@[simp, grind =]
theorem isHeightRigid_iff {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHeightRigid A ↔
      ∀ z : A → ℝ, IsAdmissibleHeight A z →
        ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ a : A, z a = f a :=
  Iff.rfl

/-- Coordinate characterization of `EuclideanGeometry.IsHeightRigid` in terms of affine
functions $z(x, y) = \alpha x + \beta y + \gamma$. -/
theorem isHeightRigid_iff_exists_coords {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHeightRigid A ↔
      ∀ z : A → ℝ, IsAdmissibleHeight A z →
        ∃ α β γ : ℝ, ∀ a : A,
          z a =
            α * (a : EuclideanSpace ℝ (Fin 2)) 0 +
              β * (a : EuclideanSpace ℝ (Fin 2)) 1 + γ := by
  refine forall₂_congr fun z _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    refine ⟨f.linear (EuclideanSpace.single (0 : Fin 2) 1),
      f.linear (EuclideanSpace.single (1 : Fin 2) 1), f 0, fun a ↦ ?_⟩
    have ha : (a : EuclideanSpace ℝ (Fin 2)) =
        ((a : EuclideanSpace ℝ (Fin 2)) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (a : EuclideanSpace ℝ (Fin 2)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +ᵥ
          (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hf a, ha, AffineMap.map_vadd, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, vadd_eq_add]
    ring
  · rintro ⟨α, β, γ, hcoords⟩
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ α * x 0 + β * x 1
        map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    refine ⟨L.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) γ, fun a ↦ ?_⟩
    simp [L, hcoords a]

end HeightRigidity

/-! ### Canonical Open Conjectures in $\mathbb{R}^3$ -/

section OpenConjectures

/-- **Seoane-Sepúlveda Conjecture** (weak all-even conjecture in $\mathbb{R}^3$, 2026):
there exists no finite nonempty all-even point set in $\mathbb{R}^3$; equivalently, for every
finite nonempty $S \subset \mathbb{R}^3$, there exists a projective direction
$\ell \in \mathbb{P}(\mathbb{R}^3)$ whose orthogonal hyperplane projection count on $S$ is odd. -/
def SeoaneSepulvedaConjecture : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), ¬ IsAllEven S

/-- Definitional unfolding of `EuclideanGeometry.SeoaneSepulvedaConjecture`. -/
theorem seoaneSepulvedaConjecture_def :
    SeoaneSepulvedaConjecture = ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), ¬ IsAllEven S :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.SeoaneSepulvedaConjecture`. -/
theorem seoaneSepulvedaConjecture_iff :
    SeoaneSepulvedaConjecture ↔ ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), ¬ IsAllEven S :=
  Iff.rfl

/-- **Kalmanovich--Nivasch Line-All-Even Conjecture** (strong line-all-even conjecture in
$\mathbb{R}^3$, 2026): there exists no finite line-all-even point set $S \subset \mathbb{R}^3$
that affinely spans $\mathbb{R}^3$. -/
def KalmanovichNivaschLineConjecture : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
    affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ → ¬ IsLineAllEven S

/-- Definitional unfolding of `EuclideanGeometry.KalmanovichNivaschLineConjecture`. -/
theorem kalmanovichNivaschLineConjecture_def :
    KalmanovichNivaschLineConjecture =
      ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ → ¬ IsLineAllEven S :=
  rfl

/-- Equivalence unfolding of `EuclideanGeometry.KalmanovichNivaschLineConjecture`. -/
theorem kalmanovichNivaschLineConjecture_iff :
    KalmanovichNivaschLineConjecture ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ → ¬ IsLineAllEven S :=
  Iff.rfl

end OpenConjectures

end EuclideanGeometry
