module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tropical Permanents, Coherent Matching Fields, and Pointed Extensions

Foundational theory of max-plus tropical permanents, tropically non-singular and generic matrices,
pointed augmentations, matching fields, coherent matching fields, and pointed coherent matching
fields over `WithBot ℝ`.

## Main definitions

- `PaperLib.RowSubset`, `PaperLib.MatchingField`: `r`-element row subsets of `Fin n` and matching
  fields of type `(n, r)`.
- `PaperLib.Matrix.tropPerm`, `PaperLib.Matrix.IsTropNonsingular`,
  `PaperLib.Matrix.IsTropGeneric`, `PaperLib.Matrix.tropOne`, `PaperLib.Matrix.pointedAugment`:
  max-plus tropical permanent, tropical non-singularity, generic matrices, and pointed augmentation.
- `PaperLib.MatchingField.edges`, `PaperLib.MatchingField.matchingWeight`,
  `PaperLib.MatchingField.IsRealizedBy`, `PaperLib.MatchingField.IsCoherent`,
  `PaperLib.MatchingField.coherentMatchingFields`, `PaperLib.MatchingField.IsPointed`,
  `PaperLib.MatchingField.pointedCoherentMatchingFields`,
  `PaperLib.MatchingField.matchingFieldOfGeneric`, `PaperLib.MatchingField.countMatrix`,
  `PaperLib.MatchingField.support`, `PaperLib.MatchingField.colSupport`.

## Main results

- `PaperLib.MatchingField.exists_mem_open_forall_affine_ne_zero`: finite hyperplane avoidance in
  nonempty open sets of `ι → ℝ`.
- `PaperLib.Matrix.isTropGeneric_pointedAugment_iff`,
  `PaperLib.Matrix.pointedAugment_bottom_ne_bot`: genericity of pointed augmentations via square
  submatrices.
- `PaperLib.MatchingField.isTropGeneric_iff_exists_isRealizedBy`,
  `PaperLib.MatchingField.exists_real_realizing_of_isCoherent`,
  `PaperLib.MatchingField.isPointed_add_iff_exists_pointedAugment`: equivalence with generic
  matrices, finite-weight realization, and pointed augmentation characterization.
- `PaperLib.MatchingField.countMatrix_row_sum`, `PaperLib.MatchingField.countMatrix_col_sum`,
  `PaperLib.MatchingField.countMatrix_injOn_isCoherent`,
  `PaperLib.MatchingField.card_coherentMatchingFields_le`: edge-count matrix injectivity and
  transportation-polytope upper bound.
- `PaperLib.MatchingField.card_pointedCoherentMatchingFields_le`,
  `PaperLib.MatchingField.card_coherentMatchingFields_le_pointed_add`,
  `PaperLib.MatchingField.card_colSupport_eq`: inclusion chain and Sturmfels–Zelevinsky exact
  column-support size `n - r + 1`.

## References

- B. Sturmfels and A. Zelevinsky, *Maximal minors and their leading terms*, Adv. Math. **98**
  (1993), no. 1, 65–112, doi:10.1006/aima.1993.1013.
- M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. **9** (2004), 1–27,
  doi:10.4171/dm/154.
- A. Fink and F. Rincón, *Stiefel tropical linear spaces*, J. Combin. Theory Ser. A **135**
  (2015), 291–331, doi:10.1016/j.jcta.2015.06.001.
- A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106, doi:10.1093/imrn/rnn153.
-/

public section

open scoped BigOperators

namespace PaperLib

/-- The finite subtype of `r`-element row subsets of `Fin n`. -/
abbrev RowSubset (n r : ℕ) := { I : Finset (Fin n) // I.card = r }

/-- A matching field of type `(n, r)` assigns to each `r`-element subset `I ⊆ Fin n` a permutation
of `Fin r`, encoding a perfect matching between the sorted rows of `I` and the columns `Fin r`. -/
abbrev MatchingField (n r : ℕ) := RowSubset n r → Equiv.Perm (Fin r)

private lemma castAdd_ne_natAdd {r n : ℕ} (a : Fin r) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd r b := fun h ↦ by
  have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

private lemma fin_add_cases_exists {r n : ℕ} (x : Fin (r + n)) :
    (∃ a : Fin r, x = Fin.castAdd n a) ∨ (∃ b : Fin n, x = Fin.natAdd r b) :=
  Fin.addCases (m := r) (n := n) (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩) x

/-! ### Finite Hyperplane Avoidance -/

namespace MatchingField

/-- Every nonempty open subset of `ι → ℝ` (for finite `ι`) contains a point avoiding finitely many
proper affine hyperplanes. -/
theorem exists_mem_open_forall_affine_ne_zero {ι : Type*} [Fintype ι] {O : Set (ι → ℝ)}
    (hO : IsOpen O) (hOne : O.Nonempty) {m : ℕ} (c : Fin m → (ι → ℝ)) (hc : ∀ a, c a ≠ 0)
    (b : Fin m → ℝ) :
    ∃ x ∈ O, ∀ a : Fin m, (∑ i : ι, c a i * x i) + b a ≠ 0 := by
  classical
  induction m generalizing O with
  | zero => obtain ⟨x, hx⟩ := hOne; exact ⟨x, hx, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
    let f : (ι → ℝ) → ℝ := fun x ↦ (∑ i : ι, c 0 i * x i) + b 0
    have hf_cont : Continuous f :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (continuous_apply i)).add continuous_const
    let O' : Set (ι → ℝ) := O ∩ {x | f x ≠ 0}
    have hO' : IsOpen O' := hO.inter (isOpen_ne.preimage hf_cont)
    have hO'ne : O'.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hOne
      by_cases hfx : f x₀ ≠ 0
      · exact ⟨x₀, hx₀, hfx⟩
      · push Not at hfx
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, c 0 i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hc 0 (funext hall)
        let g : ℝ → (ι → ℝ) := fun t ↦ x₀ + Pi.single i₀ t
        have hg_cont : Continuous g := continuous_pi fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; dsimp [g]; simp only [Pi.single_eq_same]
            exact continuous_const.add continuous_id
          · dsimp [g]; simp only [Pi.single_eq_of_ne hj, add_zero]; exact continuous_const
        obtain ⟨δ, hδpos, hδball⟩ :=
          Metric.isOpen_iff.mp (hO.preimage hg_cont) 0 (by simpa [g] using hx₀)
        have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith
        refine ⟨g (δ / 2), hδball ht_mem, ?_⟩
        change f (g (δ / 2)) ≠ 0
        have hval : f (g (δ / 2)) = f x₀ + c 0 i₀ * (δ / 2) := by
          simp only [f, g, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          have hsingle : ∑ i : ι, c 0 i * (Pi.single i₀ (δ / 2) : ι → ℝ) i = c 0 i₀ * (δ / 2) := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          linarith
        rw [hval, hfx, zero_add]
        exact mul_ne_zero hi₀ (ne_of_gt (half_pos hδpos))
    obtain ⟨x, ⟨hxO, hx0⟩, hxsucc⟩ :=
      ih hO' hO'ne (fun a ↦ c a.succ) (fun a ↦ hc a.succ) (fun a ↦ b a.succ)
    exact ⟨x, hxO, Fin.forall_fin_succ.mpr ⟨hx0, hxsucc⟩⟩

end MatchingField

/-! ### Tropical Permanent, Non-singularity, Generic Matrices, and Pointed Augmentation -/

namespace Matrix

/-- The max-plus tropical permanent of a square matrix over `WithBot ℝ`. -/
def tropPerm {q : Type*} [Fintype q] [DecidableEq q] (A : Matrix q q (WithBot ℝ)) : WithBot ℝ :=
  Finset.univ.sup fun σ : Equiv.Perm q ↦ ∑ i : q, A i (σ i)

theorem tropPerm_def {q : Type*} [Fintype q] [DecidableEq q] (A : Matrix q q (WithBot ℝ)) :
    tropPerm A = Finset.univ.sup fun σ : Equiv.Perm q ↦ ∑ i : q, A i (σ i) := by rfl

/-- Every permutation weight is bounded above by the tropical permanent. -/
theorem le_tropPerm {q : Type*} [Fintype q] [DecidableEq q] (A : Matrix q q (WithBot ℝ))
    (σ : Equiv.Perm q) : ∑ i : q, A i (σ i) ≤ tropPerm A :=
  Finset.le_sup (f := fun τ : Equiv.Perm q ↦ ∑ i : q, A i (τ i)) (Finset.mem_univ σ)

/-- The tropical permanent is bounded above by `x` if and only if every permutation weight is. -/
theorem tropPerm_le_iff {q : Type*} [Fintype q] [DecidableEq q] (A : Matrix q q (WithBot ℝ))
    {x : WithBot ℝ} : tropPerm A ≤ x ↔ ∀ σ : Equiv.Perm q, ∑ i : q, A i (σ i) ≤ x := by
  simp [tropPerm]

/-- If every permutation weight is at most `x`, then `tropPerm A ≤ x`. -/
theorem tropPerm_le {q : Type*} [Fintype q] [DecidableEq q] (A : Matrix q q (WithBot ℝ))
    {x : WithBot ℝ} (h : ∀ σ : Equiv.Perm q, ∑ i : q, A i (σ i) ≤ x) : tropPerm A ≤ x :=
  (tropPerm_le_iff A).mpr h

/-- A square matrix over `WithBot ℝ` is tropically non-singular if its tropical permanent is finite
and attained by a unique permutation. -/
class IsTropNonsingular {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q q (WithBot ℝ)) : Prop where
  /-- There exists a unique finite maximizer among all permutations. -/
  exists_unique_max :
    ∃ σ : Equiv.Perm q, (∑ i : q, A i (σ i)) ≠ ⊥ ∧
      ∀ τ : Equiv.Perm q, τ ≠ σ → ∑ i : q, A i (τ i) < ∑ i : q, A i (σ i)

/-- Characterization of tropical non-singularity. -/
theorem isTropNonsingular_iff {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q q (WithBot ℝ)) :
    IsTropNonsingular A ↔
      ∃ σ : Equiv.Perm q, (∑ i : q, A i (σ i)) ≠ ⊥ ∧
        ∀ τ : Equiv.Perm q, τ ≠ σ → ∑ i : q, A i (τ i) < ∑ i : q, A i (σ i) :=
  ⟨fun h ↦ h.exists_unique_max, fun h ↦ ⟨h⟩⟩

/-- If `σ` strictly maximizes permutation weights, then `tropPerm A` equals the weight of `σ`. -/
theorem tropPerm_eq_of_isTropNonsingular {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q (WithBot ℝ)} {σ : Equiv.Perm q}
    (hmax : ∀ τ : Equiv.Perm q, τ ≠ σ → ∑ i : q, A i (τ i) < ∑ i : q, A i (σ i)) :
    tropPerm A = ∑ i : q, A i (σ i) :=
  le_antisymm (tropPerm_le A fun τ ↦ if h : τ = σ then h ▸ le_rfl else le_of_lt (hmax τ h))
    (le_tropPerm A σ)

/-- A tropically non-singular matrix has finite tropical permanent. -/
theorem IsTropNonsingular.tropPerm_ne_bot {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q (WithBot ℝ)} (hA : IsTropNonsingular A) : tropPerm A ≠ ⊥ := by
  obtain ⟨σ, hfin, hmax⟩ := hA.exists_unique_max
  rwa [tropPerm_eq_of_isTropNonsingular hmax]

/-- Uniqueness of the maximizing permutation for a tropically non-singular matrix. -/
theorem IsTropNonsingular.eq_of_tropPerm_eq {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q (WithBot ℝ)} (hA : IsTropNonsingular A) {σ₁ σ₂ : Equiv.Perm q}
    (h₁ : ∑ i : q, A i (σ₁ i) = tropPerm A) (h₂ : ∑ i : q, A i (σ₂ i) = tropPerm A) :
    σ₁ = σ₂ := by
  obtain ⟨σ, _, hmax⟩ := hA.exists_unique_max
  have hperm := tropPerm_eq_of_isTropNonsingular hmax
  have heq : ∀ τ, ∑ i : q, A i (τ i) = tropPerm A → τ = σ := fun τ hτ ↦ by
    by_contra hne; exact absurd (hτ.trans hperm) (ne_of_lt (hmax τ hne))
  exact (heq σ₁ h₁).trans (heq σ₂ h₂).symm

/-- Reindexing rows and columns by equivalences preserves tropical non-singularity. -/
theorem isTropNonsingular_submatrix_equiv {q₁ q₂ : Type*} [Fintype q₁] [DecidableEq q₁]
    [Fintype q₂] [DecidableEq q₂] (A : Matrix q₂ q₂ (WithBot ℝ)) (e₁ e₂ : q₁ ≃ q₂) :
    IsTropNonsingular (A.submatrix e₁ e₂) ↔ IsTropNonsingular A := by
  rw [isTropNonsingular_iff, isTropNonsingular_iff]
  let conj : Equiv.Perm q₁ ≃ Equiv.Perm q₂ :=
    { toFun := fun σ ↦ e₁.symm.trans (σ.trans e₂)
      invFun := fun τ ↦ e₁.trans (τ.trans e₂.symm)
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext y; simp }
  have hwt : ∀ σ : Equiv.Perm q₁,
      ∑ i : q₁, A (e₁ i) (e₂ (σ i)) = ∑ j : q₂, A j (conj σ j) := fun σ ↦
    Fintype.sum_equiv e₁ _ _ fun i ↦ by simp [conj]
  constructor
  · rintro ⟨σ, hfin, hmax⟩
    refine ⟨conj σ, by rwa [← hwt σ], fun τ hne ↦ ?_⟩
    simpa [hwt] using hmax (conj.symm τ)
      (fun h ↦ hne (by simpa [h] using (conj.apply_symm_apply τ).symm))
  · rintro ⟨τ, hfin, hmax⟩
    refine ⟨conj.symm τ, by simpa [hwt] using hfin, fun σ hne ↦ ?_⟩
    simpa [hwt] using hmax (conj σ)
      (fun h ↦ hne (by simpa [h] using (conj.symm_apply_apply σ).symm))

/-- An `n × r` matrix over `WithBot ℝ` is tropically generic if every `r × r` row-submatrix is
tropically non-singular. -/
@[expose] def IsTropGeneric {n r : ℕ} (A : Matrix (Fin n) (Fin r) (WithBot ℝ)) : Prop :=
  ∀ (I : Finset (Fin n)) (hI : I.card = r),
    IsTropNonsingular (A.submatrix (I.orderEmbOfFin hI) id)

theorem isTropGeneric_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    IsTropGeneric A ↔
      ∀ (I : Finset (Fin n)) (hI : I.card = r),
        IsTropNonsingular (A.submatrix (I.orderEmbOfFin hI) id) := Iff.rfl

/-- The `r × r` tropical identity matrix, with `0` on the diagonal and `⊥` off the diagonal. -/
def tropOne (r : ℕ) : Matrix (Fin r) (Fin r) (WithBot ℝ) :=
  Matrix.of fun i j ↦ if i = j then ((0 : ℝ) : WithBot ℝ) else ⊥

@[simp]
theorem tropOne_apply (r : ℕ) (i j : Fin r) :
    tropOne r i j = if i = j then ((0 : ℝ) : WithBot ℝ) else ⊥ := by rfl

/-- The tropical identity matrix is tropically non-singular. -/
theorem isTropNonsingular_tropOne (r : ℕ) : IsTropNonsingular (tropOne r) := by
  rw [isTropNonsingular_iff]
  refine ⟨1, by simp, fun τ hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, τ i ≠ i := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  have hbot : ∑ i : Fin r, tropOne r i (τ i) = ⊥ :=
    WithBot.sum_eq_bot_iff.mpr ⟨i₀, Finset.mem_univ i₀, by simp [tropOne_apply, hi₀.symm]⟩
  rw [hbot]; simp

/-- The pointed augmentation of `B : Matrix (Fin n) (Fin r) (WithBot ℝ)` places `tropOne r` in the
top `r` rows and `B` in the bottom `n` rows. -/
def pointedAugment {n r : ℕ} (B : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    Matrix (Fin (r + n)) (Fin r) (WithBot ℝ) :=
  Matrix.of fun i j ↦ Fin.addCases (fun a ↦ tropOne r a j) (fun b ↦ B b j) i

theorem pointedAugment_def {n r : ℕ} (B : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    pointedAugment B =
      Matrix.of fun i j ↦ Fin.addCases (fun a ↦ tropOne r a j) (fun b ↦ B b j) i := by rfl

@[simp]
theorem pointedAugment_castAdd {n r : ℕ} (B : Matrix (Fin n) (Fin r) (WithBot ℝ))
    (a : Fin r) (j : Fin r) : pointedAugment B (Fin.castAdd n a) j = tropOne r a j := by
  simp [pointedAugment]

@[simp]
theorem pointedAugment_natAdd {n r : ℕ} (B : Matrix (Fin n) (Fin r) (WithBot ℝ))
    (b : Fin n) (j : Fin r) : pointedAugment B (Fin.natAdd r b) j = B b j := by
  simp [pointedAugment]

private lemma perm_sum_of_fix_inl {α β : Type*} [Finite β] (σ : Equiv.Perm (α ⊕ β))
    (hfix : ∀ a : α, σ (Sum.inl a) = Sum.inl a) :
    ∃ τ : Equiv.Perm β, σ = Equiv.sumCongr (Equiv.refl α) τ := by
  have hinr : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := fun b ↦ by
    cases h : σ (Sum.inr b) with
    | inl a => exact absurd (σ.injective (h.trans (hfix a).symm)) (by simp)
    | inr b' => exact ⟨b', rfl⟩
  let τ : Equiv.Perm β :=
    Equiv.ofBijective (fun b ↦ Classical.choose (hinr b))
      ((Finite.injective_iff_bijective).mp fun b₁ b₂ heq ↦
        Sum.inr.inj (σ.injective (by
          rw [Classical.choose_spec (hinr b₁), Classical.choose_spec (hinr b₂), heq])))
  refine ⟨τ, Equiv.ext fun x ↦ ?_⟩
  cases x with
  | inl a => exact hfix a
  | inr b => exact Classical.choose_spec (hinr b)

private theorem isTropNonsingular_sum_block {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α ⊕ β) (α ⊕ β) (WithBot ℝ))
    (h11 : ∀ a a', M (Sum.inl a) (Sum.inl a') = if a = a' then ((0 : ℝ) : WithBot ℝ) else ⊥)
    (h12 : ∀ a b, M (Sum.inl a) (Sum.inr b) = ⊥) :
    IsTropNonsingular M ↔ IsTropNonsingular (M.submatrix Sum.inr Sum.inr) := by
  have hfix : ∀ σ : Equiv.Perm (α ⊕ β), (∑ x, M x (σ x)) ≠ ⊥ →
      ∀ a : α, σ (Sum.inl a) = Sum.inl a := fun σ hfin a ↦ by
    have ha : M (Sum.inl a) (σ (Sum.inl a)) ≠ ⊥ := fun hbot ↦
      hfin (WithBot.sum_eq_bot_iff.mpr ⟨Sum.inl a, Finset.mem_univ _, hbot⟩)
    cases hσ : σ (Sum.inl a) with
    | inl a' =>
      rw [hσ, h11] at ha
      by_cases heq : a = a'
      · rw [heq]
      · simp [heq] at ha
    | inr b => rw [hσ, h12] at ha; exact absurd rfl ha
  have hsum_congr : ∀ τ : Equiv.Perm β,
      ∑ x : α ⊕ β, M x ((Equiv.sumCongr (Equiv.refl α) τ) x) =
        ∑ b : β, M.submatrix Sum.inr Sum.inr b (τ b) := fun τ ↦ by
    rw [Fintype.sum_sum_type]
    have htop : ∑ a : α, M (Sum.inl a) (Sum.inl a) = 0 := by simp [h11]
    simp [htop]
  rw [isTropNonsingular_iff, isTropNonsingular_iff]
  constructor
  · rintro ⟨σ, hfin, hmax⟩
    obtain ⟨τ, rfl⟩ := perm_sum_of_fix_inl σ (hfix σ hfin)
    refine ⟨τ, by rwa [← hsum_congr], fun τ' hne ↦ ?_⟩
    have hne' : Equiv.sumCongr (Equiv.refl α) τ' ≠ Equiv.sumCongr (Equiv.refl α) τ := fun h ↦
      hne (Equiv.ext fun b ↦
        @Sum.inr.inj α β (τ' b) (τ b) (by simpa using Equiv.congr_fun h (Sum.inr b)))
    rw [← hsum_congr, ← hsum_congr]; exact hmax _ hne'
  · rintro ⟨τ, hfin, hmax⟩
    refine ⟨Equiv.sumCongr (Equiv.refl α) τ, by rwa [hsum_congr], fun σ hne ↦ ?_⟩
    by_cases hσbot : ∑ x : α ⊕ β, M x (σ x) = ⊥
    · rw [hσbot, hsum_congr]; exact WithBot.bot_lt_iff_ne_bot.mpr hfin
    · obtain ⟨τ', rfl⟩ := perm_sum_of_fix_inl σ (hfix σ hσbot)
      rw [hsum_congr, hsum_congr]
      exact hmax τ' fun h ↦ hne (h ▸ rfl)

private theorem isTropNonsingular_pointedAugment_submatrix_iff {n r : ℕ}
    (B : Matrix (Fin n) (Fin r) (WithBot ℝ)) (I : Finset (Fin (r + n))) (hI : I.card = r)
    (T : Finset (Fin r)) (K : Finset (Fin n)) (J : Finset (Fin r))
    (hT : ∀ a : Fin r, a ∈ T ↔ Fin.castAdd n a ∈ I)
    (hK_mem : ∀ b : Fin n, b ∈ K ↔ Fin.natAdd r b ∈ I)
    (hJ_mem : ∀ j : Fin r, j ∈ J ↔ j ∉ T) (k : ℕ) (hK : K.card = k) (hJ : J.card = k) :
    IsTropNonsingular ((pointedAugment B).submatrix (I.orderEmbOfFin hI) id) ↔
      IsTropNonsingular (B.submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)) := by
  have hkr : k ≤ r := by rw [← hJ]; exact le_trans (Finset.card_le_univ J) (by simp)
  have hTcard : T.card = r - k := by
    have hJeq : J = Tᶜ := Finset.ext fun j ↦ by simp [hJ_mem]
    have := Finset.card_add_card_compl T
    rw [Fintype.card_fin, ← hJeq, hJ] at this; omega
  have hcard_eq : Fintype.card (Fin (r - k) ⊕ Fin k) = Fintype.card (Fin r) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let fRow : Fin (r - k) ⊕ Fin k → Fin r := Sum.elim
    (fun u ↦ (I.orderIsoOfFin hI).symm
      ⟨Fin.castAdd n (T.orderEmbOfFin hTcard u), (hT _).mp (T.orderEmbOfFin_mem hTcard u)⟩)
    (fun v ↦ (I.orderIsoOfFin hI).symm
      ⟨Fin.natAdd r (K.orderEmbOfFin hK v), (hK_mem _).mp (K.orderEmbOfFin_mem hK v)⟩)
  have hfRow_inj : Function.Injective fRow := fun x y hxy ↦ by
    have hval := congrArg (fun z ↦ ((I.orderIsoOfFin hI z) : Fin (r + n))) hxy
    cases x <;> cases y <;> simp only [fRow, Sum.elim_inl, Sum.elim_inr,
      OrderIso.apply_symm_apply] at hval
    · exact congrArg Sum.inl ((T.orderEmbOfFin hTcard).injective (Fin.castAdd_injective r n hval))
    · exact absurd hval (castAdd_ne_natAdd _ _)
    · exact absurd hval.symm (castAdd_ne_natAdd _ _)
    · exact congrArg Sum.inr ((K.orderEmbOfFin hK).injective (Fin.natAdd_injective n r hval))
  let eRow : Fin (r - k) ⊕ Fin k ≃ Fin r :=
    Equiv.ofBijective fRow
      ((Fintype.bijective_iff_injective_and_card fRow).mpr ⟨hfRow_inj, hcard_eq⟩)
  let fCol : Fin (r - k) ⊕ Fin k → Fin r :=
    Sum.elim (T.orderEmbOfFin hTcard) (J.orderEmbOfFin hJ)
  have hfCol_inj : Function.Injective fCol := fun x y hxy ↦ by
    cases x <;> cases y <;> simp only [fCol, Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl ((T.orderEmbOfFin hTcard).injective hxy)
    · exact absurd (hxy ▸ T.orderEmbOfFin_mem hTcard _)
        ((hJ_mem _).mp (J.orderEmbOfFin_mem hJ _))
    · exact absurd (hxy.symm ▸ T.orderEmbOfFin_mem hTcard _)
        ((hJ_mem _).mp (J.orderEmbOfFin_mem hJ _))
    · exact congrArg Sum.inr ((J.orderEmbOfFin hJ).injective hxy)
  let eCol : Fin (r - k) ⊕ Fin k ≃ Fin r :=
    Equiv.ofBijective fCol
      ((Fintype.bijective_iff_injective_and_card fCol).mpr ⟨hfCol_inj, hcard_eq⟩)
  have hord_inl : ∀ u : Fin (r - k),
      I.orderEmbOfFin hI (eRow (Sum.inl u)) = Fin.castAdd n (T.orderEmbOfFin hTcard u) := fun u ↦ by
    change ((I.orderIsoOfFin hI (fRow (Sum.inl u))) : Fin (r + n)) = _; simp [fRow]
  have hord_inr : ∀ v : Fin k,
      I.orderEmbOfFin hI (eRow (Sum.inr v)) = Fin.natAdd r (K.orderEmbOfFin hK v) := fun v ↦ by
    change ((I.orderIsoOfFin hI (fRow (Sum.inr v))) : Fin (r + n)) = _; simp [fRow]
  rw [← isTropNonsingular_submatrix_equiv _ eRow eCol,
    isTropNonsingular_sum_block _
      (fun u u' ↦ by
        simp only [Matrix.submatrix_apply, id_eq, hord_inl, pointedAugment_castAdd, tropOne_apply]
        change (if T.orderEmbOfFin hTcard u = T.orderEmbOfFin hTcard u' then _ else _) = _
        simp [(T.orderEmbOfFin hTcard).injective.eq_iff])
      (fun u v ↦ by
        simp only [Matrix.submatrix_apply, id_eq, hord_inl, pointedAugment_castAdd, tropOne_apply]
        change (if T.orderEmbOfFin hTcard u = J.orderEmbOfFin hJ v then _ else _) = ⊥
        have hne : T.orderEmbOfFin hTcard u ≠ J.orderEmbOfFin hJ v := fun heq ↦
          (hJ_mem _).mp (J.orderEmbOfFin_mem hJ v) (heq ▸ T.orderEmbOfFin_mem hTcard u)
        simp [hne])]
  have hbr :
      (((pointedAugment B).submatrix (I.orderEmbOfFin hI) id).submatrix eRow eCol).submatrix
        Sum.inr Sum.inr = B.submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ) := by
    ext v₁ v₂; simp only [Matrix.submatrix_apply, id_eq, hord_inr, pointedAugment_natAdd]; rfl
  rw [hbr]

/-- `pointedAugment B` is tropically generic if and only if every square submatrix of `B` is
tropically non-singular. -/
theorem isTropGeneric_pointedAugment_iff {n r : ℕ} (B : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    IsTropGeneric (pointedAugment B) ↔
      ∀ (k : ℕ) (K : Finset (Fin n)) (hK : K.card = k) (J : Finset (Fin r)) (hJ : J.card = k),
        IsTropNonsingular (B.submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)) := by
  have hdisj : ∀ (T : Finset (Fin r)) (K : Finset (Fin n)),
      Disjoint (T.map (Fin.castAddEmb n)) (K.map (Fin.natAddEmb r)) := fun T K ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, _, h⟩ := Finset.mem_map.mp hx₂
      exact castAdd_ne_natAdd a b h.symm
  constructor
  · intro hgen k K hK J hJ
    let T : Finset (Fin r) := Jᶜ
    let I : Finset (Fin (r + n)) := T.map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r)
    have hI : I.card = r := by
      rw [Finset.card_union_of_disjoint (hdisj T K), Finset.card_map, Finset.card_map, hK, ← hJ]
      have := Finset.card_add_card_compl J; rw [Fintype.card_fin] at this
      change Jᶜ.card + J.card = r; omega
    refine (isTropNonsingular_pointedAugment_submatrix_iff B I hI T K J ?_ ?_ (fun j ↦ by simp [T])
      k hK hJ).mp (hgen I hI)
    · intro a
      simp only [I, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      exact ⟨fun ha ↦ Or.inl ⟨a, ha, rfl⟩, fun h ↦ h.elim
        (fun ⟨_, ha', heq⟩ ↦ (Fin.castAdd_injective r n heq) ▸ ha')
        (fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b))⟩
    · intro b
      simp only [I, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      exact ⟨fun hb ↦ Or.inr ⟨b, hb, rfl⟩, fun h ↦ h.elim
        (fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b))
        (fun ⟨_, hb', heq⟩ ↦ (Fin.natAdd_injective n r heq) ▸ hb')⟩
  · intro hall I hI
    let T : Finset (Fin r) := Finset.univ.filter fun a : Fin r ↦ Fin.castAdd n a ∈ I
    let K : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ Fin.natAdd r b ∈ I
    have hI_eq : I = T.map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r) := by
      ext x
      simp only [T, K, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun ⟨_, ha, heq⟩ ↦ heq ▸ ha)
        (fun ⟨_, hb, heq⟩ ↦ heq ▸ hb)⟩
      rcases fin_add_cases_exists x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, hx, rfl⟩
      · exact Or.inr ⟨b, hx, rfl⟩
    have hTK : T.card + K.card = r := by
      have := congrArg Finset.card hI_eq
      rw [hI, Finset.card_union_of_disjoint (hdisj T K), Finset.card_map, Finset.card_map] at this
      exact this.symm
    have hJ : Tᶜ.card = K.card := by
      have := Finset.card_add_card_compl T; rw [Fintype.card_fin] at this; omega
    exact (isTropNonsingular_pointedAugment_submatrix_iff B I hI T K Tᶜ
      (fun a ↦ by simp [T]) (fun b ↦ by simp [K]) (fun j ↦ by simp)
      K.card rfl hJ).mpr (hall K.card K rfl Tᶜ hJ)

/-- If the pointed augmentation of `B` is tropically generic, then every entry of `B` is finite. -/
theorem pointedAugment_bottom_ne_bot {n r : ℕ} {B : Matrix (Fin n) (Fin r) (WithBot ℝ)}
    (hgen : IsTropGeneric (pointedAugment B)) (i : Fin n) (j : Fin r) : B i j ≠ ⊥ := by
  have h1 := (isTropGeneric_pointedAugment_iff B).mp hgen 1 {i} (Finset.card_singleton i)
    {j} (Finset.card_singleton j)
  obtain ⟨σ, hfin, _⟩ := h1.exists_unique_max
  have h0 : σ 0 = 0 := Subsingleton.elim _ _
  have hi : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i :=
    Finset.mem_singleton.mp (({i} : Finset (Fin n)).orderEmbOfFin_mem (Finset.card_singleton i) 0)
  have hj : ({j} : Finset (Fin r)).orderEmbOfFin (Finset.card_singleton j) 0 = j :=
    Finset.mem_singleton.mp (({j} : Finset (Fin r)).orderEmbOfFin_mem (Finset.card_singleton j) 0)
  simpa [Fin.sum_univ_one, h0, hi, hj] using hfin

end Matrix

/-! ### Matching Fields, Coherent Matching Fields, and Pointed Matching Fields -/

namespace MatchingField

/-- The `r` bipartite edges of the matching `Λ I` between `I ⊆ Fin n` and `Fin r`. -/
def edges {n r : ℕ} (Λ : MatchingField n r) (I : RowSubset n r) : Finset (Fin n × Fin r) :=
  Finset.univ.image fun a : Fin r ↦ (I.val.orderEmbOfFin I.property a, Λ I a)

theorem edges_def {n r : ℕ} (Λ : MatchingField n r) (I : RowSubset n r) :
    Λ.edges I = Finset.univ.image fun a : Fin r ↦ (I.val.orderEmbOfFin I.property a, Λ I a) := by
      rfl

theorem mem_edges_iff {n r : ℕ} (Λ : MatchingField n r) (I : RowSubset n r)
    (j : Fin n) (k : Fin r) :
    (j, k) ∈ Λ.edges I ↔ ∃ a : Fin r, I.val.orderEmbOfFin I.property a = j ∧ Λ I a = k := by
  simp [edges]

/-- The tropical weight of a permutation `σ` on the `r × r` submatrix indexed by `I`. -/
def matchingWeight {n r : ℕ} (W : Matrix (Fin n) (Fin r) (WithBot ℝ)) (I : RowSubset n r)
    (σ : Equiv.Perm (Fin r)) : WithBot ℝ :=
  ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (σ a)

theorem matchingWeight_def {n r : ℕ} (W : Matrix (Fin n) (Fin r) (WithBot ℝ)) (I : RowSubset n r)
    (σ : Equiv.Perm (Fin r)) :
    matchingWeight W I σ = ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (σ a) := by rfl

@[simp]
theorem matchingWeight_map_some {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) (I : RowSubset n r)
    (σ : Equiv.Perm (Fin r)) :
    matchingWeight (W.map WithBot.some) I σ =
      ((∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (σ a) : ℝ) : WithBot ℝ) := by
  simp [matchingWeight, WithBot.coe_sum]

/-- A matching field `Λ` is realized by `W` if `Λ I` is the unique finite maximizer of
`matchingWeight W I` for every `r`-subset `I`. -/
@[expose] def IsRealizedBy {n r : ℕ} (Λ : MatchingField n r)
    (W : Matrix (Fin n) (Fin r) (WithBot ℝ)) : Prop :=
  ∀ I : RowSubset n r, matchingWeight W I (Λ I) ≠ ⊥ ∧
    ∀ σ : Equiv.Perm (Fin r), σ ≠ Λ I → matchingWeight W I σ < matchingWeight W I (Λ I)

theorem isRealizedBy_def {n r : ℕ} (Λ : MatchingField n r)
    (W : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    Λ.IsRealizedBy W ↔
      ∀ I : RowSubset n r, matchingWeight W I (Λ I) ≠ ⊥ ∧
        ∀ σ : Equiv.Perm (Fin r), σ ≠ Λ I → matchingWeight W I σ < matchingWeight W I (Λ I) :=
  Iff.rfl

/-- A matrix realizing a matching field is tropically generic. -/
theorem IsRealizedBy.isTropGeneric {n r : ℕ} {Λ : MatchingField n r}
    {W : Matrix (Fin n) (Fin r) (WithBot ℝ)} (hW : Λ.IsRealizedBy W) :
    Matrix.IsTropGeneric W :=
  fun I hI ↦ (Matrix.isTropNonsingular_iff _).mpr ⟨Λ ⟨I, hI⟩, hW ⟨I, hI⟩⟩

/-- A matrix realizes at most one matching field. -/
theorem IsRealizedBy.eq_of_isRealizedBy {n r : ℕ} {Λ₁ Λ₂ : MatchingField n r}
    {W : Matrix (Fin n) (Fin r) (WithBot ℝ)} (h₁ : Λ₁.IsRealizedBy W) (h₂ : Λ₂.IsRealizedBy W) :
    Λ₁ = Λ₂ := funext fun I ↦ by
  by_contra hne; exact lt_asymm ((h₁ I).2 (Λ₂ I) (Ne.symm hne)) ((h₂ I).2 (Λ₁ I) hne)

/-- A matching field is coherent if it is realized by some tropical matrix over `WithBot ℝ`. -/
@[expose] def IsCoherent {n r : ℕ} (Λ : MatchingField n r) : Prop :=
  ∃ W : Matrix (Fin n) (Fin r) (WithBot ℝ), Λ.IsRealizedBy W

theorem isCoherent_def {n r : ℕ} (Λ : MatchingField n r) :
    Λ.IsCoherent ↔ ∃ W : Matrix (Fin n) (Fin r) (WithBot ℝ), Λ.IsRealizedBy W := Iff.rfl

/-- The finite set of all coherent matching fields of type `(n, r)`. -/
noncomputable def coherentMatchingFields (n r : ℕ) : Finset (MatchingField n r) := by
  classical exact Finset.univ.filter fun Λ : MatchingField n r ↦ Λ.IsCoherent

@[simp]
theorem mem_coherentMatchingFields {n r : ℕ} {Λ : MatchingField n r} :
    Λ ∈ coherentMatchingFields n r ↔ Λ.IsCoherent := by
  classical simp [coherentMatchingFields]

/-- A matching field is pointed if it is coherent and matches every row `j < r` with column `j`
whenever `j` belongs to the row subset `I`. -/
@[expose] def IsPointed {n r : ℕ} (Λ : MatchingField n r) : Prop :=
  Λ.IsCoherent ∧ ∀ (j : Fin r) (I : RowSubset n r) (a : Fin r),
    (I.val.orderEmbOfFin I.property a).val = j.val → Λ I a = j

theorem isPointed_def {n r : ℕ} (Λ : MatchingField n r) :
    Λ.IsPointed ↔ Λ.IsCoherent ∧ ∀ (j : Fin r) (I : RowSubset n r) (a : Fin r),
      (I.val.orderEmbOfFin I.property a).val = j.val → Λ I a = j := Iff.rfl

/-- The finite set of all pointed coherent matching fields of type `(n, r)`. -/
noncomputable def pointedCoherentMatchingFields (n r : ℕ) : Finset (MatchingField n r) := by
  classical exact Finset.univ.filter fun Λ : MatchingField n r ↦ Λ.IsPointed

@[simp]
theorem mem_pointedCoherentMatchingFields {n r : ℕ} {Λ : MatchingField n r} :
    Λ ∈ pointedCoherentMatchingFields n r ↔ Λ.IsPointed := by
  classical simp [pointedCoherentMatchingFields]

/-- A matrix over `WithBot ℝ` is tropically generic if and only if it realizes a matching field. -/
theorem isTropGeneric_iff_exists_isRealizedBy {n r : ℕ}
    (W : Matrix (Fin n) (Fin r) (WithBot ℝ)) :
    Matrix.IsTropGeneric W ↔ ∃ Λ : MatchingField n r, Λ.IsRealizedBy W :=
  ⟨fun hgen ↦
    let hex : ∀ I : RowSubset n r, ∃ σ : Equiv.Perm (Fin r), matchingWeight W I σ ≠ ⊥ ∧
        ∀ τ : Equiv.Perm (Fin r), τ ≠ σ → matchingWeight W I τ < matchingWeight W I σ :=
      fun I ↦ (Matrix.isTropNonsingular_iff _).mp (hgen I.val I.property)
    ⟨fun I ↦ Classical.choose (hex I), fun I ↦ Classical.choose_spec (hex I)⟩,
   fun ⟨_, hΛ⟩ ↦ hΛ.isTropGeneric⟩

/-- The unique matching field realized by a tropically generic matrix. -/
noncomputable def matchingFieldOfGeneric {n r : ℕ} {W : Matrix (Fin n) (Fin r) (WithBot ℝ)}
    (hW : Matrix.IsTropGeneric W) : MatchingField n r :=
  Classical.choose ((isTropGeneric_iff_exists_isRealizedBy W).mp hW)

/-- `matchingFieldOfGeneric hW` is realized by `W`. -/
theorem matchingFieldOfGeneric_isRealizedBy {n r : ℕ} {W : Matrix (Fin n) (Fin r) (WithBot ℝ)}
    (hW : Matrix.IsTropGeneric W) : (matchingFieldOfGeneric hW).IsRealizedBy W :=
  Classical.choose_spec ((isTropGeneric_iff_exists_isRealizedBy W).mp hW)

/-- `matchingFieldOfGeneric hW` is coherent. -/
theorem matchingFieldOfGeneric_isCoherent {n r : ℕ} {W : Matrix (Fin n) (Fin r) (WithBot ℝ)}
    (hW : Matrix.IsTropGeneric W) : (matchingFieldOfGeneric hW).IsCoherent :=
  ⟨W, matchingFieldOfGeneric_isRealizedBy hW⟩

/-- Every coherent matching field is realized by a finite real matrix. -/
theorem exists_real_realizing_of_isCoherent {n r : ℕ} {Λ : MatchingField n r}
    (hΛ : Λ.IsCoherent) :
    ∃ W : Matrix (Fin n) (Fin r) ℝ, Λ.IsRealizedBy (W.map WithBot.some) := by
  obtain ⟨W, hW⟩ := hΛ
  let B : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin r, |WithBot.unbotD 0 (W i j)|
  have hBpos : 0 < B := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin r, |WithBot.unbotD 0 (W i j)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hval_le : ∀ i j, |WithBot.unbotD 0 (W i j)| ≤ B := fun i j ↦ by
    have h1 : |WithBot.unbotD 0 (W i j)| ≤ ∑ j' : Fin r, |WithBot.unbotD 0 (W i j')| :=
      Finset.single_le_sum (f := fun j' ↦ |WithBot.unbotD 0 (W i j')|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin r, |WithBot.unbotD 0 (W i j')|) ≤
        ∑ i' : Fin n, ∑ j' : Fin r, |WithBot.unbotD 0 (W i' j')| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin r, |WithBot.unbotD 0 (W i' j')|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  let M : ℝ := 2 * (r : ℝ) * B + 1
  let W' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ WithBot.unbotD (-M) (W i j)
  have hW'_le : ∀ i j, W' i j ≤ B := fun i j ↦ by
    dsimp [W']
    cases h : W i j with
    | bot =>
      have : 0 ≤ (r : ℝ) * B := mul_nonneg (Nat.cast_nonneg r) (le_of_lt hBpos)
      simp only [WithBot.unbotD_bot]; linarith
    | coe x =>
      have hx : |x| ≤ B := by have := hval_le i j; rwa [h, WithBot.unbotD_coe] at this
      exact le_trans (le_abs_self x) hx
  have hW'_eq : ∀ {i j}, W i j ≠ ⊥ → ((W' i j : ℝ) : WithBot ℝ) = W i j := fun {i j} hne ↦ by
    dsimp [W']; cases h : W i j with | bot => exact absurd h hne | coe x => rfl
  refine ⟨W', fun I ↦ ?_⟩
  obtain ⟨hfin, hmax⟩ := hW I
  have hΛ_eq : matchingWeight (W'.map WithBot.some) I (Λ I) = matchingWeight W I (Λ I) :=
    Finset.sum_congr rfl fun a _ ↦ hW'_eq fun hbot ↦
      hfin (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, hbot⟩)
  refine ⟨by rw [hΛ_eq]; exact hfin, fun σ hne ↦ ?_⟩
  by_cases hσfin : matchingWeight W I σ ≠ ⊥
  · have hσ_eq : matchingWeight (W'.map WithBot.some) I σ = matchingWeight W I σ :=
      Finset.sum_congr rfl fun a _ ↦ hW'_eq fun hbot ↦
        hσfin (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, hbot⟩)
    rw [hσ_eq, hΛ_eq]; exact hmax σ hne
  · push Not at hσfin
    obtain ⟨a₀, _, ha₀⟩ := WithBot.sum_eq_bot_iff.mp hσfin
    rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : Fin r ↦ W' (I.val.orderEmbOfFin I.property a) (σ a)) (Finset.mem_univ a₀)
    have ha₀_val : W' (I.val.orderEmbOfFin I.property a₀) (σ a₀) = -M := by simp [W', ha₀]
    have hcard : (Finset.univ.erase a₀).card ≤ r :=
      (Finset.card_erase_le).trans (by simp)
    have hrest : ∑ a ∈ Finset.univ.erase a₀, W' (I.val.orderEmbOfFin I.property a) (σ a) ≤
      (r : ℝ) * B :=
      calc ∑ a ∈ Finset.univ.erase a₀, W' (I.val.orderEmbOfFin I.property a) (σ a)
          ≤ ∑ _a ∈ Finset.univ.erase a₀, B := Finset.sum_le_sum fun _ _ ↦ hW'_le _ _
        _ = ((Finset.univ.erase a₀).card : ℝ) * B := by simp
        _ ≤ (r : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_of_lt hBpos)
    have hΛ_lower : -((r : ℝ) * B) ≤ ∑ a : Fin r, W' (I.val.orderEmbOfFin I.property a) (Λ I a) :=
      calc -((r : ℝ) * B) = ∑ _a : Fin r, (-B) := by simp
        _ ≤ ∑ a : Fin r, W' (I.val.orderEmbOfFin I.property a) (Λ I a) :=
          Finset.sum_le_sum fun a _ ↦ by
            have hne_a : W (I.val.orderEmbOfFin I.property a) (Λ I a) ≠ ⊥ := fun hbot ↦
              hfin (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, hbot⟩)
            dsimp [W']
            cases h : W (I.val.orderEmbOfFin I.property a) (Λ I a) with
            | bot => exact absurd h hne_a
            | coe x =>
              have hx : |x| ≤ B := by
                have := hval_le (I.val.orderEmbOfFin I.property a) (Λ I a)
                rwa [h, WithBot.unbotD_coe] at this
              exact neg_le_of_abs_le hx
    linarith

/-- A matching field of type `(r + n, r)` is pointed if and only if it is realized by the pointed
augmentation of a finite real `n × r` matrix. -/
theorem isPointed_add_iff_exists_pointedAugment {n r : ℕ} {Λ : MatchingField (r + n) r} :
    Λ.IsPointed ↔
      ∃ B : Matrix (Fin n) (Fin r) ℝ,
        Λ.IsRealizedBy (Matrix.pointedAugment (B.map WithBot.some)) := by
  constructor
  · rintro ⟨hcoh, hpt⟩
    obtain ⟨W, hW⟩ := exists_real_realizing_of_isCoherent hcoh
    let c : Fin r → ℝ := fun j ↦ W (Fin.castAdd n j) j
    let B : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun b j ↦ W (Fin.natAdd r b) j - c j
    let W' := Matrix.pointedAugment (B.map WithBot.some)
    refine ⟨B, fun I ↦ ?_⟩
    have hval_pt : ∀ σ : Equiv.Perm (Fin r),
        (∀ a j : Fin r, I.val.orderEmbOfFin I.property a = Fin.castAdd n j → σ a = j) →
        matchingWeight W' I σ =
          (((∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (σ a)) - ∑ j : Fin r, c j : ℝ) :
            WithBot ℝ) := fun σ hσ ↦ by
      have hterm : ∀ a : Fin r,
          W' (I.val.orderEmbOfFin I.property a) (σ a) =
            ((W (I.val.orderEmbOfFin I.property a) (σ a) - c (σ a) : ℝ) : WithBot ℝ) := fun a ↦ by
        rcases fin_add_cases_exists (I.val.orderEmbOfFin I.property a) with ⟨j, hj⟩ | ⟨b, hb⟩
        · rw [hj, hσ a j hj]; simp [W', c]
        · rw [hb]; simp [W', B]
      simp only [matchingWeight]
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← WithBot.coe_sum, Finset.sum_sub_distrib,
        Equiv.sum_comp σ c]
    have hΛ_wt := hval_pt (Λ I) fun a j h ↦ hpt j I a (by rw [h]; rfl)
    refine ⟨by rw [hΛ_wt]; exact WithBot.coe_ne_bot, fun σ hne ↦ ?_⟩
    by_cases hσ : ∀ a j : Fin r, I.val.orderEmbOfFin I.property a = Fin.castAdd n j → σ a = j
    · rw [hval_pt σ hσ, hΛ_wt, WithBot.coe_lt_coe]
      have hlt := (hW I).2 σ hne
      rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at hlt
      linarith
    · push Not at hσ; obtain ⟨a, j, ha, hσne⟩ := hσ
      have hbot : matchingWeight W' I σ = ⊥ :=
        WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a,
          by rw [ha]; simp [W', Matrix.tropOne_apply, hσne.symm]⟩
      rw [hbot, hΛ_wt]; exact WithBot.bot_lt_coe _
  · rintro ⟨B, hB⟩
    refine ⟨⟨Matrix.pointedAugment (B.map WithBot.some), hB⟩, fun j I a ha ↦ ?_⟩
    have heq : I.val.orderEmbOfFin I.property a = Fin.castAdd n j := Fin.ext ha
    have hne : Matrix.pointedAugment (B.map WithBot.some) (I.val.orderEmbOfFin I.property a)
      (Λ I a) ≠ ⊥ :=
      fun hbot ↦ (hB I).1 (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, hbot⟩)
    rw [heq, Matrix.pointedAugment_castAdd, Matrix.tropOne_apply] at hne
    by_contra h; exact hne (ite_eq_right (Ne.symm h))

/-! ### Count Matrix, Transportation-Polytope Bound, and Inclusion Chain -/

/-- The edge-count matrix of a matching field `Λ`: entry `(j, k)` counts the number of `r`-subsets
`I` whose matching `Λ I` contains edge `(j, k)`. -/
def countMatrix {n r : ℕ} (Λ : MatchingField n r) : Matrix (Fin n) (Fin r) ℕ :=
  Matrix.of fun j k ↦ (Finset.univ.filter fun I : RowSubset n r ↦ (j, k) ∈ Λ.edges I).card

theorem countMatrix_def {n r : ℕ} (Λ : MatchingField n r) (j : Fin n) (k : Fin r) :
    Λ.countMatrix j k =
      (Finset.univ.filter fun I : RowSubset n r ↦ (j, k) ∈ Λ.edges I).card := by rfl

/-- Each row of `Λ.countMatrix` sums to `(n - 1).choose (r - 1)` whenever `1 ≤ r`. -/
theorem countMatrix_row_sum {n r : ℕ} (hr : 1 ≤ r) (Λ : MatchingField n r) (j : Fin n) :
    ∑ k : Fin r, Λ.countMatrix j k = (n - 1).choose (r - 1) := by
  have hswap : ∑ k : Fin r, Λ.countMatrix j k =
      (Finset.univ.filter fun I : RowSubset n r ↦ j ∈ I.val).card := by
    simp only [countMatrix, Matrix.of_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hj : j ∈ I.val
    · rw [ite_eq_left hj]
      obtain ⟨a₀, ha₀⟩ : j ∈ Set.range (I.val.orderEmbOfFin I.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hj
      rw [Finset.sum_eq_single (Λ I a₀)]
      · exact ite_eq_left ((mem_edges_iff Λ I j (Λ I a₀)).mpr ⟨a₀, ha₀, rfl⟩)
      · intro k _ hne
        refine ite_eq_right fun h ↦ ?_
        obtain ⟨a, ha, hak⟩ := (mem_edges_iff Λ I j k).mp h
        exact hne (by rw [← hak, (I.val.orderEmbOfFin I.property).injective (ha.trans ha₀.symm)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ ?_
      obtain ⟨a, ha, _⟩ := (mem_edges_iff Λ I j k).mp h
      exact hj (ha ▸ I.val.orderEmbOfFin_mem I.property a)
  rw [hswap]
  have hcard : (Finset.univ.filter fun I : RowSubset n r ↦ j ∈ I.val).card =
      ((Finset.univ.erase j).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun I _ ↦ I.val.erase j) ?_ ?_ ?_
    · intro I hI; rw [Finset.mem_filter] at hI
      exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
        by rw [Finset.card_erase_of_mem hI.2, I.property]⟩
    · intro I₁ hI₁ I₂ hI₂ heq; rw [Finset.mem_filter] at hI₁ hI₂
      exact Subtype.ext (by rw [← Finset.insert_erase hI₁.2, ← Finset.insert_erase hI₂.2, heq])
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
      exact ⟨⟨insert j S, by rw [Finset.card_insert_of_notMem hjS, hS.2]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j S⟩,
        Finset.erase_insert hjS⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- Each column of `Λ.countMatrix` sums to `n.choose r`. -/
theorem countMatrix_col_sum {n r : ℕ} (Λ : MatchingField n r) (k : Fin r) :
    ∑ j : Fin n, Λ.countMatrix j k = n.choose r := by
  have hswap : ∑ j : Fin n, Λ.countMatrix j k = (Finset.univ : Finset (RowSubset n r)).card := by
    simp only [countMatrix, Matrix.of_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    let a₀ : Fin r := (Λ I).symm k
    rw [Finset.sum_eq_single (I.val.orderEmbOfFin I.property a₀)]
    · exact ite_eq_left ((mem_edges_iff Λ I _ k).mpr ⟨a₀, rfl, (Λ I).apply_symm_apply k⟩)
    · intro j _ hne
      refine ite_eq_right fun h ↦ ?_
      obtain ⟨a, ha, hak⟩ := (mem_edges_iff Λ I j k).mp h
      exact hne (by rw [← ha, show a = a₀ by simpa [a₀] using congrArg (Λ I).symm hak])
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap]
  have hbij : (Finset.univ : Finset (RowSubset n r)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard r).card :=
    Finset.card_bij (fun I _ ↦ I.val)
      (fun I _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The edge-count matrix map is injective on coherent matching fields. -/
theorem countMatrix_injOn_isCoherent {n r : ℕ} :
    Set.InjOn (MatchingField.countMatrix (n := n) (r := r)) {Λ | Λ.IsCoherent} := by
  intro Λ₁ hΛ₁ Λ₂ _ hEq
  obtain ⟨W, hW⟩ := exists_real_realizing_of_isCoherent hΛ₁
  have hsum_eq : ∀ Λ : MatchingField n r,
      ∑ I : RowSubset n r, ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ I a) =
        ∑ j : Fin n, ∑ k : Fin r, (Λ.countMatrix j k : ℝ) * W j k := fun Λ ↦ by
    have hinner : ∀ I : RowSubset n r,
        ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ I a) =
          ∑ j : Fin n, ∑ k : Fin r, if (j, k) ∈ Λ.edges I then W j k else 0 := fun I ↦ by
      rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, edges]
      symm
      exact Finset.sum_image fun _ _ _ _ h ↦
        (I.val.orderEmbOfFin I.property).injective (Prod.mk.inj h).1
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countMatrix_def]
  have htot :
      ∑ I : RowSubset n r, ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₂ I a) =
        ∑ I : RowSubset n r, ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₁ I a) := by
    rw [hsum_eq Λ₂, hsum_eq Λ₁, hEq]
  have hle : ∀ I : RowSubset n r,
      ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₂ I a) ≤
        ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₁ I a) := fun I ↦ by
    by_cases h : Λ₂ I = Λ₁ I
    · rw [h]
    · have hlt := (hW I).2 (Λ₂ I) h
      rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at hlt
      exact le_of_lt hlt
  funext I
  by_contra hne
  have hlt_I : ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₂ I a) <
      ∑ a : Fin r, W (I.val.orderEmbOfFin I.property a) (Λ₁ I a) := by
    have hlt := (hW I).2 (Λ₂ I) (Ne.symm hne)
    rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at hlt; exact hlt
  exact ne_of_lt (Finset.sum_lt_sum (fun J _ ↦ hle J) ⟨I, Finset.mem_univ I, hlt_I⟩) htot

private theorem card_antidiagonalTuple {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (Finset.Nat.antidiagonalTuple r N).card = (N + r - 1).choose (r - 1) := by
  induction r generalizing N with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r' =>
      have hr' : 1 ≤ r' + 1 := Nat.succ_pos r'
      let S := (Finset.range (N + 1)).sigma fun a ↦
        Finset.Nat.antidiagonalTuple (r' + 1) (N - a)
      have hcard : (Finset.Nat.antidiagonalTuple (r' + 2) N).card = S.card := by
        refine Finset.card_bij (fun x _ ↦ ⟨x 0, fun i ↦ x i.succ⟩) ?_ ?_ ?_
        · intro x hx
          rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hx
          rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
          dsimp only; omega
        · intro x₁ _ x₂ _ heq
          exact funext (Fin.cases (congrArg Sigma.fst heq)
            fun j ↦ congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) j)
        · rintro ⟨a, y⟩ hy
          rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hy
          dsimp only at hy
          refine ⟨Fin.cons a y, ?_, by simp⟩
          rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
      rw [hcard, Finset.card_sigma]
      simp_rw [ih hr']
      have hrev : ∑ a ∈ Finset.range (N + 1), (N - a + (r' + 1) - 1).choose (r' + 1 - 1) =
          ∑ b ∈ Finset.range (N + 1), (b + r').choose r' := by
        rw [← Finset.sum_range_reflect (fun b ↦ (b + r').choose r') (N + 1)]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha; congr 1
      rw [hrev, show N + (r' + 2) - 1 = N + r' + 1 by omega, show r' + 2 - 1 = r' + 1 by omega]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose N r'

/-- Transportation-polytope upper bound on the number of coherent matching fields. -/
theorem card_coherentMatchingFields_le {n r : ℕ} (hr : 1 ≤ r) :
    (coherentMatchingFields n r).card ≤
      (((n - 1).choose (r - 1) + r - 1).choose (r - 1)) ^ n := by
  let N₀ := (n - 1).choose (r - 1)
  let target : Finset (Fin n → Fin r → ℕ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Nat.antidiagonalTuple r N₀
  have hle : (coherentMatchingFields n r).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun Λ : MatchingField n r ↦ fun j k ↦ Λ.countMatrix j k)
      (fun Λ _ ↦ by
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact fun j ↦ Finset.Nat.mem_antidiagonalTuple.mpr (countMatrix_row_sum hr Λ j))
      (fun Λ₁ h₁ Λ₂ h₂ heq ↦ by
        rw [Finset.mem_coe, mem_coherentMatchingFields] at h₁ h₂
        exact countMatrix_injOn_isCoherent h₁ h₂
          (Matrix.ext fun j k ↦ congrFun (congrFun heq j) k))
  calc (coherentMatchingFields n r).card
      ≤ target.card := hle
    _ = (Finset.Nat.antidiagonalTuple r N₀).card ^ n := by simp [target, Fintype.card_piFinset]
    _ = ((N₀ + r - 1).choose (r - 1)) ^ n := by rw [card_antidiagonalTuple hr N₀]

/-- Every pointed coherent matching field is coherent, giving the first inclusion inequality. -/
theorem card_pointedCoherentMatchingFields_le (n r : ℕ) :
    (pointedCoherentMatchingFields n r).card ≤ (coherentMatchingFields n r).card :=
  Finset.card_le_card fun _ hΛ ↦
    mem_coherentMatchingFields.mpr (mem_pointedCoherentMatchingFields.mp hΛ).1

private def restrictBottom {n r : ℕ} (Λ : MatchingField (r + n) r) : MatchingField n r :=
  fun I ↦ Λ ⟨I.val.map (Fin.natAddEmb r), by rw [Finset.card_map, I.property]⟩

private theorem exists_pointedAugment_generic_in_open {n r : ℕ} {O : Set (Fin n × Fin r → ℝ)}
    (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ B : Matrix (Fin n) (Fin r) ℝ,
      (fun x : Fin n × Fin r ↦ B x.1 x.2) ∈ O ∧
        Matrix.IsTropGeneric (Matrix.pointedAugment (B.map WithBot.some)) := by
  classical
  let SubPair :=
    {q : (k : Fin (r + 1)) × RowSubset n k.val × RowSubset r k.val ×
          Equiv.Perm (Fin k.val) × Equiv.Perm (Fin k.val) // q.2.2.2.1 ≠ q.2.2.2.2}
  let eIdx : Fin (Fintype.card SubPair) ≃ SubPair := (Fintype.equivFin SubPair).symm
  let coeff : SubPair → (Fin n × Fin r → ℝ) := fun q x ↦
    (∑ a : Fin q.val.1.val,
      if (q.val.2.1.val.orderEmbOfFin q.val.2.1.property a,
          q.val.2.2.1.val.orderEmbOfFin q.val.2.2.1.property (q.val.2.2.2.1 a)) =
            x then (1 : ℝ) else 0) -
    (∑ a : Fin q.val.1.val,
      if (q.val.2.1.val.orderEmbOfFin q.val.2.1.property a,
          q.val.2.2.1.val.orderEmbOfFin q.val.2.2.1.property (q.val.2.2.2.2 a)) =
            x then (1 : ℝ) else 0)
  have hcoeff_ne : ∀ q : SubPair, coeff q ≠ 0 := fun ⟨⟨k, K, J, σ, τ⟩, hne⟩ hzero ↦ by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k.val, σ a₀ ≠ τ a₀ := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    let x₀ : Fin n × Fin r :=
      (K.val.orderEmbOfFin K.property a₀, J.val.orderEmbOfFin J.property (σ a₀))
    have hval := congrFun hzero x₀
    dsimp only [coeff, Pi.zero_apply] at hval
    have hs1 : (∑ a : Fin k.val,
        if (K.val.orderEmbOfFin K.property a, J.val.orderEmbOfFin J.property (σ a)) =
          x₀ then (1 : ℝ) else 0) =
        1 := by
      rw [Finset.sum_eq_single a₀]
      · simp [x₀]
      · intro a _ hane
        exact ite_eq_right fun h ↦
          hane ((K.val.orderEmbOfFin K.property).injective (Prod.mk.inj h).1)
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hs2 : (∑ a : Fin k.val,
        if (K.val.orderEmbOfFin K.property a, J.val.orderEmbOfFin J.property (τ a)) =
          x₀ then (1 : ℝ) else 0) =
        0 := Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ by
      have haeq := (K.val.orderEmbOfFin K.property).injective (Prod.mk.inj h).1
      have hjeq := (J.val.orderEmbOfFin J.property).injective (Prod.mk.inj h).2
      rw [haeq] at hjeq; exact ha₀ hjeq.symm
    linarith
  obtain ⟨w, hwO, hwavoid⟩ :=
    exists_mem_open_forall_affine_ne_zero hO hOne
      (fun i ↦ coeff (eIdx i)) (fun i ↦ hcoeff_ne (eIdx i)) (fun _ ↦ 0)
  let B : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ w (i, j)
  refine ⟨B, hwO, (Matrix.isTropGeneric_pointedAugment_iff _).mpr fun k K hK J hJ ↦ ?_⟩
  have hkr : k ≤ r := by rw [← hJ]; exact le_trans (Finset.card_le_univ J) (by simp)
  let fwt : Equiv.Perm (Fin k) → ℝ := fun σ ↦
    ∑ a : Fin k, B (K.orderEmbOfFin hK a) (J.orderEmbOfFin hJ (σ a))
  obtain ⟨σmax, _, hσmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin k))) fwt ⟨1, Finset.mem_univ 1⟩
  have hsum_coe : ∀ σ : Equiv.Perm (Fin k),
      ∑ a : Fin k, (B.map WithBot.some).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)
        a (σ a) = (fwt σ : WithBot ℝ) := fun σ ↦ by simp [fwt, WithBot.coe_sum]
  rw [Matrix.isTropNonsingular_iff]
  refine ⟨σmax, by rw [hsum_coe]; exact WithBot.coe_ne_bot, fun τ hne ↦ ?_⟩
  rw [hsum_coe, hsum_coe, WithBot.coe_lt_coe]
  refine lt_of_le_of_ne (hσmax τ (Finset.mem_univ τ)) fun heq ↦ ?_
  let q : SubPair := ⟨⟨⟨k, Nat.lt_succ_of_le hkr⟩, ⟨K, hK⟩, ⟨J, hJ⟩, τ, σmax⟩, hne⟩
  have hne0 := hwavoid (eIdx.symm q)
  rw [Equiv.apply_symm_apply, add_zero] at hne0
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      ∑ x : Fin n × Fin r,
        (∑ a : Fin k,
          if (K.orderEmbOfFin hK a, J.orderEmbOfFin hJ (σ a)) = x then (1 : ℝ) else 0) *
          w x = fwt σ := fun σ ↦ by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (K.orderEmbOfFin hK a, J.orderEmbOfFin hJ (σ a))]
    · simp [B]
    · intro x _ hx; rw [ite_eq_right (fun h ↦ hx h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin : ∑ x : Fin n × Fin r, coeff q x * w x = fwt τ - fwt σmax := by
    dsimp only [coeff, q]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hterm τ, hterm σmax]
  rw [hlin, heq, sub_self] at hne0
  exact hne0 rfl

/-- Second inclusion inequality: every coherent matching field of type `(n, r)` extends to a
pointed coherent matching field of type `(n + r, r)`. -/
theorem card_coherentMatchingFields_le_pointed_add (n r : ℕ) :
    (coherentMatchingFields n r).card ≤ (pointedCoherentMatchingFields (n + r) r).card := by
  classical
  rw [Nat.add_comm n r]
  have hsub : coherentMatchingFields n r ⊆
      (pointedCoherentMatchingFields (r + n) r).image restrictBottom := by
    intro Λ hΛ
    obtain ⟨W₀, hW₀⟩ := exists_real_realizing_of_isCoherent (mem_coherentMatchingFields.mp hΛ)
    let O : Set (Fin n × Fin r → ℝ) :=
      ⋂ (p : RowSubset n r × Equiv.Perm (Fin r)) (_ : p.2 ≠ Λ p.1),
        {w | ∑ a : Fin r, w (p.1.val.orderEmbOfFin p.1.property a, p.2 a) <
             ∑ a : Fin r, w (p.1.val.orderEmbOfFin p.1.property a, Λ p.1 a)}
    have hO_open : IsOpen O := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
        (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
    have hW₀_mem : (fun x : Fin n × Fin r ↦ W₀ x.1 x.2) ∈ O := by
      simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
      intro ⟨I, σ⟩ hne
      have hlt := (hW₀ I).2 σ hne
      rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at hlt; exact hlt
    obtain ⟨B, hBO, hBgen⟩ := exists_pointedAugment_generic_in_open hO_open ⟨_, hW₀_mem⟩
    have hB_real : Λ.IsRealizedBy (B.map WithBot.some) := fun I ↦
      ⟨by rw [matchingWeight_map_some]; exact WithBot.coe_ne_bot, fun σ hne ↦ by
        rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe]
        simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at hBO; exact hBO (I, σ) hne⟩
    let Λhat : MatchingField (r + n) r := matchingFieldOfGeneric hBgen
    have hΛhat_real := matchingFieldOfGeneric_isRealizedBy hBgen
    have hrestr : restrictBottom Λhat = Λ := funext fun I ↦ by
      let I' : RowSubset (r + n) r :=
        ⟨I.val.map (Fin.natAddEmb r), by rw [Finset.card_map, I.property]⟩
      have hord : ∀ a : Fin r,
          I'.val.orderEmbOfFin I'.property a = Fin.natAdd r (I.val.orderEmbOfFin I.property a) :=
            fun a ↦ by
        have hf : (fun b : Fin r ↦ Fin.natAdd r (I.val.orderEmbOfFin I.property b)) =
            I'.val.orderEmbOfFin I'.property :=
          Finset.orderEmbOfFin_unique I'.property
            (fun b ↦ Finset.mem_map.mpr ⟨I.val.orderEmbOfFin I.property b,
              I.val.orderEmbOfFin_mem I.property b, rfl⟩)
            (fun _ _ h ↦ Nat.add_lt_add_left ((I.val.orderEmbOfFin I.property).strictMono h) r)
        exact (congrFun hf a).symm
      have hwt_eq : ∀ σ : Equiv.Perm (Fin r),
          matchingWeight (Matrix.pointedAugment (B.map WithBot.some)) I' σ =
            matchingWeight (B.map WithBot.some) I σ := fun σ ↦
        Finset.sum_congr rfl fun a _ ↦ by rw [hord a, Matrix.pointedAugment_natAdd]
      by_contra hne
      have h1 := (hΛhat_real I').2 (Λ I) (Ne.symm hne)
      rw [hwt_eq, hwt_eq] at h1
      exact lt_asymm h1 ((hB_real I).2 (Λhat I') hne)
    exact Finset.mem_image.mpr ⟨Λhat, mem_pointedCoherentMatchingFields.mpr
      (isPointed_add_iff_exists_pointedAugment.mpr ⟨B, hΛhat_real⟩), hrestr⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-! ### Support and Column Support (Sturmfels–Zelevinsky) -/

/-- The support of a matching field `Λ` is the set of all edges `(i, k)` used by at least one
matching `Λ I`. -/
def support {n r : ℕ} (Λ : MatchingField n r) : Finset (Fin n × Fin r) :=
  Finset.univ.biUnion fun I : RowSubset n r ↦ Λ.edges I

theorem support_def {n r : ℕ} (Λ : MatchingField n r) :
    Λ.support = Finset.univ.biUnion fun I : RowSubset n r ↦ Λ.edges I := by rfl

@[simp]
theorem mem_support {n r : ℕ} (Λ : MatchingField n r) (p : Fin n × Fin r) :
    p ∈ Λ.support ↔ ∃ I : RowSubset n r, p ∈ Λ.edges I := by
  simp [support]

/-- The column support of `Λ` at column `k` is the set of rows `i` matched with `k` in at least
one `r`-subset `I`. -/
def colSupport {n r : ℕ} (Λ : MatchingField n r) (k : Fin r) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i, k) ∈ Λ.support

theorem colSupport_def {n r : ℕ} (Λ : MatchingField n r) (k : Fin r) :
    Λ.colSupport k = Finset.univ.filter fun i : Fin n ↦ (i, k) ∈ Λ.support := by rfl

@[simp]
theorem mem_colSupport {n r : ℕ} (Λ : MatchingField n r) (k : Fin r) (i : Fin n) :
    i ∈ Λ.colSupport k ↔ ∃ I : RowSubset n r, (i, k) ∈ Λ.edges I := by
  simp [colSupport]

private theorem exists_alt_path {n r : ℕ} (k : Fin r) (φ : Fin r ↪ Fin n)
    (τ : {j : Fin r // j ≠ k} ↪ Fin n) (j₀ : {j : Fin r // j ≠ k}) (hφk : φ k = τ j₀) :
    ∃ (m : ℕ) (c : Fin (m + 1) → {j : Fin r // j ≠ k}),
      Function.Injective c ∧
      c ⟨0, Nat.succ_pos m⟩ = j₀ ∧
      (∀ (t : Fin (m + 1)) (ht : t.val + 1 < m + 1), τ (c ⟨t.val + 1, ht⟩) = φ (c t).val) ∧
      (∀ j' : {j : Fin r // j ≠ k}, τ j' ≠ φ (c (Fin.last m)).val) := by
  classical
  let J' := {j : Fin r // j ≠ k}
  let step : Fin r → Option J' := fun j ↦
    if h : ∃ j' : J', τ j' = φ j then some (Classical.choose h) else none
  have hstep_some : ∀ {j : Fin r} {j' : J'}, step j = some j' → τ j' = φ j := fun {j j'} hs ↦ by
    dsimp only [step] at hs; split_ifs at hs with h; cases hs; exact Classical.choose_spec h
  have hstep_none : ∀ {j : Fin r}, step j = none → ∀ j' : J', τ j' ≠ φ j := fun {j} hs j' heq ↦ by
    dsimp only [step] at hs; rw [dite_eq_left ⟨j', heq⟩] at hs; cases hs
  let seq : ℕ → Option J' := Nat.rec (some j₀) fun _ prev ↦ prev.bind fun j ↦ step j.val
  have hseq_nodup : ∀ t s, s < t → ∀ c : J', seq t = some c → seq s ≠ some c := by
    intro t
    induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs c htc hsc
      obtain ⟨cp, hcp, hstep_c⟩ : ∃ cp : J', seq t = some cp ∧ step cp.val = some c := by
        cases hprev : seq t with
        | none => simp [seq, hprev] at htc
        | some cp => exact ⟨cp, rfl, by simpa [seq, hprev] using htc⟩
      have hτc : τ c = φ cp.val := hstep_some hstep_c
      cases s with
      | zero =>
        rw [Option.some.inj hsc.symm, ← hφk] at hτc
        exact cp.property (φ.injective hτc.symm)
      | succ s' =>
        obtain ⟨cp', hcp', hstep_c'⟩ : ∃ cp' : J', seq s' = some cp' ∧ step cp'.val = some c := by
          cases hprev' : seq s' with
          | none => simp [seq, hprev'] at hsc
          | some cp' => exact ⟨cp', rfl, by simpa [seq, hprev'] using hsc⟩
        have hpeq : cp' = cp := Subtype.ext (φ.injective ((hstep_some hstep_c').symm.trans hτc))
        exact ih s' (Nat.lt_of_succ_lt_succ hs) cp hcp (hpeq ▸ hcp')
  have hex_none : ∃ t : ℕ, seq t = none := by
    by_contra hall; push Not at hall
    let g : ℕ → J' := fun t ↦ (seq t).get (Option.isSome_iff_ne_none.mpr (hall t))
    obtain ⟨s, t, hne, hgst⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hseq_eq : seq s = seq t := by
      rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hall s)),
          ← Option.some_get (Option.isSome_iff_ne_none.mpr (hall t))]
      exact congrArg some hgst
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hseq_nodup t s hlt (g t) (Option.some_get _).symm
        (hseq_eq.trans (Option.some_get _).symm)
    · exact hseq_nodup s t hgt (g s) (Option.some_get _).symm
        (hseq_eq.symm.trans (Option.some_get _).symm)
  let N := @Nat.find (fun t ↦ seq t = none) (Classical.decPred _) hex_none
  have hN_none : seq N = none :=
    @Nat.find_spec (fun t ↦ seq t = none) (Classical.decPred _) hex_none
  have hN_pos : 0 < N := by
    by_contra h0; have : N = 0 := by omega
    rw [this] at hN_none; cases hN_none
  let m := N - 1
  have hN_eq : N = m + 1 := by omega
  let c : Fin (m + 1) → J' := fun t ↦
    (seq t.val).get (Option.isSome_iff_ne_none.mpr
      (@Nat.find_min (fun t ↦ seq t = none) (Classical.decPred _) hex_none t.val (by omega)))
  have hc_spec : ∀ t : Fin (m + 1), seq t.val = some (c t) := fun t ↦ (Option.some_get _).symm
  refine ⟨m, c, ?_, Option.some.inj (hc_spec ⟨0, Nat.succ_pos m⟩).symm, ?_, ?_⟩
  · intro t₁ t₂ heq; by_contra hne
    rcases lt_or_gt_of_ne (fun h : t₁.val = t₂.val ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hseq_nodup t₂.val t₁.val hlt (c t₂) (hc_spec t₂) (heq ▸ hc_spec t₁)
    · exact hseq_nodup t₁.val t₂.val hgt (c t₁) (hc_spec t₁) (heq.symm ▸ hc_spec t₂)
  · intro t ht
    exact hstep_some ((by simp [seq, hc_spec t] : seq (t.val + 1) = step (c t).val).symm.trans
      (hc_spec ⟨t.val + 1, ht⟩))
  · have hlast : seq (m + 1) = step (c (Fin.last m)).val := by
      have hm : seq m = some (c (Fin.last m)) := hc_spec (Fin.last m)
      change Option.bind (seq m) (fun j ↦ step j.val) = step (c (Fin.last m)).val
      rw [hm]
      rfl
    rw [← hN_eq, hN_none] at hlast
    exact hstep_none hlast.symm

private theorem not_mem_colSupport_of_max_inj {n r : ℕ} {Λ : MatchingField n r}
    {U : Matrix (Fin n) (Fin r) ℝ} (k : Fin r) (hUk : ∀ i : Fin n, U i k = 0)
    (hU : Λ.IsRealizedBy (U.map WithBot.some)) (τ : {j : Fin r // j ≠ k} ↪ Fin n)
    (hτmax : ∀ τ' : {j : Fin r // j ≠ k} ↪ Fin n,
      ∑ j : {j : Fin r // j ≠ k}, U (τ' j) j.val ≤ ∑ j : {j : Fin r // j ≠ k}, U (τ j) j.val)
    (j₀ : {j : Fin r // j ≠ k}) :
    τ j₀ ∉ Λ.colSupport k := by
  classical
  intro hmem
  obtain ⟨I, hIedge⟩ := (mem_colSupport Λ k (τ j₀)).mp hmem
  let φ : Fin r ↪ Fin n :=
    ⟨fun j ↦ I.val.orderEmbOfFin I.property ((Λ I).symm j),
      (I.val.orderEmbOfFin I.property).injective.comp (Λ I).symm.injective⟩
  have hφk : φ k = τ j₀ := by
    obtain ⟨a, ha, hak⟩ := (mem_edges_iff Λ I (τ j₀) k).mp hIedge
    simp [φ, show (Λ I).symm k = a by rw [← hak, Equiv.symm_apply_apply], ha]
  let J' := {j : Fin r // j ≠ k}
  obtain ⟨m, c, _, hc_zero, hc_step, hc_last⟩ := exists_alt_path k φ τ j₀ hφk
  let S : Finset J' := Finset.univ.image c
  have hτ_in_φ : ∀ j ∈ S, ∃ j' : Fin r, τ j = φ j' ∧ (j' = k ∨ ∃ t : Fin (m + 1),
      (c t).val = j') := fun j hj ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
    have htlt := t.isLt
    by_cases ht0 : t.val = 0
    · exact ⟨k, by rw [show t = ⟨0, Nat.succ_pos m⟩ from Fin.ext ht0, hc_zero, hφk], Or.inl rfl⟩
    · let t' : Fin (m + 1) := ⟨t.val - 1, by omega⟩
      have ht'1 : t'.val + 1 < m + 1 := by change t.val - 1 + 1 < m + 1; omega
      have hsucc : (⟨t'.val + 1, ht'1⟩ : Fin (m + 1)) = t :=
        Fin.ext (by change t.val - 1 + 1 = t.val; omega)
      exact ⟨(c t').val, by rw [← hsucc, hc_step t' ht'1], Or.inr ⟨t', rfl⟩⟩
  let τ'fun : J' → Fin n := fun j ↦ if j ∈ S then φ j.val else τ j
  have hτ'_inj : Function.Injective τ'fun := fun j₁ j₂ heq ↦ by
    dsimp only [τ'fun] at heq
    have hnot : ∀ {a b : J'}, a ∈ S → b ∉ S → φ a.val ≠ τ b := fun {a b} ha hb heq' ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
      have htlt := t.isLt
      by_cases ht : t.val + 1 < m + 1
      · exact hb (τ.injective ((hc_step t ht).trans heq') ▸
          Finset.mem_image_of_mem c (Finset.mem_univ _))
      · have hlast : t = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hlast; exact hc_last b heq'.symm
    split_ifs at heq with h1 h2 h2
    · exact Subtype.ext (φ.injective heq)
    · exact absurd heq (hnot h1 h2)
    · exact absurd heq.symm (hnot h2 h1)
    · exact τ.injective heq
  let τ' : J' ↪ Fin n := ⟨τ'fun, hτ'_inj⟩
  let φ' : Fin r → Fin n := fun j ↦
    if h : j = k then φ (c (Fin.last m)).val
    else if ⟨j, h⟩ ∈ S then τ ⟨j, h⟩ else φ j
  have hφ'_mem : ∀ j : Fin r, φ' j ∈ I.val := fun j ↦ by
    dsimp only [φ']
    split_ifs with h1 h2
    · exact I.val.orderEmbOfFin_mem I.property _
    · obtain ⟨_, hj', _⟩ := hτ_in_φ ⟨j, h1⟩ h2; rw [hj']; exact I.val.orderEmbOfFin_mem I.property _
    · exact I.val.orderEmbOfFin_mem I.property _
  have hφ'_inj : Function.Injective φ' := fun j₁ j₂ heq ↦ by
    have hnot_last : ∀ (j : Fin r) (h : j ≠ k), ⟨j, h⟩ ∉ S → φ (c (Fin.last m)).val ≠ φ j :=
      fun j h hnot heq' ↦ by
        have hjeq : (⟨j, h⟩ : J') = c (Fin.last m) := Subtype.ext (φ.injective heq').symm
        exact hnot (hjeq ▸ Finset.mem_image_of_mem c (Finset.mem_univ (Fin.last m)))
    have hnot_io : ∀ {a b : J'}, a ∈ S → b ∉ S → τ a ≠ φ b.val := fun {a b} ha hb heq' ↦ by
      obtain ⟨j', hj', hcase⟩ := hτ_in_φ a ha
      have hjeq := φ.injective (hj'.symm.trans heq')
      rcases hcase with rfl | ⟨t, rfl⟩
      · exact b.property hjeq.symm
      · exact hb (Subtype.ext hjeq ▸ Finset.mem_image_of_mem c (Finset.mem_univ t))
    dsimp only [φ'] at heq
    by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k
    · exact h1.trans h2.symm
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      split_ifs at heq with hs2
      · exact absurd heq.symm (hc_last ⟨j₂, h2⟩)
      · exact absurd heq (hnot_last j₂ h2 hs2)
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      split_ifs at heq with hs1
      · exact absurd heq (hc_last ⟨j₁, h1⟩)
      · exact absurd heq.symm (hnot_last j₁ h1 hs1)
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      split_ifs at heq with hs1 hs2 hs2
      · exact congrArg Subtype.val (τ.injective heq)
      · exact absurd heq (hnot_io hs1 hs2)
      · exact absurd heq.symm (hnot_io hs2 hs1)
      · exact φ.injective heq
  let eI : Fin r ≃ Fin r :=
    Equiv.ofBijective (fun j ↦ (I.val.orderIsoOfFin I.property).symm ⟨φ' j, hφ'_mem j⟩)
      ((Finite.injective_iff_bijective).mp fun j₁ j₂ h ↦ by
        have hv := congrArg (fun z ↦ ((I.val.orderIsoOfFin I.property z) : Fin n)) h
        simp only [OrderIso.apply_symm_apply] at hv; exact hφ'_inj hv)
  let σ' : Equiv.Perm (Fin r) := eI.symm
  have hσ'_eq : ∀ j : Fin r, I.val.orderEmbOfFin I.property (σ'.symm j) = φ' j := fun j ↦ by
    change I.val.orderEmbOfFin I.property (eI j) = φ' j
    rw [← Finset.coe_orderIsoOfFin_apply]; simp [eI]
  have hσ'_ne : σ' ≠ Λ I := fun heq ↦ by
    have h1 := hσ'_eq k; rw [heq] at h1
    rw [show φ' k = φ (c (Fin.last m)).val from dite_eq_left rfl] at h1
    exact (c (Fin.last m)).property (φ.injective h1.symm)
  have hwt_φ' : ∑ a : Fin r, U (I.val.orderEmbOfFin I.property a) (σ' a) =
    ∑ j : Fin r, U (φ' j) j :=
    Fintype.sum_equiv σ' _ _ fun a ↦ by
      have := hσ'_eq (σ' a); simp only [Equiv.symm_apply_apply] at this; rw [this]
  have hwt_φ : ∑ a : Fin r, U (I.val.orderEmbOfFin I.property a) (Λ I a) = ∑ j : Fin r, U (φ j) j :=
    Fintype.sum_equiv (Λ I) _ _ fun a ↦ by simp [φ]
  have hlt : ∑ j : Fin r, U (φ' j) j < ∑ j : Fin r, U (φ j) j := by
    rw [← hwt_φ', ← hwt_φ]
    have h := (hU I).2 σ' hσ'_ne
    rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at h; exact h
  have hle : ∑ j : J', U (τ' j) j.val ≤ ∑ j : J', U (τ j) j.val := hτmax τ'
  have hsplit : ∀ f : Fin r → Fin n, ∑ j : Fin r, U (f j) j = ∑ j : J', U (f j.val) j.val :=
    fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ U (f j) j) (Finset.mem_univ k), hUk, zero_add,
      ← Finset.sum_subtype (Finset.univ.erase k) (p := fun j : Fin r ↦ j ≠ k)
        (fun _ ↦ by simp) (fun j ↦ U (f j) j)]
  have hsum_eq :
      (∑ j : J', U (τ' j) j.val) + (∑ j : Fin r, U (φ' j) j) =
        (∑ j : J', U (τ j) j.val) + (∑ j : Fin r, U (φ j) j) := by
    rw [hsplit φ', hsplit φ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [τ', Function.Embedding.coeFn_mk, τ'fun, φ', dite_eq_right j.property]
    split_ifs
    · exact add_comm _ _
    · rfl
  linarith

/-- Sturmfels–Zelevinsky: every column of the support of a coherent matching field of type `(n, r)`
with `r ≤ n` contains exactly `n - r + 1` rows. -/
theorem card_colSupport_eq {n r : ℕ} (hr : r ≤ n) {Λ : MatchingField n r} (hΛ : Λ.IsCoherent)
    (k : Fin r) : (Λ.colSupport k).card = n - r + 1 := by
  classical
  have hrpos : 1 ≤ r := Nat.succ_le_of_lt k.pos
  apply le_antisymm
  · obtain ⟨W, hW⟩ := exists_real_realizing_of_isCoherent hΛ
    let U : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ W i j - W i k
    have hU : Λ.IsRealizedBy (U.map WithBot.some) := fun I ↦
      ⟨by rw [matchingWeight_map_some]; exact WithBot.coe_ne_bot, fun σ hne ↦ by
        rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe]
        have hlt := (hW I).2 σ hne
        rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe] at hlt
        simp only [U, Matrix.of_apply, Finset.sum_sub_distrib]; linarith⟩
    let J' := {j : Fin r // j ≠ k}
    have hcardJ' : Fintype.card J' = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hnonempty : (Finset.univ : Finset (J' ↪ Fin n)).Nonempty := by
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (by rw [hcardJ', Fintype.card_fin]; omega : Fintype.card J' ≤ Fintype.card (Fin n))
      exact ⟨e, Finset.mem_univ e⟩
    obtain ⟨τ, _, hτmax⟩ := Finset.exists_max_image (Finset.univ : Finset (J' ↪ Fin n))
      (fun τ' ↦ ∑ j : J', U (τ' j) j.val) hnonempty
    let R : Finset (Fin n) := Finset.univ.image τ
    have hRcard : R.card = r - 1 := by
      rw [Finset.card_image_of_injective _ τ.injective, Finset.card_univ, hcardJ']
    have hsub : Λ.colSupport k ⊆ Rᶜ := fun i hi ↦ Finset.mem_compl.mpr fun hiR ↦ by
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hiR
      exact not_mem_colSupport_of_max_inj k (fun x ↦ by simp [U]) hU τ
        (fun τ' ↦ hτmax τ' (Finset.mem_univ τ')) j₀ hi
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, hRcard] at hle; omega
  · by_contra hlt
    have hcomp : r ≤ (Λ.colSupport k)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcomp
    let a : Fin r := (Λ ⟨I, hIcard⟩).symm k
    exact Finset.mem_compl.mp (hIsub (I.orderEmbOfFin_mem hIcard a))
      ((mem_colSupport Λ k _).mpr ⟨⟨I, hIcard⟩,
        (mem_edges_iff Λ ⟨I, hIcard⟩ _ k).mpr ⟨a, rfl, (Λ ⟨I, hIcard⟩).apply_symm_apply k⟩⟩)

/-! ### Non-Vacuity Witnesses (`n = 3, r = 2`) -/

/-- Explicit pointed coherent matching field of type `(3, 2)`. -/
def witnessPointed : MatchingField 3 2 :=
  fun I ↦ if (0 : Fin 3) ∈ I.val then 1 else Equiv.swap 0 1

/-- Explicit coherent but non-pointed matching field of type `(3, 2)`. -/
def witnessCoherentNotPointed : MatchingField 3 2 :=
  fun _ ↦ Equiv.swap 0 1

/-- Explicit non-coherent matching field of type `(3, 2)`. -/
def witnessNotCoherent : MatchingField 3 2 :=
  fun I ↦ if (1 : Fin 3) ∈ I.val then 1 else Equiv.swap 0 1

private theorem perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h : σ 0 = 0
  · left
    refine Equiv.ext fun x ↦ ?_
    match x with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ =>
      have h1 : σ 1 ≠ 0 := fun h0 ↦ absurd (σ.injective (h0.trans h.symm)) (by decide)
      have hv : (σ 1).val ≠ 0 := fun hz ↦ h1 (Fin.ext hz)
      exact Fin.ext (by have := (σ 1).isLt; change (σ 1).val = 1; omega)
  · right
    have h0 : σ 0 = 1 :=
      Fin.ext (by have := (σ 0).isLt; have : (σ 0).val ≠ 0 := fun hz ↦ h (Fin.ext hz); omega)
    refine Equiv.ext fun x ↦ ?_
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ =>
      have h1 : σ 1 ≠ 1 := fun h1' ↦ absurd (σ.injective (h1'.trans h0.symm)) (by decide)
      have hv : (σ 1).val ≠ 1 := fun ho ↦ h1 (Fin.ext ho)
      exact Fin.ext (by have := (σ 1).isLt; change (σ 1).val = 0; omega)

private theorem orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
  let f : Fin 2 → Fin n := fun i ↦ if i = 0 then a else b
  have heq : f = ({a, b} : Finset (Fin n)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp [f])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f])
  exact ⟨by simpa [f] using (congrFun heq 0).symm, by simpa [f] using (congrFun heq 1).symm⟩

/-- `witnessPointed` is pointed (and hence coherent). -/
theorem isPointed_witnessPointed : witnessPointed.IsPointed := by
  let W : Matrix (Fin 3) (Fin 2) (WithBot ℝ) := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((0 : ℝ) : WithBot ℝ) else ⊥)
    else if i = 1 then (if j = 1 then ((0 : ℝ) : WithBot ℝ) else ⊥)
    else ((0 : ℝ) : WithBot ℝ)
  have hreal : witnessPointed.IsRealizedBy W := fun I ↦ by
    have hlt : I.val.orderEmbOfFin I.property 0 < I.val.orderEmbOfFin I.property 1 :=
      (I.val.orderEmbOfFin I.property).strictMono (by decide : (0 : Fin 2) < 1)
    have h0_iff : (0 : Fin 3) ∈ I.val ↔ I.val.orderEmbOfFin I.property 0 = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ I.val.orderEmbOfFin_mem I.property 0⟩
      obtain ⟨a, ha⟩ : (0 : Fin 3) ∈ Set.range (I.val.orderEmbOfFin I.property) := by
        rw [Finset.range_orderEmbOfFin]; exact h
      fin_cases a
      · exact ha
      · exact absurd (ha ▸ hlt) (by simp)
    by_cases h0 : (0 : Fin 3) ∈ I.val
    · have hi0 : I.val.orderEmbOfFin I.property 0 = 0 := h0_iff.mp h0
      have hi1 : I.val.orderEmbOfFin I.property 1 = 1 ∨ I.val.orderEmbOfFin I.property 1 = 2 := by
        have hlt' : (I.val.orderEmbOfFin I.property 0).val <
          (I.val.orderEmbOfFin I.property 1).val := hlt
        rw [hi0] at hlt'; have := (I.val.orderEmbOfFin I.property 1).isLt
        rcases (by omega : (I.val.orderEmbOfFin I.property 1).val = 1 ∨
          (I.val.orderEmbOfFin I.property 1).val = 2)
          with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
      have hΛ : witnessPointed I = 1 := ite_eq_left h0
      have hgood : matchingWeight W I 1 ≠ ⊥ := by
        rcases hi1 with h1 | h1 <;> simp [matchingWeight, Fin.sum_univ_two, hi0, h1, W]
      refine ⟨by rwa [hΛ], fun σ hne ↦ ?_⟩
      rw [hΛ] at hne ⊢
      rcases perm_fin_two_eq σ with rfl | rfl
      · exact absurd rfl hne
      · rw [show matchingWeight W I (Equiv.swap 0 1) = ⊥ by
          simp [matchingWeight, Fin.sum_univ_two, hi0, W]]
        exact WithBot.bot_lt_iff_ne_bot.mpr hgood
    · have hi01 : I.val.orderEmbOfFin I.property 0 = 1 ∧ I.val.orderEmbOfFin I.property 1 = 2 := by
        have hne0 : (I.val.orderEmbOfFin I.property 0).val ≠ 0 :=
          fun hz ↦ h0 (h0_iff.mpr (Fin.ext hz))
        have : (I.val.orderEmbOfFin I.property 0).val < (I.val.orderEmbOfFin I.property 1).val :=
          hlt
        have := (I.val.orderEmbOfFin I.property 0).isLt; have :=
          (I.val.orderEmbOfFin I.property 1).isLt
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hΛ : witnessPointed I = Equiv.swap 0 1 := ite_eq_right h0
      have hgood : matchingWeight W I (Equiv.swap 0 1) ≠ ⊥ := by
        simp [matchingWeight, Fin.sum_univ_two, hi01.1, hi01.2, W]
      refine ⟨by rwa [hΛ], fun σ hne ↦ ?_⟩
      rw [hΛ] at hne ⊢
      rcases perm_fin_two_eq σ with rfl | rfl
      · rw [show matchingWeight W I 1 = ⊥ by
          simp [matchingWeight, Fin.sum_univ_two, hi01.1, W]]
        exact WithBot.bot_lt_iff_ne_bot.mpr hgood
      · exact absurd rfl hne
  refine ⟨⟨W, hreal⟩, fun j I a ha ↦ ?_⟩
  have hne : W (I.val.orderEmbOfFin I.property a) (witnessPointed I a) ≠ ⊥ := fun hbot ↦
    (hreal I).1 (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, hbot⟩)
  match j with
  | ⟨0, _⟩ =>
    rw [show I.val.orderEmbOfFin I.property a = 0 from Fin.ext ha] at hne
    by_contra hne0
    have hval : (witnessPointed I a).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    exact hne (by simp [W, show witnessPointed I a ≠ 0 from fun h ↦ hval (congrArg Fin.val h)])
  | ⟨1, _⟩ =>
    rw [show I.val.orderEmbOfFin I.property a = 1 from Fin.ext ha] at hne
    by_contra hne1
    have hval : (witnessPointed I a).val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
    exact hne (by simp [W, show witnessPointed I a ≠ 1 from fun h ↦ hval (congrArg Fin.val h)])

/-- `witnessPointed` is coherent. -/
theorem isCoherent_witnessPointed : witnessPointed.IsCoherent :=
  isPointed_witnessPointed.1

/-- `witnessCoherentNotPointed` is coherent. -/
theorem isCoherent_witnessCoherentNotPointed : witnessCoherentNotPointed.IsCoherent := by
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then (i.val : ℝ) else 0
  refine ⟨W.map WithBot.some, fun I ↦
    ⟨by rw [matchingWeight_map_some]; exact WithBot.coe_ne_bot, fun σ hne ↦ ?_⟩⟩
  rcases perm_fin_two_eq σ with rfl | rfl
  · rw [matchingWeight_map_some, matchingWeight_map_some, WithBot.coe_lt_coe]
    have hlt : ((I.val.orderEmbOfFin I.property 0).val : ℝ) <
      ((I.val.orderEmbOfFin I.property 1).val : ℝ) :=
      Nat.cast_lt.mpr ((I.val.orderEmbOfFin I.property).strictMono (by decide : (0 : Fin 2) < 1))
    simp [Fin.sum_univ_two, W, witnessCoherentNotPointed, hlt]
  · exact absurd rfl hne

/-- `witnessCoherentNotPointed` is not pointed. -/
theorem not_isPointed_witnessCoherentNotPointed : ¬ witnessCoherentNotPointed.IsPointed := by
  rintro ⟨_, hpt⟩
  let I : RowSubset 3 2 := ⟨{0, 1}, by decide⟩
  have hi0 := (orderEmbOfFin_pair (by decide : (0 : Fin 3) < 1) I.property).1
  have := hpt 0 I 0 (by simp [I, hi0])
  simp [witnessCoherentNotPointed] at this

/-- `witnessNotCoherent` is not coherent. -/
theorem not_isCoherent_witnessNotCoherent : ¬ witnessNotCoherent.IsCoherent := by
  intro hcoh
  have hcard := card_colSupport_eq (n := 3) (r := 2) (by omega) hcoh 0
  have hall : witnessNotCoherent.colSupport 0 = Finset.univ := by
    ext i
    simp only [mem_colSupport, Finset.mem_univ, iff_true]
    fin_cases i
    · let I : RowSubset 3 2 := ⟨{0, 1}, by decide⟩
      have hi0 := (orderEmbOfFin_pair (by decide : (0 : Fin 3) < 1) I.property).1
      exact ⟨I, (mem_edges_iff _ I 0 0).mpr ⟨0, hi0, by simp [witnessNotCoherent, I]⟩⟩
    · let I : RowSubset 3 2 := ⟨{1, 2}, by decide⟩
      have hi0 := (orderEmbOfFin_pair (by decide : (1 : Fin 3) < 2) I.property).1
      exact ⟨I, (mem_edges_iff _ I 1 0).mpr ⟨0, hi0, by simp [witnessNotCoherent, I]⟩⟩
    · let I : RowSubset 3 2 := ⟨{0, 2}, by decide⟩
      have hi1 := (orderEmbOfFin_pair (by decide : (0 : Fin 3) < 2) I.property).2
      exact ⟨I, (mem_edges_iff _ I 2 0).mpr ⟨1, hi1, by simp [witnessNotCoherent, I]⟩⟩
  rw [hall, Finset.card_univ, Fintype.card_fin] at hcard; omega

end MatchingField

end PaperLib
