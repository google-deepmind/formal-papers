module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import PaperLib.LinearAlgebra.PiTensorProduct.SliceRank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.IntervalCases

/-!
# Partition Rank and Approximate Symmetry for Multilinear Forms

This module develops Naslund's **partition rank** and **approximate symmetry** for multilinear
forms `α : MultilinearMap R (fun _ : ι ↦ V) R`, bridges multilinear partition rank onto
`PiTensorProduct.coordPartitionRank` and `PiTensorProduct.partitionRank`, and provides the
`k = 2` bilinear rank bridge, explicit `Fin 4` unpacking, and sharp `ZMod 2` witnesses.

## Main declarations

* `MultilinearMap.bipartiteProd`, `_def`, `_apply`: bipartition product along `S : Finset ι`.
* `MultilinearMap.IsPartitionRankOne`, `MultilinearMap.HasPartitionRankLe`,
  `MultilinearMap.partitionRank`, `MultilinearMap.HasPartitionRankLe.finrank_bound`,
  `MultilinearMap.exists_hasPartitionRankLe`: partition rank `1`, bounded rank, `partitionRank`,
  and finite-dimensional upper bounds.
* `MultilinearMap.IsPartitionRankOne.isCoordPartitionRankAtMostOne`,
  `MultilinearMap.HasPartitionRankLe.hasCoordPartitionRankAtMost`,
  `MultilinearMap.coordPartitionRank_le_partitionRank`,
  `MultilinearMap.isPartitionRankOne_basis_iff`, `MultilinearMap.hasPartitionRankLe_basis_iff`,
  `MultilinearMap.partitionRank_eq_coordPartitionRank_of_basis`,
  `MultilinearMap.partitionRank_eq_piTensorProduct_of_basis`:
  bridges to `PiTensorProduct.coordPartitionRank` and `PiTensorProduct.partitionRank`.
* `MultilinearMap.IsApproxSymmetric`, `MultilinearMap.isApproxSymmetric_zero_iff_isSymmetric`,
  `MultilinearMap.isApproxSymmetric_iff_partitionRank_le`,
  `MultilinearMap.isApproxSymmetric_of_closure_eq_top`: approximate symmetry and generator
  reduction (`Subgroup.closure S = ⊤`).
* `MultilinearMap.partitionRank_fin_two_eq_finrank_range`: bilinear rank bridge for `k = 2`.
* `MultilinearMap.exists_decomp_fin_four_of_hasPartitionRankLe`: `7`-bucket `Fin 4` unpacking.
* `MultilinearMap.dotProductFinTwo`, `MultilinearMap.partitionRank_dotProductFinTwo_zmod_two`,
  `MultilinearMap.isApproxSymmetric_asymBilinearFinTwo_zmod_two`,
  `MultilinearMap.exists_not_hasPartitionRankLe_fin_one`: `Fin 2 → ZMod 2` and `Fin 1` witnesses.

## References

* Luka Milićević, *Approximately Symmetric Forms Far From Being Exactly Symmetric*,
  arXiv:2112.14755 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MultilinearMap

/-! ### Bipartite product of multilinear forms -/

section BipartiteHelpers

private lemma update_restrict {ι V : Type*} {P : ι → Prop} [DecidableEq ι]
    [DecidableEq {j // P j}] (v : ι → V) {i : ι} (hi : P i) (z : V) :
    (fun j : {j // P j} ↦ Function.update v i z j.val) =
      Function.update (fun j : {j // P j} ↦ v j.val) ⟨i, hi⟩ z := by
  ext j; by_cases hj : j = ⟨i, hi⟩
  · subst hj; simp
  · have hj' : j.val ≠ i := fun h ↦ hj (Subtype.ext h); simp [hj, hj']

private lemma sum_pad_lt {M : Type*} [AddCommMonoid M] {k m : ℕ} (hk : k ≤ m) (g : Fin k → M) :
    ∑ j : Fin m, (if hj : (j : ℕ) < k then g ⟨j, hj⟩ else 0) = ∑ i : Fin k, g i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < k)]
  have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < k),
      (if hj : (j : ℕ) < k then g ⟨j, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hz, add_zero]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

private lemma sum_smul_single {K : Type*} [Field K] {s : ℕ} (a : Fin s → K) :
    ∑ i : Fin s, a i • Pi.single i (1 : K) = a := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [Pi.single_eq_of_ne hbj.symm]
  · simp

end BipartiteHelpers

section BipartiteProd

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Product of `β` on `{i // i ∈ S}` and `γ` on `{i // i ∉ S}` along `S : Finset ι`. -/
@[expose] def bipartiteProd (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R where
  toFun v := β (fun i ↦ v i.val) * γ (fun i ↦ v i.val)
  map_update_add' {dec} v i x y := by
    classical
    by_cases hi : i ∈ S
    · have hc : ∀ z : V, (fun j : {j // j ∉ S} ↦ Function.update v i z j.val) = fun j ↦ v j.val :=
        fun z ↦ funext fun j ↦ Function.update_of_ne (fun h ↦ j.property (by rw [h]; exact hi)) z v
      simp only [update_restrict (P := (· ∈ S)) v hi, hc, β.map_update_add, add_mul]
    · have hc : ∀ z : V, (fun j : {j // j ∈ S} ↦ Function.update v i z j.val) = fun j ↦ v j.val :=
        fun z ↦ funext fun j ↦
          Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact j.property)) z v
      simp only [hc, update_restrict (P := (· ∉ S)) v hi, γ.map_update_add, mul_add]
  map_update_smul' {dec} v i c x := by
    classical
    by_cases hi : i ∈ S
    · have hc : ∀ z : V, (fun j : {j // j ∉ S} ↦ Function.update v i z j.val) = fun j ↦ v j.val :=
        fun z ↦ funext fun j ↦ Function.update_of_ne (fun h ↦ j.property (by rw [h]; exact hi)) z v
      simp only [update_restrict (P := (· ∈ S)) v hi, hc, β.map_update_smul, smul_eq_mul, mul_assoc]
    · have hc : ∀ z : V, (fun j : {j // j ∈ S} ↦ Function.update v i z j.val) = fun j ↦ v j.val :=
        fun z ↦ funext fun j ↦
          Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact j.property)) z v
      simp only [hc, update_restrict (P := (· ∉ S)) v hi, γ.map_update_smul, smul_eq_mul,
        mul_left_comm]

/-- Underlying function characterization of `MultilinearMap.bipartiteProd`. -/
theorem bipartiteProd_def (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    (bipartiteProd S β γ : (ι → V) → R) = fun v ↦ β (fun i ↦ v i.val) * γ (fun i ↦ v i.val) := rfl

@[simp, grind =] theorem bipartiteProd_apply (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) (v : ι → V) :
    bipartiteProd S β γ v = β (fun i ↦ v i.val) * γ (fun i ↦ v i.val) := rfl

@[simp] theorem bipartiteProd_zero_left (S : Finset ι)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S (0 : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R) γ = 0 := by
  ext v; simp

@[simp] theorem bipartiteProd_zero_right (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R) :
    bipartiteProd S β (0 : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) = 0 := by
  ext v; simp

@[simp] theorem bipartiteProd_smul_left (S : Finset ι) (c : R)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S (c • β) γ = c • bipartiteProd S β γ := by ext v; simp [mul_assoc]

@[simp] theorem bipartiteProd_smul_right (S : Finset ι) (c : R)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S β (c • γ) = c • bipartiteProd S β γ := by ext v; simp [mul_left_comm]

theorem bipartiteProd_add_left (S : Finset ι)
    (β₁ β₂ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S (β₁ + β₂) γ = bipartiteProd S β₁ γ + bipartiteProd S β₂ γ := by
  ext v; simp [add_mul]

theorem bipartiteProd_add_right (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ₁ γ₂ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S β (γ₁ + γ₂) = bipartiteProd S β γ₁ + bipartiteProd S β γ₂ := by
  ext v; simp [mul_add]

/-- Pulling back `MultilinearMap.bipartiteProd` along linear maps distributes across factors. -/
theorem bipartiteProd_compLinearMap {W : Type*} [AddCommMonoid W] [Module R W] (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) (φ : ι → (W →ₗ[R] V)) :
    (bipartiteProd S β γ).compLinearMap φ =
      bipartiteProd S (β.compLinearMap fun i ↦ φ i.val) (γ.compLinearMap fun i ↦ φ i.val) := rfl

/-- Reindexing `MultilinearMap.bipartiteProd` along `e : ι ≃ ι'` yields a bipartite product along
`S.map e.toEmbedding`. -/
theorem bipartiteProd_domDomCongr {ι' : Type*} (e : ι ≃ ι') (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    (bipartiteProd S β γ).domDomCongr e =
      bipartiteProd (S.map e.toEmbedding)
        (β.domDomCongr (Equiv.subtypeEquiv e fun _ ↦ (Finset.mem_map' e.toEmbedding).symm))
        (γ.domDomCongr
          (Equiv.subtypeEquiv e fun _ ↦ (not_congr (Finset.mem_map' e.toEmbedding)).symm)) := rfl

end BipartiteProd

section BipartiteProdRing
variable {R ι V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]

@[simp] theorem bipartiteProd_neg_left (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S (-β) γ = -bipartiteProd S β γ := by ext v; simp

@[simp] theorem bipartiteProd_neg_right (S : Finset ι)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    bipartiteProd S β (-γ) = -bipartiteProd S β γ := by ext v; simp

end BipartiteProdRing

/-! ### Partition rank `1`, bounded partition rank, and `partitionRank` -/

section PartitionRankSemiring

variable {R ι V : Type*} [CommSemiring R] [Fintype ι] [AddCommMonoid V] [Module R V]

/-- `α` has **partition rank one** if it factors as `bipartiteProd S β γ` with `S, Sᶜ` nonempty. -/
@[expose] def IsPartitionRankOne (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) : Prop := by
  classical
  exact ∃ (S : Finset ι), S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∃ (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
      (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R), α = bipartiteProd S β γ

/-- Definitional unfolding of `MultilinearMap.IsPartitionRankOne` with `DecidableEq ι`. -/
theorem isPartitionRankOne_def [DecidableEq ι]
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.IsPartitionRankOne ↔ ∃ (S : Finset ι), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∃ (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
        (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R),
        α = bipartiteProd S β γ := by
  classical simp only [IsPartitionRankOne, ← Finset.ne_empty_iff_nonempty, ne_eq,
    Finset.compl_eq_empty_iff]

theorem isPartitionRankOne_iff (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.IsPartitionRankOne ↔ ∃ (S : Finset ι), S.Nonempty ∧ (∃ i : ι, i ∉ S) ∧
      ∃ (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
        (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R),
        α = bipartiteProd S β γ := by
  classical simp [isPartitionRankOne_def, Finset.Nonempty]

/-- `α` has **partition rank at most `m`** if it is a sum of `k ≤ m` partition-rank-one forms. -/
@[expose] def HasPartitionRankLe
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) : Prop :=
  ∃ (k : ℕ), k ≤ m ∧ ∃ (f : Fin k → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R),
    (∀ i, (f i).IsPartitionRankOne) ∧ α = ∑ i, f i

theorem hasPartitionRankLe_def (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) :
    α.HasPartitionRankLe m ↔ ∃ (k : ℕ), k ≤ m ∧
      ∃ (f : Fin k → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R),
      (∀ i, (f i).IsPartitionRankOne) ∧ α = ∑ i, f i := Iff.rfl

/-- **Naslund's partition rank** of `α`: `sInf {m : ℕ | α.HasPartitionRankLe m}`. -/
@[expose] noncomputable def partitionRank
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) : ℕ :=
  sInf {m : ℕ | α.HasPartitionRankLe m}

theorem partitionRank_def (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.partitionRank = sInf {m : ℕ | α.HasPartitionRankLe m} := rfl

@[simp, grind =] theorem hasPartitionRankLe_zero_iff
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} :
    α.HasPartitionRankLe 0 ↔ α = 0 := by
  refine ⟨?_, fun h ↦ h ▸ ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, by simp⟩⟩
  rintro ⟨k, hk, f, _, rfl⟩; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; simp

theorem HasPartitionRankLe.mono {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m n : ℕ}
    (h : α.HasPartitionRankLe m) (hmn : m ≤ n) : α.HasPartitionRankLe n :=
  let ⟨k, hk, f, hf, hs⟩ := h; ⟨k, hk.trans hmn, f, hf, hs⟩

theorem HasPartitionRankLe.zero :
    (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R).HasPartitionRankLe 0 :=
  hasPartitionRankLe_zero_iff.mpr rfl

theorem HasPartitionRankLe.of_isPartitionRankOne
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsPartitionRankOne) : α.HasPartitionRankLe 1 :=
  ⟨1, le_rfl, fun _ ↦ α, fun _ ↦ h, by simp⟩

/-- Subadditivity of `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.add {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m₁ m₂ : ℕ}
    (h₁ : α₁.HasPartitionRankLe m₁) (h₂ : α₂.HasPartitionRankLe m₂) :
    (α₁ + α₂).HasPartitionRankLe (m₁ + m₂) := by
  rcases h₁ with ⟨k₁, hk₁, f₁, hf₁, rfl⟩; rcases h₂ with ⟨k₂, hk₂, f₂, hf₂, rfl⟩
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, Fin.addCases f₁ f₂,
    Fin.addCases (fun a ↦ by simpa using hf₁ a) (fun b ↦ by simpa using hf₂ b), ?_⟩
  rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Scalar multiples preserve `MultilinearMap.IsPartitionRankOne`. -/
theorem IsPartitionRankOne.smul {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (c : R) (h : α.IsPartitionRankOne) : (c • α).IsPartitionRankOne := by
  rw [isPartitionRankOne_iff] at h ⊢; rcases h with ⟨S, hS, hSc, β, γ, rfl⟩
  exact ⟨S, hS, hSc, c • β, γ, (bipartiteProd_smul_left S c β γ).symm⟩

/-- Scalar multiples preserve `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.smul {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ}
    (c : R) (h : α.HasPartitionRankLe m) : (c • α).HasPartitionRankLe m :=
  let ⟨k, hk, f, hf, hs⟩ := h; ⟨k, hk, fun i ↦ c • f i, fun i ↦ (hf i).smul c, hs ▸ Finset.smul_sum⟩

/-- Finite sums preserve bounded partition rank subadditively. -/
theorem HasPartitionRankLe.sum {κ : Type*} (s : Finset κ)
    {f : κ → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : κ → ℕ}
    (hf : ∀ a ∈ s, (f a).HasPartitionRankLe (m a)) :
    (∑ a ∈ s, f a).HasPartitionRankLe (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Precomposing with a family of linear maps preserves `MultilinearMap.IsPartitionRankOne`. -/
theorem IsPartitionRankOne.compLinearMap {W : Type*} [AddCommMonoid W] [Module R W]
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : α.IsPartitionRankOne)
    (φ : ι → (W →ₗ[R] V)) :
    (α.compLinearMap φ).IsPartitionRankOne := by
  rw [isPartitionRankOne_iff] at h ⊢; rcases h with ⟨S, hS, hSc, β, γ, rfl⟩
  exact ⟨S, hS, hSc, β.compLinearMap fun i ↦ φ i.val, γ.compLinearMap fun i ↦ φ i.val, rfl⟩

/-- Precomposing with a family of linear maps preserves `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.compLinearMap {W : Type*} [AddCommMonoid W] [Module R W]
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ} (h : α.HasPartitionRankLe m)
    (φ : ι → (W →ₗ[R] V)) : (α.compLinearMap φ).HasPartitionRankLe m := by
  rcases h with ⟨k, hk, f, hf, rfl⟩
  exact ⟨k, hk, fun i ↦ (f i).compLinearMap φ, fun i ↦ (hf i).compLinearMap φ, by ext w; simp⟩

/-- Reindexing coordinates preserves `MultilinearMap.IsPartitionRankOne`. -/
theorem IsPartitionRankOne.domDomCongr {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : α.IsPartitionRankOne) :
    (α.domDomCongr e).IsPartitionRankOne := by
  rw [isPartitionRankOne_iff] at h ⊢; rcases h with ⟨S, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, β, γ, rfl⟩
  refine ⟨S.map e.toEmbedding, ⟨e i₀, Finset.mem_map_of_mem _ hi₀⟩,
    ⟨e i₁, fun hmem ↦ hi₁ ((Finset.mem_map' e.toEmbedding).mp hmem)⟩,
    β.domDomCongr (Equiv.subtypeEquiv e fun _ ↦ (Finset.mem_map' e.toEmbedding).symm),
    γ.domDomCongr (Equiv.subtypeEquiv e fun _ ↦ (not_congr (Finset.mem_map' e.toEmbedding)).symm),
    bipartiteProd_domDomCongr e S β γ⟩

/-- Reindexing coordinates preserves `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.domDomCongr {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ} (h : α.HasPartitionRankLe m) :
    (α.domDomCongr e).HasPartitionRankLe m := by
  rcases h with ⟨k, hk, f, hf, rfl⟩
  exact ⟨k, hk, fun i ↦ (f i).domDomCongr e, fun i ↦ (hf i).domDomCongr e, by ext v; simp⟩

@[simp] theorem hasPartitionRankLe_domDomCongr_iff {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) :
    (α.domDomCongr e).HasPartitionRankLe m ↔ α.HasPartitionRankLe m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.domDomCongr e⟩
  have hsymm := h.domDomCongr e.symm
  rwa [show (α.domDomCongr e).domDomCongr e.symm = α by
    rw [← domDomCongr_trans, Equiv.self_trans_symm]; rfl] at hsymm

/-- Whenever `2 ≤ Fintype.card ι`, the zero multilinear form has partition rank one. -/
theorem isPartitionRankOne_zero (hι : 2 ≤ Fintype.card ι) :
    (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R).IsPartitionRankOne := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le Nat.one_lt_two hι)
  rw [isPartitionRankOne_iff]
  exact ⟨{i₀}, ⟨i₀, Finset.mem_singleton_self i₀⟩, ⟨i₁, by simp [hne.symm]⟩,
    0, 0, (bipartiteProd_zero_left {i₀} 0).symm⟩

/-- Under `2 ≤ Fintype.card ι`, `α.HasPartitionRankLe m` means `α` sums `m` rank-`1` forms. -/
theorem hasPartitionRankLe_iff_fin (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) :
    α.HasPartitionRankLe m ↔ ∃ (f : Fin m → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R),
      (∀ i, (f i).IsPartitionRankOne) ∧ α = ∑ i, f i := by
  refine ⟨?_, fun ⟨f, hf, hsum⟩ ↦ ⟨m, le_rfl, f, hf, hsum⟩⟩
  rintro ⟨k, hk, f, hf, rfl⟩
  refine ⟨fun j ↦ if hj : (j : ℕ) < k then f ⟨j, hj⟩ else 0, fun j ↦ ?_, (sum_pad_lt hk f).symm⟩
  by_cases hj : (j : ℕ) < k <;> simp [hj, hf, isPartitionRankOne_zero hι]

private noncomputable def multilinearOfArray {R S κ V : Type*} [CommSemiring R] [Fintype S]
    [AddCommMonoid V] [Module R V] [Fintype κ] (b : Module.Basis κ R V) (g : (S → κ) → R) :
    MultilinearMap (RingHom.id R) (fun _ : S ↦ V) R := by
  classical
  exact ∑ x : S → κ, (MultilinearMap.mkPiRing R S (g x)).compLinearMap fun i ↦ b.coord (x i)

private lemma multilinearOfArray_apply_basis {R S κ V : Type*} [CommSemiring R] [Fintype S]
    [AddCommMonoid V] [Module R V] [Fintype κ] (b : Module.Basis κ R V) (g : (S → κ) → R)
    (y : S → κ) : multilinearOfArray b g (fun i ↦ b (y i)) = g y := by
  classical
  unfold multilinearOfArray
  simp only [sum_apply, compLinearMap_apply, mkPiRing_apply, smul_eq_mul,
    Module.Basis.coord_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    have hprod : (∏ i : S, (b.repr (b (y i))) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [b.repr_self]; exact Finsupp.single_eq_of_ne hi₀)
    rw [hprod, zero_mul]
  · simp

private lemma multilinear_ext_basis {R ι κ V : Type*} [CommSemiring R] [Finite ι]
    [AddCommMonoid V] [Module R V] (b : Module.Basis κ R V)
    {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∀ x : ι → κ, α₁ (fun i ↦ b (x i)) = α₂ (fun i ↦ b (x i))) : α₁ = α₂ := by
  classical
  cases nonempty_fintype ι
  have hl : PiTensorProduct.lift α₁ = PiTensorProduct.lift α₂ :=
    (Basis.piTensorProduct fun _ : ι ↦ b).ext fun x ↦ by
      simp only [Basis.piTensorProduct_apply, PiTensorProduct.lift.tprod]
      exact h x
  exact PiTensorProduct.lift.injective hl

/-- Evaluating a partition-rank-one multilinear form along any `ι`-indexed family yields a
coordinate partition-rank-one array. -/
theorem IsPartitionRankOne.isCoordPartitionRankAtMostOne {κ : Type*} (f : ι → κ → V)
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : α.IsPartitionRankOne) :
    PiTensorProduct.IsCoordPartitionRankAtMostOne R (fun _ : ι ↦ κ)
      (fun x ↦ α (fun i ↦ f i (x i))) := by
  classical
  rw [isPartitionRankOne_iff] at h
  rcases h with ⟨S, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, β, γ, rfl⟩
  exact PiTensorProduct.isCoordPartitionRankAtMostOne_iff.mpr
    ⟨(S : Set ι), ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩,
      fun u ↦ β (fun i ↦ f i.val (u ⟨i.val, i.property⟩)),
      fun v ↦ γ (fun i ↦ f i.val (v ⟨i.val, i.property⟩)), rfl⟩

/-- Under `2 ≤ Fintype.card ι`, evaluating a bounded-partition-rank multilinear form along any
`ι`-indexed family preserves the rank bound for coordinate partition rank. -/
theorem HasPartitionRankLe.hasCoordPartitionRankAtMost (hι : 2 ≤ Fintype.card ι) {κ : Type*}
    (f : ι → κ → V) {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ}
    (h : α.HasPartitionRankLe m) :
    PiTensorProduct.HasCoordPartitionRankAtMost R (fun _ : ι ↦ κ) m
      (fun x ↦ α (fun i ↦ f i (x i))) := by
  rw [hasPartitionRankLe_iff_fin hι] at h
  rcases h with ⟨g, hg, rfl⟩
  exact PiTensorProduct.hasCoordPartitionRankAtMost_iff.mpr
    ⟨fun a x ↦ g a (fun i ↦ f i (x i)), fun a ↦ (hg a).isCoordPartitionRankAtMostOne f,
      by ext x; simp⟩

/-- Under `2 ≤ Fintype.card ι`, coordinate partition rank of an evaluated multilinear form is at
most its multilinear partition rank. -/
theorem coordPartitionRank_le_partitionRank (hι : 2 ≤ Fintype.card ι) {κ : Type*}
    (f : ι → κ → V) {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∃ n : ℕ, α.HasPartitionRankLe n) :
    PiTensorProduct.coordPartitionRank R (fun _ : ι ↦ κ)
      (fun x ↦ α (fun i ↦ f i (x i))) ≤ α.partitionRank := by
  rw [PiTensorProduct.coordPartitionRank_def]
  exact Nat.sInf_le ((Nat.sInf_mem (s := {m : ℕ | α.HasPartitionRankLe m})
    h).hasCoordPartitionRankAtMost hι f)

/-- With a finite basis `b : Module.Basis κ R V`, `α.IsPartitionRankOne` is equivalent to
coordinate partition rank at most one on its basis array `x ↦ α (fun i ↦ b (x i))`. -/
theorem isPartitionRankOne_basis_iff {κ : Type*} [Finite κ] (b : Module.Basis κ R V)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.IsPartitionRankOne ↔ PiTensorProduct.IsCoordPartitionRankAtMostOne R (fun _ : ι ↦ κ)
      (fun x ↦ α (fun i ↦ b (x i))) := by
  refine ⟨fun h ↦ h.isCoordPartitionRankAtMostOne (fun _ ↦ b), fun h ↦ ?_⟩
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [PiTensorProduct.isCoordPartitionRankAtMostOne_iff] at h
  rcases h with ⟨S, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, u, v, huv⟩
  let S₀ : Finset ι := Finset.univ.filter (· ∈ S)
  have hS₀ : S₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hSc₀ : ∃ i : ι, i ∉ S₀ := ⟨i₁, fun hmem ↦ hi₁ (Finset.mem_filter.mp hmem).2⟩
  let u₀ : ({i // i ∈ S₀} → κ) → R := fun y ↦
    u fun i ↦ y ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
  let v₀ : ({i // i ∉ S₀} → κ) → R := fun z ↦
    v fun i ↦ z ⟨i.val, fun hmem ↦ i.property (Finset.mem_filter.mp hmem).2⟩
  refine (isPartitionRankOne_iff α).mpr
    ⟨S₀, hS₀, hSc₀, multilinearOfArray b u₀, multilinearOfArray b v₀,
      multilinear_ext_basis b fun x ↦ ?_⟩
  have hval := congrFun huv x
  simp only [bipartiteProd_apply]
  rw [multilinearOfArray_apply_basis b u₀ (fun i ↦ x i.val),
    multilinearOfArray_apply_basis b v₀ (fun i ↦ x i.val)]
  exact hval

/-- With a finite basis `b : Module.Basis κ R V` and `2 ≤ Fintype.card ι`,
`α.HasPartitionRankLe m` is equivalent to `PiTensorProduct.HasCoordPartitionRankAtMost`. -/
theorem hasPartitionRankLe_basis_iff {κ : Type*} [Finite κ] (b : Module.Basis κ R V)
    (hι : 2 ≤ Fintype.card ι) (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) :
    α.HasPartitionRankLe m ↔ PiTensorProduct.HasCoordPartitionRankAtMost R (fun _ : ι ↦ κ) m
      (fun x ↦ α (fun i ↦ b (x i))) := by
  refine ⟨fun h ↦ h.hasCoordPartitionRankAtMost hι (fun _ ↦ b), fun h ↦ ?_⟩
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [PiTensorProduct.hasCoordPartitionRankAtMost_iff] at h
  rcases h with ⟨g, hg, hsum⟩
  let f : Fin m → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R :=
    fun a ↦ multilinearOfArray b (g a)
  refine (hasPartitionRankLe_iff_fin hι α m).mpr ⟨f, fun a ↦ ?_, multilinear_ext_basis b fun x ↦ ?_⟩
  · exact (isPartitionRankOne_basis_iff b (f a)).mpr
      (by simpa [f, multilinearOfArray_apply_basis] using hg a)
  · simp only [f, sum_apply, multilinearOfArray_apply_basis]
    rw [← Finset.sum_apply]; exact (congrFun hsum x).symm

/-- With a finite basis `b : Module.Basis κ R V` and `2 ≤ Fintype.card ι`, multilinear
`partitionRank` coincides with `PiTensorProduct.coordPartitionRank` on its basis array. -/
theorem partitionRank_eq_coordPartitionRank_of_basis {κ : Type*} [Finite κ]
    (b : Module.Basis κ R V) (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.partitionRank = PiTensorProduct.coordPartitionRank R (fun _ : ι ↦ κ)
      (fun x ↦ α (fun i ↦ b (x i))) := by
  simp only [partitionRank_def, PiTensorProduct.coordPartitionRank_def,
    hasPartitionRankLe_basis_iff b hι α]

/-- With a finite basis `b : Module.Basis κ R V` and `2 ≤ Fintype.card ι`, multilinear
`partitionRank` coincides with `PiTensorProduct.partitionRank` via `PiTensorProduct.piFunEquiv`. -/
theorem partitionRank_eq_piTensorProduct_of_basis {κ : Type*} [Finite κ]
    (b : Module.Basis κ R V) (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.partitionRank = PiTensorProduct.partitionRank R (fun _ : ι ↦ κ → R)
      ((PiTensorProduct.piFunEquiv (R := R) (fun _ : ι ↦ κ)).symm fun x ↦ α (fun i ↦ b (x i))) :=
  (partitionRank_eq_coordPartitionRank_of_basis b hι α).trans
    (PiTensorProduct.partitionRank_piFunEquiv_symm _).symm

/-- Basis upper bound: a finite `κ`-basis of `V` and `2 ≤ Fintype.card ι` give
`α.HasPartitionRankLe (Fintype.card κ)`. -/
theorem hasPartitionRankLe_card_of_basis {κ : Type*} [Fintype κ] (b : Module.Basis κ R V)
    (hι : 2 ≤ Fintype.card ι) (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.HasPartitionRankLe (Fintype.card κ) := by
  obtain ⟨i₀, _, _⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le Nat.one_lt_two hι)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (hasPartitionRankLe_basis_iff b hι α _).mpr
    (PiTensorProduct.coordPartitionRank_le_iff.mp
      ((PiTensorProduct.coordPartitionRank_le_coordSliceRank hι _).trans
        (PiTensorProduct.coordSliceRank_le_card i₀ _)))

/-- Finite-free `Module.finrank` upper bound on partition rank. -/
theorem HasPartitionRankLe.finrank_bound [StrongRankCondition R] [Module.Free R V]
    [Module.Finite R V] (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.HasPartitionRankLe (Module.finrank R V) := by
  let b := Module.Free.chooseBasis R V
  simpa [Module.finrank_eq_card_basis b] using hasPartitionRankLe_card_of_basis b hι α

theorem partitionRank_le_of_hasPartitionRankLe
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ}
    (h : α.HasPartitionRankLe m) : α.partitionRank ≤ m := Nat.sInf_le h

theorem hasPartitionRankLe_partitionRank {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∃ n : ℕ, α.HasPartitionRankLe n) : α.HasPartitionRankLe α.partitionRank :=
  Nat.sInf_mem (s := {m : ℕ | α.HasPartitionRankLe m}) h

theorem partitionRank_le_iff {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∃ n : ℕ, α.HasPartitionRankLe n) {m : ℕ} : α.partitionRank ≤ m ↔ α.HasPartitionRankLe m :=
  ⟨fun hle ↦ (hasPartitionRankLe_partitionRank h).mono hle, partitionRank_le_of_hasPartitionRankLe⟩

@[simp] theorem partitionRank_zero :
    (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R).partitionRank = 0 :=
  Nat.eq_zero_of_le_zero (partitionRank_le_of_hasPartitionRankLe HasPartitionRankLe.zero)

theorem partitionRank_eq_zero_iff {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∃ n : ℕ, α.HasPartitionRankLe n) : α.partitionRank = 0 ↔ α = 0 := by
  rw [← Nat.le_zero, partitionRank_le_iff h, hasPartitionRankLe_zero_iff]

theorem partitionRank_add_le {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h₁ : ∃ n : ℕ, α₁.HasPartitionRankLe n) (h₂ : ∃ n : ℕ, α₂.HasPartitionRankLe n) :
    (α₁ + α₂).partitionRank ≤ α₁.partitionRank + α₂.partitionRank :=
  partitionRank_le_of_hasPartitionRankLe
    ((hasPartitionRankLe_partitionRank h₁).add (hasPartitionRankLe_partitionRank h₂))

theorem partitionRank_smul_le {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : ∃ n : ℕ, α.HasPartitionRankLe n) (c : R) : (c • α).partitionRank ≤ α.partitionRank :=
  partitionRank_le_of_hasPartitionRankLe ((hasPartitionRankLe_partitionRank h).smul c)

theorem partitionRank_sum_le {κ : Type*} (s : Finset κ)
    {f : κ → MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (hf : ∀ a ∈ s, ∃ n : ℕ, (f a).HasPartitionRankLe n) :
    (∑ a ∈ s, f a).partitionRank ≤ ∑ a ∈ s, (f a).partitionRank :=
  partitionRank_le_of_hasPartitionRankLe
    (HasPartitionRankLe.sum s fun a ha ↦ hasPartitionRankLe_partitionRank (hf a ha))

@[simp] theorem partitionRank_domDomCongr {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    (α.domDomCongr e).partitionRank = α.partitionRank :=
  by simp only [partitionRank_def, hasPartitionRankLe_domDomCongr_iff]

theorem partitionRank_compLinearMap_le {W : Type*} [AddCommMonoid W] [Module R W]
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : ∃ n : ℕ, α.HasPartitionRankLe n)
    (φ : ι → (W →ₗ[R] V)) : (α.compLinearMap φ).partitionRank ≤ α.partitionRank :=
  partitionRank_le_of_hasPartitionRankLe ((hasPartitionRankLe_partitionRank h).compLinearMap φ)

end PartitionRankSemiring

section PartitionRankRing
variable {R ι V : Type*} [CommRing R] [Fintype ι] [AddCommMonoid V] [Module R V]

/-- Negation preserves `MultilinearMap.IsPartitionRankOne`. -/
theorem IsPartitionRankOne.neg {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsPartitionRankOne) : (-α).IsPartitionRankOne := by
  rw [isPartitionRankOne_iff] at h ⊢; rcases h with ⟨S, hS, hSc, β, γ, rfl⟩
  exact ⟨S, hS, hSc, -β, γ, (bipartiteProd_neg_left S β γ).symm⟩

/-- Negation preserves `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.neg {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m : ℕ}
    (h : α.HasPartitionRankLe m) : (-α).HasPartitionRankLe m := by
  rcases h with ⟨k, hk, f, hf, rfl⟩
  exact ⟨k, hk, fun i ↦ -f i, fun i ↦ (hf i).neg, by rw [Finset.sum_neg_distrib]⟩

@[simp] theorem hasPartitionRankLe_neg_iff
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) (m : ℕ) :
    (-α).HasPartitionRankLe m ↔ α.HasPartitionRankLe m :=
  ⟨fun h ↦ neg_neg α ▸ h.neg, HasPartitionRankLe.neg⟩

/-- Subtraction bound for `MultilinearMap.HasPartitionRankLe`. -/
theorem HasPartitionRankLe.sub {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {m₁ m₂ : ℕ}
    (h₁ : α₁.HasPartitionRankLe m₁) (h₂ : α₂.HasPartitionRankLe m₂) :
    (α₁ - α₂).HasPartitionRankLe (m₁ + m₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

@[simp] theorem partitionRank_neg (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    (-α).partitionRank = α.partitionRank := by
  simp only [partitionRank_def, hasPartitionRankLe_neg_iff]

/-- Subtraction subadditivity of `partitionRank` for forms of finite partition rank. -/
theorem partitionRank_sub_le {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h₁ : ∃ n : ℕ, α₁.HasPartitionRankLe n) (h₂ : ∃ n : ℕ, α₂.HasPartitionRankLe n) :
    (α₁ - α₂).partitionRank ≤ α₁.partitionRank + α₂.partitionRank := by
  rw [sub_eq_add_neg, ← partitionRank_neg α₂]
  exact partitionRank_add_le h₁ (by simpa only [hasPartitionRankLe_neg_iff] using h₂)

end PartitionRankRing

section PartitionRankField
variable {K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Over a field `K` and finite-dimensional `V` with `2 ≤ Fintype.card ι`, every scalar
multilinear form has finite partition rank. -/
theorem exists_hasPartitionRankLe (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) : ∃ n : ℕ, α.HasPartitionRankLe n :=
  ⟨Module.finrank K V, HasPartitionRankLe.finrank_bound hι α⟩

theorem hasPartitionRankLe_partitionRank_of_finite (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) : α.HasPartitionRankLe α.partitionRank :=
  hasPartitionRankLe_partitionRank (exists_hasPartitionRankLe hι α)

theorem partitionRank_le_iff_of_finite (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) {m : ℕ} :
    α.partitionRank ≤ m ↔ α.HasPartitionRankLe m :=
  partitionRank_le_iff (exists_hasPartitionRankLe hι α)

theorem partitionRank_eq_zero_iff_of_finite (hι : 2 ≤ Fintype.card ι)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) : α.partitionRank = 0 ↔ α = 0 :=
  partitionRank_eq_zero_iff (exists_hasPartitionRankLe hι α)

theorem partitionRank_add_le_of_finite (hι : 2 ≤ Fintype.card ι)
    (α₁ α₂ : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) :
    (α₁ + α₂).partitionRank ≤ α₁.partitionRank + α₂.partitionRank :=
  partitionRank_add_le (exists_hasPartitionRankLe hι α₁) (exists_hasPartitionRankLe hι α₂)

theorem partitionRank_sub_le_of_finite (hι : 2 ≤ Fintype.card ι)
    (α₁ α₂ : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) :
    (α₁ - α₂).partitionRank ≤ α₁.partitionRank + α₂.partitionRank :=
  partitionRank_sub_le (exists_hasPartitionRankLe hι α₁) (exists_hasPartitionRankLe hι α₂)

theorem partitionRank_smul_le_of_finite (hι : 2 ≤ Fintype.card ι) (c : K)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) :
    (c • α).partitionRank ≤ α.partitionRank :=
  partitionRank_smul_le (exists_hasPartitionRankLe hι α) c

theorem partitionRank_sum_le_of_finite {κ : Type*} (hι : 2 ≤ Fintype.card ι) (s : Finset κ)
    (f : κ → MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) :
    (∑ a ∈ s, f a).partitionRank ≤ ∑ a ∈ s, (f a).partitionRank :=
  partitionRank_sum_le s fun a _ ↦ exists_hasPartitionRankLe hι (f a)

theorem partitionRank_compLinearMap_le_of_finite {W : Type*} [AddCommGroup W] [Module K W]
    (hι : 2 ≤ Fintype.card ι) (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K)
    (φ : ι → (W →ₗ[K] V)) :
    (α.compLinearMap φ).partitionRank ≤ α.partitionRank :=
  partitionRank_compLinearMap_le (exists_hasPartitionRankLe hι α) φ

end PartitionRankField

/-! ### Approximate symmetry -/

section ApproxSymmetric

variable {R ι V : Type*} [CommRing R] [Fintype ι] [AddCommMonoid V] [Module R V]

/-- A form `α` is **`d`-approximately symmetric** if `(α - α.domDomCongr σ)` has partition rank
at most `d` for every permutation `σ : Equiv.Perm ι`. -/
@[expose] def IsApproxSymmetric (d : ℕ)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) : Prop :=
  ∀ σ : Equiv.Perm ι, (α - α.domDomCongr σ).HasPartitionRankLe d

theorem isApproxSymmetric_def (d : ℕ) (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    α.IsApproxSymmetric d = ∀ σ : Equiv.Perm ι, (α - α.domDomCongr σ).HasPartitionRankLe d := rfl

@[grind =] theorem isApproxSymmetric_iff {d : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} :
    α.IsApproxSymmetric d ↔ ∀ σ : Equiv.Perm ι, (α - α.domDomCongr σ).HasPartitionRankLe d :=
  Iff.rfl

theorem IsApproxSymmetric.mono {d₁ d₂ : ℕ} {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsApproxSymmetric d₁) (hd : d₁ ≤ d₂) : α.IsApproxSymmetric d₂ :=
  fun σ ↦ (h σ).mono hd

theorem IsSymmetric.isApproxSymmetric {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsSymmetric) : α.IsApproxSymmetric 0 := fun σ ↦ by rw [h σ, sub_self]; exact .zero

/-- `0`-approximate symmetry is equivalent to exact symmetry. -/
theorem isApproxSymmetric_zero_iff_isSymmetric
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} :
    α.IsApproxSymmetric 0 ↔ α.IsSymmetric := by
  simp only [isApproxSymmetric_iff, hasPartitionRankLe_zero_iff, sub_eq_zero]
  exact ⟨fun h σ ↦ (h σ).symm, fun h σ ↦ (h σ).symm⟩

theorem IsApproxSymmetric.zero (d : ℕ) :
    (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R).IsApproxSymmetric d :=
  IsSymmetric.zero.isApproxSymmetric.mono (Nat.zero_le d)

theorem IsApproxSymmetric.add {d₁ d₂ : ℕ} {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h₁ : α₁.IsApproxSymmetric d₁) (h₂ : α₂.IsApproxSymmetric d₂) :
    (α₁ + α₂).IsApproxSymmetric (d₁ + d₂) := fun σ ↦ by
  rw [show (α₁ + α₂) - (α₁ + α₂).domDomCongr σ =
    (α₁ - α₁.domDomCongr σ) + (α₂ - α₂.domDomCongr σ) by ext v; simp; ring]
  exact (h₁ σ).add (h₂ σ)

theorem IsApproxSymmetric.neg {d : ℕ} {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsApproxSymmetric d) : (-α).IsApproxSymmetric d := fun σ ↦ by
  rw [show (-α) - (-α).domDomCongr σ = -(α - α.domDomCongr σ) by ext v; simp; ring]
  exact (h σ).neg

theorem IsApproxSymmetric.sub {d₁ d₂ : ℕ} {α₁ α₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h₁ : α₁.IsApproxSymmetric d₁) (h₂ : α₂.IsApproxSymmetric d₂) :
    (α₁ - α₂).IsApproxSymmetric (d₁ + d₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsApproxSymmetric.smul {d : ℕ} (c : R) {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.IsApproxSymmetric d) : (c • α).IsApproxSymmetric d := fun σ ↦ by
  rw [show (c • α) - (c • α).domDomCongr σ = c • (α - α.domDomCongr σ) by ext v; simp; ring]
  exact (h σ).smul c

theorem IsApproxSymmetric.compLinearMap {W : Type*} [AddCommMonoid W] [Module R W] {d : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : α.IsApproxSymmetric d)
    (φ : W →ₗ[R] V) :
    (α.compLinearMap fun _ ↦ φ).IsApproxSymmetric d := fun σ ↦ (h σ).compLinearMap fun _ ↦ φ

theorem IsApproxSymmetric.domDomCongr {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') {d : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} (h : α.IsApproxSymmetric d) :
    (α.domDomCongr e).IsApproxSymmetric d := fun σ' ↦ by
  let σ : Equiv.Perm ι := (e.trans σ').trans e.symm
  have heq : (α.domDomCongr e).domDomCongr σ' = (α.domDomCongr σ).domDomCongr e := by
    rw [← domDomCongr_trans, ← domDomCongr_trans]; congr 1; ext i; simp [σ]
  rw [show α.domDomCongr e - (α.domDomCongr e).domDomCongr σ' =
    (α - α.domDomCongr σ).domDomCongr e by rw [heq]; rfl]
  exact (h σ).domDomCongr e

theorem isApproxSymmetric_domDomCongr_iff {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (d : ℕ)
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R) :
    (α.domDomCongr e).IsApproxSymmetric d ↔ α.IsApproxSymmetric d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.domDomCongr e⟩
  have hsymm := h.domDomCongr e.symm
  rwa [show (α.domDomCongr e).domDomCongr e.symm = α by
    rw [← domDomCongr_trans, Equiv.self_trans_symm]; rfl] at hsymm

/-- Any form of partition rank at most `r` is `2 * r`-approximately symmetric. -/
theorem HasPartitionRankLe.isApproxSymmetric {r : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    (h : α.HasPartitionRankLe r) : α.IsApproxSymmetric (2 * r) := fun σ ↦ by
  rw [two_mul]; exact h.sub (h.domDomCongr σ)

/-- **Generator criterion for approximate symmetry**: if `S` generates `Equiv.Perm ι` and `W` is
a permutation-invariant additive subgroup of forms of partition rank `≤ d`, then
`∀ τ ∈ S, α - α.domDomCongr τ ∈ W` implies `α.IsApproxSymmetric d`. -/
theorem isApproxSymmetric_of_closure_eq_top {d : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R}
    {S : Set (Equiv.Perm ι)} (hS : Subgroup.closure S = ⊤)
    (W : AddSubgroup (MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R))
    (hW_rank : ∀ f ∈ W, f.HasPartitionRankLe d)
    (hW_perm : ∀ f ∈ W, ∀ σ : Equiv.Perm ι, f.domDomCongr σ ∈ W)
    (hW_gen : ∀ τ ∈ S, α - α.domDomCongr τ ∈ W) : α.IsApproxSymmetric d := by
  let H : Subgroup (Equiv.Perm ι) :=
    { carrier := {σ : Equiv.Perm ι | α - α.domDomCongr σ ∈ W}
      one_mem' := by
        rw [Set.mem_ofPred_eq, show α - α.domDomCongr 1 = 0 by ext v; simp]; exact W.zero_mem
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        rw [Set.mem_ofPred_eq, show α - α.domDomCongr (σ * τ) =
          (α - α.domDomCongr σ) + (α - α.domDomCongr τ).domDomCongr σ by
            ext v; simp [Equiv.Perm.mul_apply]]
        exact W.add_mem hσ (hW_perm _ hτ σ)
      inv_mem' := fun {σ} hσ ↦ by
        have heq : (α.domDomCongr σ).domDomCongr σ⁻¹ = α := by
          rw [← domDomCongr_trans]; change α.domDomCongr (σ.trans σ.symm) = α
          rw [Equiv.self_trans_symm]; rfl
        have hsub : (α - α.domDomCongr σ).domDomCongr σ⁻¹ = α.domDomCongr σ⁻¹ - α := by
          change domDomCongrEquiv σ⁻¹ (α - α.domDomCongr σ) = _
          rw [map_sub, domDomCongrEquiv_apply, domDomCongrEquiv_apply, heq]
        rw [Set.mem_ofPred_eq, show α - α.domDomCongr σ⁻¹ =
          -((α - α.domDomCongr σ).domDomCongr σ⁻¹) by rw [hsub, neg_sub]]
        exact W.neg_mem (hW_perm _ hσ σ⁻¹) }
  exact fun σ ↦ hW_rank _ ((hS ▸ Subgroup.closure_le H |>.mpr hW_gen) (Subgroup.mem_top σ))

/-- Submodule variant of `MultilinearMap.isApproxSymmetric_of_closure_eq_top`. -/
theorem isApproxSymmetric_of_submodule_closure_eq_top {d : ℕ}
    {α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R} {S : Set (Equiv.Perm ι)}
    (hS : Subgroup.closure S = ⊤)
    (W : Submodule R (MultilinearMap (RingHom.id R) (fun _ : ι ↦ V) R))
    (hW_rank : ∀ f ∈ W, f.HasPartitionRankLe d)
    (hW_perm : ∀ f ∈ W, ∀ σ : Equiv.Perm ι, f.domDomCongr σ ∈ W)
    (hW_gen : ∀ τ ∈ S, α - α.domDomCongr τ ∈ W) : α.IsApproxSymmetric d :=
  isApproxSymmetric_of_closure_eq_top hS W.toAddSubgroup hW_rank hW_perm hW_gen

end ApproxSymmetric

section ApproxSymmetricField

variable {K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Over finite-dimensional `V` with `2 ≤ Fintype.card ι`, `d`-approximate symmetry is equivalent
to every permutation discrepancy having `partitionRank ≤ d`. -/
theorem isApproxSymmetric_iff_partitionRank_le (hι : 2 ≤ Fintype.card ι) (d : ℕ)
    (α : MultilinearMap (RingHom.id K) (fun _ : ι ↦ V) K) :
    α.IsApproxSymmetric d ↔ ∀ σ : Equiv.Perm ι, (α - α.domDomCongr σ).partitionRank ≤ d := by
  simp only [isApproxSymmetric_iff, partitionRank_le_iff_of_finite hι]

end ApproxSymmetricField

/-! ### Bilinear rank bridge (`k = 2`) -/

section BilinearRank

private lemma finrank_range_le_iff_exists_sum_mul {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (β : U →ₗ[K] V →ₗ[K] K) (s : ℕ) :
    Module.finrank K (LinearMap.range β) ≤ s ↔
      ∃ (u : Fin s → U →ₗ[K] K) (v : Fin s → V →ₗ[K] K), ∀ x y, β x y = ∑ i, u i x * v i y := by
  refine ⟨fun hrank ↦ ?_, fun ⟨u, v, hβ⟩ ↦ ?_⟩
  · let r := Module.finrank K (LinearMap.range β); let b := Module.finBasis K (LinearMap.range β)
    let u₀ : Fin r → U →ₗ[K] K := fun j ↦ (b.coord j).comp β.rangeRestrict
    let v₀ : Fin r → V →ₗ[K] K := fun j ↦ (b j).val
    refine ⟨fun i ↦ if hi : i.val < r then u₀ ⟨i.val, hi⟩ else 0,
      fun i ↦ if hi : i.val < r then v₀ ⟨i.val, hi⟩ else 0, fun x y ↦ ?_⟩
    have hsplit : (∑ i : Fin s, (if hi : i.val < r then u₀ ⟨i.val, hi⟩ else 0) x *
        (if hi : i.val < r then v₀ ⟨i.val, hi⟩ else 0) y) = ∑ j : Fin r, u₀ j x * v₀ j y := by
      convert sum_pad_lt hrank (fun j : Fin r ↦ u₀ j x * v₀ j y) using 2; split_ifs <;> simp
    have hs := congrArg (fun z : LinearMap.range β ↦ (z : V →ₗ[K] K) y)
      (b.sum_repr (β.rangeRestrict x))
    rw [Submodule.coe_sum, LinearMap.coe_sum, Finset.sum_apply] at hs
    simp only [SetLike.val_smul, LinearMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
    rw [hsplit]; simpa [u₀, v₀, Module.Basis.coord_apply, mul_comm] using hs.symm
  · have hle : LinearMap.range β ≤ Submodule.span K (Set.range v) := by
      rintro _ ⟨x, rfl⟩; rw [show β x = ∑ i : Fin s, (u i x) • v i by ext y; simp [hβ x y]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Module.Finite K (Submodule.span K (Set.range v)) :=
      Module.Finite.span_of_finite K (Set.finite_range v)
    exact (Submodule.finrank_mono hle).trans
      ((finrank_range_le_card v).trans_eq (Fintype.card_fin s))

private lemma finrank_range_eq_of_linearIndependent {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {s : ℕ} {β : U →ₗ[K] V →ₗ[K] K} {u : Fin s → U →ₗ[K] K} {v : Fin s → V →ₗ[K] K}
    (hβ : ∀ x y, β x y = ∑ i, u i x * v i y)
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) :
    Module.finrank K (LinearMap.range β) = s := by
  let Φ : U →ₗ[K] (Fin s → K) :=
    { toFun := fun x i ↦ u i x, map_add' := fun _ _ ↦ by ext i; simp,
      map_smul' := fun _ _ ↦ by ext i; simp }
  have hsurj : Function.Surjective Φ := by
    by_contra hnsurj
    obtain ⟨φ, hφ0, hker⟩ := (LinearMap.range Φ).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hnsurj))
    have hsum_u : ∑ i : Fin s, φ (Pi.single i 1) • u i = 0 := by
      apply LinearMap.ext; intro x; have h0 : φ (Φ x) = 0 := hker ⟨x, rfl⟩
      rw [← sum_smul_single (Φ x), _root_.map_sum] at h0
      simp only [_root_.map_smul, smul_eq_mul] at h0; simpa [Φ, mul_comm] using h0
    have hcoeff := (Fintype.linearIndependent_iff.mp hu) _ hsum_u
    apply hφ0; apply LinearMap.ext; intro w; rw [← sum_smul_single w, _root_.map_sum]; simp [hcoeff]
  have hrange : LinearMap.range β = Submodule.span K (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩; rw [show β x = ∑ i : Fin s, (u i x) • v i by ext y; simp [hβ x y]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩; obtain ⟨x, hx⟩ := hsurj (Pi.single i 1); refine ⟨x, ?_⟩; ext y
      have hxu : ∀ j, u j x = (Pi.single i (1 : K) : Fin s → K) j := fun j ↦ congrFun hx j
      rw [hβ x y, Finset.sum_eq_single i] <;> [simp [hxu]; intro b _ hbi; simp]
      · simp [hxu, Pi.single_eq_of_ne hbi]
  rw [hrange, finrank_span_eq_card hv, Fintype.card_fin]

private lemma linearOfPredSingleton_spec {n : ℕ} {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {P : Fin n → Prop} {a : Fin n} (hP : ∀ i : Fin n, P i ↔ i = a)
    (δ : MultilinearMap (RingHom.id R) (fun _ : {i // P i} ↦ V) R) :
    ∃ u : V →ₗ[R] R, ∀ v : Fin n → V, δ (fun i ↦ v i.val) = u (v a) := by
  have : Subsingleton {i : Fin n // P i} :=
    ⟨fun x y ↦ Subtype.ext (((hP x.val).mp x.property).trans ((hP y.val).mp y.property).symm)⟩
  refine ⟨(MultilinearMap.ofSubsingleton (.id R) V R ⟨a, (hP a).mpr rfl⟩).symm δ, fun v ↦ ?_⟩
  have hv : (fun i : {i : Fin n // P i} ↦ v i.val) = fun _ ↦ v a := by
    ext i; simp [(hP i.val).mp i.property]
  simp [hv]

private lemma fin2_mem_iff (S : Finset (Fin 2)) {a b : Fin 2} (hab : a ≠ b) (ha : a ∈ S)
    (hb : b ∉ S) : (∀ i, i ∈ S ↔ i = a) ∧ (∀ i, i ∉ S ↔ i = b) :=
  ⟨fun i ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all,
   fun i ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all⟩

/-- For two-variable multilinear forms over `R`, partition rank one coincides with factoring as
`x, y ↦ u x * v y`. -/
theorem isPartitionRankOne_fin_two_iff {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) R) :
    f.IsPartitionRankOne ↔ ∃ (u v : V →ₗ[R] R), ∀ x y : V, f ![x, y] = u x * v y := by
  rw [isPartitionRankOne_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, β, γ, rfl⟩
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hb1 : (1 : Fin 2) ∉ S := by fin_cases b <;> simp_all
      obtain ⟨hS0, hS1⟩ := fin2_mem_iff S (by decide) h0 hb1
      obtain ⟨u, hu⟩ := linearOfPredSingleton_spec hS0 β
      obtain ⟨v, hv⟩ := linearOfPredSingleton_spec hS1 γ
      exact ⟨u, v, fun x y ↦ by rw [bipartiteProd_apply, hu ![x, y], hv ![x, y]]; rfl⟩
    · have ha1 : (1 : Fin 2) ∈ S := by fin_cases a <;> simp_all
      obtain ⟨hS1, hS0⟩ := fin2_mem_iff S (by decide) ha1 h0
      obtain ⟨u, hu⟩ := linearOfPredSingleton_spec hS0 γ
      obtain ⟨v, hv⟩ := linearOfPredSingleton_spec hS1 β
      exact ⟨u, v, fun x y ↦ by rw [bipartiteProd_apply, mul_comm, hu ![x, y], hv ![x, y]]; rfl⟩
  · rintro ⟨u, v, hf⟩; let S : Finset (Fin 2) := {0}
    have h0 : (0 : Fin 2) ∈ S := Finset.mem_singleton_self 0
    have h1 : (1 : Fin 2) ∉ S := by simp [S]
    have : Subsingleton {i : Fin 2 // i ∈ S} := ⟨fun x y ↦ Subtype.ext
      ((Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm)⟩
    have hnot : ∀ x : {i : Fin 2 // i ∉ S}, x.val = 1 := fun ⟨x, hx⟩ ↦ by
      fin_cases x
      · simp [S] at hx
      · rfl
    have : Subsingleton {i : Fin 2 // i ∉ S} :=
      ⟨fun x y ↦ Subtype.ext ((hnot x).trans (hnot y).symm)⟩
    refine ⟨S, ⟨0, h0⟩, ⟨1, h1⟩, MultilinearMap.ofSubsingleton (.id R) V R ⟨0, h0⟩ u,
      MultilinearMap.ofSubsingleton (.id R) V R ⟨1, h1⟩ v, ?_⟩
    ext w; rw [← FinVec.etaExpand_eq w]
    change f ![w 0, w 1] = bipartiteProd S (MultilinearMap.ofSubsingleton (.id R) V R ⟨0, h0⟩ u)
      (MultilinearMap.ofSubsingleton (.id R) V R ⟨1, h1⟩ v) ![w 0, w 1]; simp [hf (w 0) (w 1)]

/-- For two-variable multilinear forms over `R`, `α.HasPartitionRankLe s` holds iff
`α ![x, y] = ∑ i : Fin s, u i x * v i y` for linear functionals `u, v`. -/
theorem hasPartitionRankLe_fin_two_iff {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (α : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) R) (s : ℕ) :
    α.HasPartitionRankLe s ↔
      ∃ (u v : Fin s → V →ₗ[R] R), ∀ x y : V, α ![x, y] = ∑ i, u i x * v i y := by
  rw [hasPartitionRankLe_iff_fin (by simp : 2 ≤ Fintype.card (Fin 2))]; refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    choose u v huv using fun i ↦ (isPartitionRankOne_fin_two_iff (f i)).mp (hf i)
    exact ⟨u, v, fun x y ↦ by simp [huv _ x y]⟩
  · rintro ⟨u, v, hα⟩
    let f : Fin s → MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) R := fun i ↦
      MultilinearMap.mk' (fun w ↦ u i (w 0) * v i (w 1))
        (fun w j a b ↦ by fin_cases j <;> simp [add_mul, mul_add])
        (fun w j c a ↦ by fin_cases j <;> simp [mul_assoc, mul_left_comm])
    refine ⟨f, fun i ↦ (isPartitionRankOne_fin_two_iff (f i)).mpr ⟨u i, v i, fun x y ↦ rfl⟩, ?_⟩
    ext w; rw [← FinVec.etaExpand_eq w, sum_apply]
    change α ![w 0, w 1] = ∑ i, f i ![w 0, w 1]; simpa [f] using hα (w 0) (w 1)

/-- **Partition rank equals bilinear rank for `k = 2`**: on finite-dimensional `V`,
`α.partitionRank = Module.finrank K (LinearMap.range α.toBilinMap)`. -/
theorem partitionRank_fin_two_eq_finrank_range {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (α : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) K) :
    α.partitionRank = Module.finrank K (LinearMap.range α.toBilinMap) := by
  have hiff : ∀ s : ℕ, α.HasPartitionRankLe s ↔
      Module.finrank K (LinearMap.range α.toBilinMap) ≤ s := fun s ↦ by
    rw [hasPartitionRankLe_fin_two_iff, finrank_range_le_iff_exists_sum_mul]
    simp only [toBilinMap_apply]
  exact le_antisymm (partitionRank_le_of_hasPartitionRankLe ((hiff _).mpr le_rfl))
    ((hiff _).mp (hasPartitionRankLe_partitionRank (exists_hasPartitionRankLe (by simp) α)))

end BilinearRank

/-! ### `Fin 4` partition rank unpacking -/

section FinFourUnpacking
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

private lemma threeFormOfPredComplSingleton_spec {P : Fin 4 → Prop} {a : Fin 4}
    (hP : ∀ i : Fin 4, P i ↔ i ≠ a) (γ : MultilinearMap (RingHom.id R) (fun _ : {i // P i} ↦ V) R) :
    ∃ θ : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ V) R,
      ∀ v : Fin 4 → V, γ (fun i ↦ v i.val) = θ (a.removeNth v) := by
  classical
  let e : Fin 3 ≃ {i : Fin 4 // P i} := Equiv.ofBijective
    (fun j ↦ ⟨a.succAbove j, (hP _).mpr (Fin.succAbove_ne a j)⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ((hP i).mp hi); exact ⟨j, rfl⟩⟩
  refine ⟨γ.domDomCongr e.symm, fun v ↦ ?_⟩
  change γ (fun i ↦ v i.val) = γ (fun i ↦ a.removeNth v (e.symm i))
  congr 1; ext ⟨i, hi⟩
  have heq : a.succAbove (e.symm ⟨i, hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  change v i = v (a.succAbove (e.symm ⟨i, hi⟩)); rw [heq]

private lemma bilinOfPredPair_spec {P : Fin 4 → Prop} {a b : Fin 4} (hab : a ≠ b)
    (hP : ∀ i : Fin 4, P i ↔ i = a ∨ i = b)
    (δ : MultilinearMap (RingHom.id R) (fun _ : {i // P i} ↦ V) R) :
    ∃ γ : V →ₗ[R] V →ₗ[R] R, ∀ v : Fin 4 → V, δ (fun i ↦ v i.val) = γ (v a) (v b) := by
  classical
  let f : Fin 2 → {i : Fin 4 // P i} := fun j ↦
    if j = 0 then ⟨a, (hP a).mpr (Or.inl rfl)⟩ else ⟨b, (hP b).mpr (Or.inr rfl)⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd (congrArg Subtype.val h) hab |
      exact absurd (congrArg Subtype.val h).symm hab
  have hf_surj : Function.Surjective f := fun ⟨i, hi⟩ ↦ by
    rcases (hP i).mp hi with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  let e : Fin 2 ≃ {i : Fin 4 // P i} := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨(δ.domDomCongr e.symm).toBilinMap, fun v ↦ ?_⟩
  rw [toBilinMap_apply, domDomCongr_apply]; congr 1; ext ⟨i, hi⟩
  have hval : (f (e.symm ⟨i, hi⟩)).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  obtain ⟨k, hk⟩ : ∃ k, e.symm ⟨i, hi⟩ = k := ⟨_, rfl⟩
  rw [hk]; fin_cases k <;> (simp [f, hk] at hval; simp [hval])

private lemma twoTwo_pair {S : Finset (Fin 4)} (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
    (hS : ∀ i, i ∈ S ↔ i = a ∨ i = b) (hSc : ∀ i, i ∉ S ↔ i = c ∨ i = d)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    ∃ γ₁ γ'₁ : V →ₗ[R] V →ₗ[R] R, ∀ x y z w : V, bipartiteProd S β γ ![x, y, z, w] =
      γ₁ (![x, y, z, w] a) (![x, y, z, w] b) * γ'₁ (![x, y, z, w] c) (![x, y, z, w] d) := by
  obtain ⟨γ₁, h1⟩ := bilinOfPredPair_spec hab hS β
  obtain ⟨γ'₁, h2⟩ := bilinOfPredPair_spec hcd hSc γ
  exact ⟨γ₁, γ'₁, fun x y z w ↦ by rw [bipartiteProd_apply, h1, h2]⟩

private lemma twoTwo_pair_symm {S : Finset (Fin 4)} (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
    (hS : ∀ i, i ∈ S ↔ i = c ∨ i = d) (hSc : ∀ i, i ∉ S ↔ i = a ∨ i = b)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    ∃ γ₁ γ'₁ : V →ₗ[R] V →ₗ[R] R, ∀ x y z w : V, bipartiteProd S β γ ![x, y, z, w] =
      γ₁ (![x, y, z, w] a) (![x, y, z, w] b) * γ'₁ (![x, y, z, w] c) (![x, y, z, w] d) := by
  obtain ⟨γ'₁, h1⟩ := bilinOfPredPair_spec hcd hS β
  obtain ⟨γ₁, h2⟩ := bilinOfPredPair_spec hab hSc γ
  exact ⟨γ₁, γ'₁, fun x y z w ↦ by rw [bipartiteProd_apply, mul_comm, h1, h2]⟩

private lemma twoTwo_of_card_two (S : Finset (Fin 4)) (hcard : S.card = 2)
    (β : MultilinearMap (RingHom.id R) (fun _ : {i // i ∈ S} ↦ V) R)
    (γ : MultilinearMap (RingHom.id R) (fun _ : {i // i ∉ S} ↦ V) R) :
    (∃ γ₁ γ'₁ : V →ₗ[R] V →ₗ[R] R,
      ∀ x y z w, bipartiteProd S β γ ![x, y, z, w] = γ₁ x y * γ'₁ z w) ∨
    (∃ γ₂ γ'₂ : V →ₗ[R] V →ₗ[R] R,
      ∀ x y z w, bipartiteProd S β γ ![x, y, z, w] = γ₂ x z * γ'₂ y w) ∨
    (∃ γ₃ γ'₃ : V →ₗ[R] V →ₗ[R] R,
      ∀ x y z w, bipartiteProd S β γ ![x, y, z, w] = γ₃ x w * γ'₃ y z) := by
  classical
  have hsum : (∑ i : Fin 4, if i ∈ S then 1 else 0) = 2 := by
    rw [show S = Finset.univ.filter (· ∈ S) by ext i; simp, Finset.card_filter] at hcard
    exact hcard
  rw [Fin.sum_univ_four] at hsum
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    simp [h0, h1, h2, h3] at hsum
  · refine Or.inl (twoTwo_pair 0 1 2 3 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])
  · refine Or.inr <| Or.inl (twoTwo_pair 0 2 1 3 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])
  · refine Or.inr <| Or.inr (twoTwo_pair 0 3 1 2 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])
  · refine Or.inr <| Or.inr (twoTwo_pair_symm 0 3 1 2 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])
  · refine Or.inr <| Or.inl (twoTwo_pair_symm 0 2 1 3 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])
  · refine Or.inl (twoTwo_pair_symm 0 1 2 3 (by decide) (by decide) ?_ ?_ β γ) <;>
      (intro i; fin_cases i <;> simp [h0, h1, h2, h3])

private lemma isPartitionRankOne_fin_four_single_bucket
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ V) R) (hf : f.IsPartitionRankOne) :
    ∃ (u : Fin 4 → V →ₗ[R] R) (θ : Fin 4 → MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ V) R)
      (γ₁ γ₂ γ₃ γ'₁ γ'₂ γ'₃ : V →ₗ[R] V →ₗ[R] R), ∀ x y z w : V, f ![x, y, z, w] =
        u 0 x * θ 0 ![y, z, w] + u 1 y * θ 1 ![x, z, w] + u 2 z * θ 2 ![x, y, w] +
        u 3 w * θ 3 ![x, y, z] + γ₁ x y * γ'₁ z w + γ₂ x z * γ'₂ y w + γ₃ x w * γ'₃ y z := by
  classical
  have hcases : (∃ (a : Fin 4) (u : V →ₗ[R] R)
        (θ : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ V) R),
      ∀ v : Fin 4 → V, f v = u (v a) * θ (a.removeNth v)) ∨
      (∃ γ γ' : V →ₗ[R] V →ₗ[R] R, ∀ x y z w : V, f ![x, y, z, w] = γ x y * γ' z w) ∨
      (∃ γ γ' : V →ₗ[R] V →ₗ[R] R, ∀ x y z w : V, f ![x, y, z, w] = γ x z * γ' y w) ∨
      (∃ γ γ' : V →ₗ[R] V →ₗ[R] R, ∀ x y z w : V, f ![x, y, z, w] = γ x w * γ' y z) := by
    rw [isPartitionRankOne_def] at hf; rcases hf with ⟨S, hS, hSc, β, γ, rfl⟩
    have hsum_card : S.card + Sᶜ.card = 4 := Finset.card_add_card_compl S
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
    have hSc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
    have hS_le : S.card ≤ 3 := by omega
    interval_cases hcard : S.card
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hS' : ∀ i : Fin 4, i ∈ S ↔ i = a := fun i ↦ by simp [ha]
      obtain ⟨u, hu⟩ := linearOfPredSingleton_spec hS' β
      obtain ⟨θ, hθ⟩ := threeFormOfPredComplSingleton_spec (fun i ↦ (hS' i).not) γ
      exact Or.inl ⟨a, u, θ, fun v ↦ by rw [bipartiteProd_apply, hu v, hθ v]⟩
    · exact Or.inr (twoTwo_of_card_two S hcard β γ)
    · have hSc_card : Sᶜ.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hSc_card
      have hSc' : ∀ i : Fin 4, i ∉ S ↔ i = a :=
        fun i ↦ by simpa [Finset.mem_compl] using congrArg (i ∈ ·) ha
      obtain ⟨u, hu⟩ := linearOfPredSingleton_spec hSc' γ
      obtain ⟨θ, hθ⟩ := threeFormOfPredComplSingleton_spec
        (fun i ↦ by rw [← not_not (a := i ∈ S), hSc' i]) β
      exact Or.inl ⟨a, u, θ, fun v ↦ by rw [bipartiteProd_apply, mul_comm, hu v, hθ v]⟩
  rcases hcases with ⟨a, u₀, θ₀, h⟩ | ⟨γ₁, γ'₁, h⟩ | ⟨γ₂, γ'₂, h⟩ | ⟨γ₃, γ'₃, h⟩
  · refine ⟨fun j ↦ if j = a then u₀ else 0, fun j ↦ if j = a then θ₀ else 0,
      0, 0, 0, 0, 0, 0, fun x y z w ↦ ?_⟩
    have ha := h ![x, y, z, w]
    have h1 : (1 : Fin 4).removeNth ![x, y, z, w] = ![x, z, w] := by ext i; fin_cases i <;> rfl
    have h2 : (2 : Fin 4).removeNth ![x, y, z, w] = ![x, y, w] := by ext i; fin_cases i <;> rfl
    have h3 : (3 : Fin 4).removeNth ![x, y, z, w] = ![x, y, z] := by ext i; fin_cases i <;> rfl
    fin_cases a <;> simp [ha, show (0 : Fin 4).removeNth ![x, y, z, w] = ![y, z, w] from rfl,
      h1, h2, h3]
  · exact ⟨0, 0, γ₁, 0, 0, γ'₁, 0, 0, fun x y z w ↦ by simp [h x y z w]⟩
  · exact ⟨0, 0, 0, γ₂, 0, 0, γ'₂, 0, fun x y z w ↦ by simp [h x y z w]⟩
  · exact ⟨0, 0, 0, 0, γ₃, 0, 0, γ'₃, fun x y z w ↦ by simp [h x y z w]⟩

/-- **`Fin 4` partition rank unpacking**: every `4`-linear form `α` with `α.HasPartitionRankLe r`
decomposes across the four `(1, 3)` bipartitions and the three `(2, 2)` bipartitions
`{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}`. -/
theorem exists_decomp_fin_four_of_hasPartitionRankLe
    {α : MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ V) R} {r : ℕ} (h : α.HasPartitionRankLe r) :
    ∃ (u : Fin 4 → Fin r → V →ₗ[R] R)
      (θ : Fin 4 → Fin r → MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ V) R)
      (γ₁ γ₂ γ₃ γ'₁ γ'₂ γ'₃ : Fin r → (V →ₗ[R] V →ₗ[R] R)), ∀ x y z w : V, α ![x, y, z, w] =
        (∑ i, u 0 i x * θ 0 i ![y, z, w]) + (∑ i, u 1 i y * θ 1 i ![x, z, w]) +
        (∑ i, u 2 i z * θ 2 i ![x, y, w]) + (∑ i, u 3 i w * θ 3 i ![x, y, z]) +
        (∑ i, γ₁ i x y * γ'₁ i z w) + (∑ i, γ₂ i x z * γ'₂ i y w) +
        (∑ i, γ₃ i x w * γ'₃ i y z) := by
  obtain ⟨f, hf, rfl⟩ := (hasPartitionRankLe_iff_fin (by simp : 2 ≤ Fintype.card (Fin 4)) α r).mp h
  choose u θ γ₁ γ₂ γ₃ γ'₁ γ'₂ γ'₃ hdec using
    fun i : Fin r ↦ isPartitionRankOne_fin_four_single_bucket (f i) (hf i)
  refine ⟨fun s i ↦ u i s, fun s i ↦ θ i s, γ₁, γ₂, γ₃, γ'₁, γ'₂, γ'₃, fun x y z w ↦ ?_⟩
  rw [sum_apply]; simp_rw [hdec _ x y z w, Finset.sum_add_distrib]

end FinFourUnpacking

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

section DotProduct
variable (R : Type*) [CommSemiring R]

/-- Standard dot-product two-variable multilinear form `(x, y) ↦ x 0 * y 0 + x 1 * y 1`. -/
@[expose] def dotProductFinTwo : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ Fin 2 → R) R :=
  MultilinearMap.mk' (fun v ↦ v 0 0 * v 1 0 + v 0 1 * v 1 1)
    (fun v i x y ↦ by fin_cases i <;> simp [add_mul, mul_add] <;> ring)
    (fun v i c x ↦ by fin_cases i <;> simp <;> ring)

theorem dotProductFinTwo_def :
    (dotProductFinTwo R : (Fin 2 → Fin 2 → R) → R) = fun v ↦ v 0 0 * v 1 0 + v 0 1 * v 1 1 := rfl

@[simp, grind =] theorem dotProductFinTwo_apply (v : Fin 2 → Fin 2 → R) :
    dotProductFinTwo R v = v 0 0 * v 1 0 + v 0 1 * v 1 1 := rfl

/-- `MultilinearMap.dotProductFinTwo` is symmetric over any commutative semiring `R`. -/
theorem isSymmetric_dotProductFinTwo : (dotProductFinTwo R).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v; have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · simp [h0, h1]
  · simp [h0, h1]; ring
  · exact absurd (h0.trans h1.symm) hne

end DotProduct

private lemma linearIndependent_proj_fin_two {K : Type*} [Field K] :
    LinearIndependent K (fun i : Fin 2 ↦ (LinearMap.proj i : (Fin 2 → K) →ₗ[K] K)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hval := congrArg (· (Pi.single i (1 : K))) hc
  fin_cases i <;> simpa [Fin.sum_univ_two] using hval

/-- Over any field `K`, the dot-product bilinear form on `Fin 2 → K` has `partitionRank = 2`. -/
theorem partitionRank_dotProductFinTwo (K : Type*) [Field K] :
    (dotProductFinTwo K).partitionRank = 2 := by
  rw [partitionRank_fin_two_eq_finrank_range]
  exact finrank_range_eq_of_linearIndependent (u := fun i : Fin 2 ↦ LinearMap.proj i)
    (v := fun i : Fin 2 ↦ LinearMap.proj i) (fun x y ↦ by simp [Fin.sum_univ_two])
    linearIndependent_proj_fin_two linearIndependent_proj_fin_two

/-- Explicit `ZMod 2` non-vacuity witness: dot product on `Fin 2 → ZMod 2` has rank `2`. -/
theorem partitionRank_dotProductFinTwo_zmod_two :
    (dotProductFinTwo (ZMod 2)).partitionRank = 2 ∧
      1 < (dotProductFinTwo (ZMod 2)).partitionRank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := partitionRank_dotProductFinTwo (ZMod 2); exact ⟨h, by omega⟩

/-- Over any field `K`, `MultilinearMap.asymBilinearFinTwo K` has `partitionRank = 1`. -/
theorem partitionRank_asymBilinearFinTwo (K : Type*) [Field K] :
    (asymBilinearFinTwo K).partitionRank = 1 := by
  rw [partitionRank_fin_two_eq_finrank_range]
  exact finrank_range_eq_of_linearIndependent (u := fun _ : Fin 1 ↦ LinearMap.proj 0)
    (v := fun _ : Fin 1 ↦ LinearMap.proj 1) (fun x y ↦ by simp [asymBilinearFinTwo_apply])
    (linearIndependent_unique_iff.mpr (linearIndependent_proj_fin_two.ne_zero 0))
    (linearIndependent_unique_iff.mpr (linearIndependent_proj_fin_two.ne_zero 1))

/-- Over any commutative ring `R`, `MultilinearMap.asymBilinearFinTwo R` is `2`-approximately
symmetric. -/
theorem isApproxSymmetric_asymBilinearFinTwo (R : Type*) [CommRing R] :
    (asymBilinearFinTwo R).IsApproxSymmetric 2 :=
  ((hasPartitionRankLe_fin_two_iff _ 1).mpr ⟨fun _ ↦ LinearMap.proj 0, fun _ ↦ LinearMap.proj 1,
    fun x y ↦ by simp [asymBilinearFinTwo_apply]⟩).isApproxSymmetric

/-- Over any field `K`, `MultilinearMap.asymBilinearFinTwo K` is not `1`-approximately symmetric. -/
theorem not_isApproxSymmetric_asymBilinearFinTwo_one (K : Type*) [Field K] :
    ¬ (asymBilinearFinTwo K).IsApproxSymmetric 1 := by
  intro h
  have hle : ((asymBilinearFinTwo K) -
      (asymBilinearFinTwo K).domDomCongr (Equiv.swap (0 : Fin 2) 1)).partitionRank ≤ 1 :=
    partitionRank_le_of_hasPartitionRankLe (h (Equiv.swap 0 1))
  let u : Fin 2 → (Fin 2 → K) →ₗ[K] K := ![LinearMap.proj 0, -LinearMap.proj 1]
  let v : Fin 2 → (Fin 2 → K) →ₗ[K] K := ![LinearMap.proj 1, LinearMap.proj 0]
  have hu : LinearIndependent K u := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hv := congrArg (· (Pi.single i (1 : K))) hc
    fin_cases i <;> simpa [u, Fin.sum_univ_two] using hv
  have hv : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hv := congrArg (· (Pi.single (1 - i) (1 : K))) hc
    fin_cases i <;> simpa [v, Fin.sum_univ_two] using hv
  have heq : ((asymBilinearFinTwo K) -
      (asymBilinearFinTwo K).domDomCongr (Equiv.swap (0 : Fin 2) 1)).partitionRank = 2 := by
    rw [partitionRank_fin_two_eq_finrank_range]
    refine finrank_range_eq_of_linearIndependent (u := u) (v := v) (fun x y ↦ ?_) hu hv
    simp [u, v, Fin.sum_univ_two, asymBilinearFinTwo_apply, sub_eq_add_neg, mul_comm]
  omega

/-- Explicit `ZMod 2` witness: `(x, y) ↦ x 0 * y 1` on `Fin 2 → ZMod 2` has `partitionRank = 1`,
is `IsApproxSymmetric 2`, is not `IsApproxSymmetric 1`, and is not symmetric. -/
theorem isApproxSymmetric_asymBilinearFinTwo_zmod_two :
    (asymBilinearFinTwo (ZMod 2)).partitionRank = 1 ∧
      (asymBilinearFinTwo (ZMod 2)).IsApproxSymmetric 2 ∧
      ¬ (asymBilinearFinTwo (ZMod 2)).IsApproxSymmetric 1 ∧
      ¬ (asymBilinearFinTwo (ZMod 2)).IsSymmetric := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨partitionRank_asymBilinearFinTwo (ZMod 2), isApproxSymmetric_asymBilinearFinTwo (ZMod 2),
    not_isApproxSymmetric_asymBilinearFinTwo_one (ZMod 2), not_isSymmetric_asymBilinearFinTwo⟩

/-- Sharpness witness for `2 ≤ Fintype.card ι`: on `Fin 1`, `v ↦ v 0` on `ZMod 2` is nonzero
and fails `HasPartitionRankLe m` for every `m`, so its `partitionRank` defaults to `0 = sInf ∅`. -/
theorem exists_not_hasPartitionRankLe_fin_one :
    ∃ α : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 1 ↦ ZMod 2) (ZMod 2),
      α ≠ 0 ∧ (∀ m : ℕ, ¬ α.HasPartitionRankLe m) ∧ α.partitionRank = 0 := by
  let α : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 1 ↦ ZMod 2) (ZMod 2) :=
    MultilinearMap.ofSubsingleton (.id (ZMod 2)) (ZMod 2) (ZMod 2) 0 LinearMap.id
  have hne : α ≠ 0 := fun h ↦ by have h1 : α ![1] = 0 := congrArg (· ![1]) h; simp [α] at h1
  have hno : ∀ m : ℕ, ¬ α.HasPartitionRankLe m := by
    rintro m ⟨k, _, f, hf, hsum⟩; cases k with
    | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum; exact hne hsum
    | succ k =>
      have h0 := hf 0; rw [isPartitionRankOne_iff] at h0
      rcases h0 with ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, _⟩; exact hb (Subsingleton.elim a b ▸ ha)
  refine ⟨α, hne, hno, ?_⟩
  have hempty : {m : ℕ | α.HasPartitionRankLe m} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hno
  rw [partitionRank_def, hempty, Nat.sInf_empty]

end Witnesses

end MultilinearMap
