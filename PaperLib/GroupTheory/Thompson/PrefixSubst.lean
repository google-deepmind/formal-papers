module

public import PaperLib.GroupTheory.Thompson.BinaryTree

/-!
# Prefix-Substitution Homeomorphisms and Thompson's Groups $F \le T \le V$

This module constructs prefix-substitution (tree-pair) homeomorphisms of Cantor space `ℕ → Bool`,
develops the combinatorics and spectral gap of cyclic adjacency breaks on leaf bijections, proves
invariance under single-leaf caret splits and general tree refinements, and defines Richard
Thompson's groups $F \le T \le V$ on Cantor space:

1. **Tree-pair homeomorphisms** (`ThompsonGroupV.treePairHomeomorph`): prefix substitution on leaf
   cones of `D, R : BinaryTree Unit`, continuity, explicit inverse, same-middle composition, and
   equal-domain uniqueness of range tree and leaf bijection.
2. **Cyclic shifts and cyclic adjacency breaks** (`ThompsonGroupV.IsCyclicEquiv`,
   `ThompsonGroupV.IsOrderEquiv`, `ThompsonGroupV.cyclicBreakCountEquiv`): zero-break
   characterization of cyclic shifts, inversion symmetry, invariance under cyclic shifts, and the
   spectral gap `cyclicBreakCountEquiv σ ∉ {1, 2}`.
3. **Caret-split lifting and confluence** (`ThompsonGroupV.splitLeafEquiv`,
   `ThompsonGroupV.exists_refinement_treePair`): invariance of induced homeomorphisms, cyclic break
   counts, and `IsOrderEquiv` under simultaneous caret splits and general refinements, yielding
   confluence via `BinaryTree.supTree`.
4. **Thompson's groups $V$, $T$, and $F$** (`thompsonVSubgroup`, `ThompsonGroupV`,
   `ThompsonGroupV.mkTreePair`, `ThompsonGroupV.cyclicBreakCount`, `ThompsonGroupV.thompsonT`,
   `ThompsonGroupV.thompsonF`): subgroup structure in `(ℕ → Bool) ≃ₜ (ℕ → Bool)`, cone-partition
   characterization of $V$, $T$-bi-invariance and spectral gap of `cyclicBreakCount`, lexicographic
   monotonicity characterization of $F$, and strictness / double-coset witnesses (`thompsonF <
   thompsonT`, `thompsonT < ⊤`, break counts $0, 3, 4$).

## Main declarations

- `ThompsonGroupV.treePairHomeomorph`, `ThompsonGroupV.treePairHomeomorph_prependWord`,
  `ThompsonGroupV.image_treePairHomeomorph_wordCylinder`,
  `ThompsonGroupV.treePairHomeomorph_mul_same`,
  `ThompsonGroupV.range_eq_of_treePairHomeomorph_eq`,
  `ThompsonGroupV.treePairHomeomorph_eq_iff_same_domain`.
- `ThompsonGroupV.IsCyclicEquiv`, `ThompsonGroupV.IsOrderEquiv`,
  `ThompsonGroupV.cyclicBreakCountEquiv`, `ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff`,
  `ThompsonGroupV.cyclicBreakCountEquiv_symm`,
  `ThompsonGroupV.cyclicBreakCountEquiv_trans_of_isCyclicEquiv_left`,
  `ThompsonGroupV.cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right`,
  `ThompsonGroupV.cyclicBreakCountEquiv_ne_one`, `ThompsonGroupV.cyclicBreakCountEquiv_ne_two`,
  `ThompsonGroupV.not_isCyclicEquiv_iff_three_le_cyclicBreakCountEquiv`.
- `ThompsonGroupV.splitLeafEquiv`, `ThompsonGroupV.treePairHomeomorph_splitLeaf`,
  `ThompsonGroupV.cyclicBreakCountEquiv_splitLeafEquiv`,
  `ThompsonGroupV.isOrderEquiv_splitLeafEquiv_iff`, `ThompsonGroupV.exists_refinement_treePair`,
  `ThompsonGroupV.cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq`,
  `ThompsonGroupV.isCyclicEquiv_iff_of_treePairHomeomorph_eq`,
  `ThompsonGroupV.isOrderEquiv_iff_of_treePairHomeomorph_eq`.
- `thompsonVSubgroup`, `mem_thompsonVSubgroup_iff_exists_cone_partition`, `ThompsonGroupV`,
  `ThompsonGroupV.mkTreePair`, `ThompsonGroupV.cyclicBreakCount`, `ThompsonGroupV.thompsonT`,
  `ThompsonGroupV.mem_thompsonT_iff_cyclicBreakCount_eq_zero`,
  `ThompsonGroupV.notMem_thompsonT_iff_three_le_cyclicBreakCount`,
  `ThompsonGroupV.cyclicBreakCount_mul_left_of_mem_thompsonT`,
  `ThompsonGroupV.cyclicBreakCount_mul_right_of_mem_thompsonT`, `ThompsonGroupV.thompsonF`,
  `ThompsonGroupV.thompsonF_le_thompsonT`, `ThompsonGroupV.mem_thompsonF_iff_strictMono_toLex`,
  `ThompsonGroupV.thompsonF_lt_thompsonT`, `ThompsonGroupV.thompsonT_lt_top`.

## References

* James Belk, Collin Bleak, Martyn Quick, Rachel Skipper, *The Maximality of $T$ in Thompson's
  group $V$*, arXiv:2409.12621 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open scoped BinaryTree Finset

namespace ThompsonGroupV

/-! ### 1. Tree-pair homeomorphisms on Cantor space `ℕ → Bool` -/

private lemma continuous_prependWord_leafIdx (D R : BinaryTree Unit)
    (f : Fin D.numLeaves → Fin R.numLeaves) :
    Continuous fun x ↦ PiNat.prependWord (R.leafAddr (f (D.leafIdx x))) (D.leafTail x) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    let i := D.leafIdx x
    refine ((PiNat.continuous_prependWord (R.leafAddr (f i))).comp
      D.continuous_leafTail).continuousAt.congr ?_
    filter_upwards [(PiNat.isOpen_wordCylinder (D.leafAddr i)).mem_nhds
      (D.mem_wordCylinder_leafAddr_leafIdx x)] with y hy
    change PiNat.prependWord (R.leafAddr (f i)) (D.leafTail y) = _
    rw [(D.mem_wordCylinder_leafAddr_iff i y).mp hy]

/-- The prefix-substitution self-homeomorphism of Cantor space `ℕ → Bool` associated to a domain
tree `D`, a range tree `R`, and a leaf bijection `σ : Fin D.numLeaves ≃ Fin R.numLeaves`: on each
leaf cone `PiNat.wordCylinder (D.leafAddr i)`, it replaces the prefix `D.leafAddr i` with
`R.leafAddr (σ i)` while preserving the infinite binary tail. -/
def treePairHomeomorph (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x := PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x)
  invFun y := PiNat.prependWord (D.leafAddr (σ.symm (R.leafIdx y))) (R.leafTail y)
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := continuous_prependWord_leafIdx D R σ
  continuous_invFun := continuous_prependWord_leafIdx R D σ.symm

/-- Definitional expansion of the underlying map of `ThompsonGroupV.treePairHomeomorph`. -/
theorem treePairHomeomorph_def (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ : (ℕ → Bool) → (ℕ → Bool)) =
      fun x ↦ PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x) := by rfl

theorem treePairHomeomorph_apply (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (x : ℕ → Bool) :
    treePairHomeomorph D R σ x =
      PiNat.prependWord (R.leafAddr (σ (D.leafIdx x))) (D.leafTail x) := by rfl

/-- On sequences beginning with `D.leafAddr i`, `treePairHomeomorph D R σ` substitutes the prefix
`R.leafAddr (σ i)` and leaves the tail `w` intact. -/
@[simp, grind =] theorem treePairHomeomorph_prependWord (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (w : ℕ → Bool) :
    treePairHomeomorph D R σ (PiNat.prependWord (D.leafAddr i) w) =
      PiNat.prependWord (R.leafAddr (σ i)) w := by simp [treePairHomeomorph_apply]

/-- `treePairHomeomorph D R σ` maps each domain leaf cone `PiNat.wordCylinder (D.leafAddr i)` onto
the corresponding range leaf cone `PiNat.wordCylinder (R.leafAddr (σ i))`. -/
theorem image_treePairHomeomorph_wordCylinder (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    treePairHomeomorph D R σ '' PiNat.wordCylinder (D.leafAddr i) =
      PiNat.wordCylinder (R.leafAddr (σ i)) := by
  rw [← PiNat.range_prependWord, ← PiNat.range_prependWord, ← Set.range_comp]
  exact congrArg Set.range (funext (treePairHomeomorph_prependWord D R σ i))

@[simp] theorem symm_treePairHomeomorph (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ).symm = treePairHomeomorph R D σ.symm := by rfl

@[simp] theorem inv_treePairHomeomorph (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (treePairHomeomorph D R σ)⁻¹ = treePairHomeomorph R D σ.symm := by rfl

/-- Preimage of a range leaf cone under `treePairHomeomorph D R σ`. -/
theorem preimage_treePairHomeomorph_wordCylinder (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (j : Fin R.numLeaves) :
    treePairHomeomorph D R σ ⁻¹' PiNat.wordCylinder (R.leafAddr j) =
      PiNat.wordCylinder (D.leafAddr (σ.symm j)) := by
  rw [← Homeomorph.image_symm, symm_treePairHomeomorph, image_treePairHomeomorph_wordCylinder]

@[simp] theorem treePairHomeomorph_refl (D : BinaryTree Unit) :
    treePairHomeomorph D D (Equiv.refl _) = 1 := by
  ext x; simp [treePairHomeomorph_apply, Homeomorph.one_apply]

/-- Composition of two tree-pair homeomorphisms sharing a common intermediate tree `M` corresponds
to `σ.trans τ` in `(ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
theorem treePairHomeomorph_mul_same (D M R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin M.numLeaves) (τ : Fin M.numLeaves ≃ Fin R.numLeaves) :
    treePairHomeomorph M R τ * treePairHomeomorph D M σ =
      treePairHomeomorph D R (σ.trans τ) := by
  ext x; simp [Homeomorph.mul_apply, treePairHomeomorph_apply]

private lemma wordCylinder_bool_inj {u v : List Bool}
    (h : PiNat.wordCylinder u = PiNat.wordCylinder v) : u = v :=
  (PiNat.wordCylinder_subset_wordCylinder_iff.mp h.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp h.subset).length_le

/-- If two tree-pair homeomorphisms with the same domain tree `D` agree, then for every domain leaf
`i` their corresponding range leaf addresses agree. -/
theorem leafAddr_eq_of_treePairHomeomorph_eq {D R₁ R₂ : BinaryTree Unit}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂) (i : Fin D.numLeaves) :
    R₁.leafAddr (σ₁ i) = R₂.leafAddr (σ₂ i) := by
  apply wordCylinder_bool_inj
  rw [← image_treePairHomeomorph_wordCylinder D R₁ σ₁ i,
    ← image_treePairHomeomorph_wordCylinder D R₂ σ₂ i, h]

/-- Equal-domain uniqueness of the range tree: if `treePairHomeomorph D R₁ σ₁` and
`treePairHomeomorph D R₂ σ₂` agree on `ℕ → Bool`, then `R₁ = R₂`. -/
theorem range_eq_of_treePairHomeomorph_eq {D R₁ R₂ : BinaryTree Unit}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂) : R₁ = R₂ := by
  apply BinaryTree.leaves_toFinset_injective
  ext u; simp only [List.mem_toFinset, BinaryTree.mem_leaves_iff_exists_leafAddr]
  exact ⟨fun ⟨j₁, h₁⟩ ↦ ⟨σ₂ (σ₁.symm j₁),
      by simpa [h₁] using (leafAddr_eq_of_treePairHomeomorph_eq h (σ₁.symm j₁)).symm⟩,
    fun ⟨j₂, h₂⟩ ↦ ⟨σ₁ (σ₂.symm j₂),
      by simpa [h₂] using leafAddr_eq_of_treePairHomeomorph_eq h (σ₂.symm j₂)⟩⟩

/-- Equal-domain uniqueness of both range tree and leaf bijection for `treePairHomeomorph`. -/
theorem treePairHomeomorph_eq_iff_same_domain {D R₁ R₂ : BinaryTree Unit}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves} :
    treePairHomeomorph D R₁ σ₁ = treePairHomeomorph D R₂ σ₂ ↔ R₁ = R₂ ∧ HEq σ₁ σ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hR, hσ⟩ ↦ by subst hR; cases eq_of_heq hσ; rfl⟩
  obtain rfl := range_eq_of_treePairHomeomorph_eq h
  exact ⟨rfl, heq_of_eq (Equiv.ext fun i ↦ R₁.leafAddr_injective
    (leafAddr_eq_of_treePairHomeomorph_eq h i))⟩

/-- For fixed domain and range trees `D` and `R`, `treePairHomeomorph D R` is injective. -/
theorem treePairHomeomorph_injective_right (D R : BinaryTree Unit) :
    Function.Injective (treePairHomeomorph D R) := fun _ _ h ↦
  eq_of_heq (treePairHomeomorph_eq_iff_same_domain.mp h).2

@[simp, grind =] theorem treePairHomeomorph_inj_right {D R : BinaryTree Unit}
    {σ₁ σ₂ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    treePairHomeomorph D R σ₁ = treePairHomeomorph D R σ₂ ↔ σ₁ = σ₂ :=
  (treePairHomeomorph_injective_right D R).eq_iff

/-! ### 2. Cyclic shifts, order equivalences, and cyclic adjacency breaks -/

private lemma eq_of_fin_equiv {m n : ℕ} (σ : Fin m ≃ Fin n) : m = n := by
  simpa using Fintype.card_congr σ

/-- A bijection `σ : Fin m ≃ Fin n` is a cyclic shift if there exists `k : ℕ` such that
`(σ i : ℕ) = (i.1 + k) % n` for all `i : Fin m`. -/
def IsCyclicEquiv {m n : ℕ} (σ : Fin m ≃ Fin n) : Prop :=
  ∃ k : ℕ, ∀ i : Fin m, (σ i : ℕ) = (i.val + k) % n

/-- Definitional expansion of `ThompsonGroupV.IsCyclicEquiv`. -/
theorem isCyclicEquiv_def {m n : ℕ} (σ : Fin m ≃ Fin n) :
    IsCyclicEquiv σ = ∃ k : ℕ, ∀ i : Fin m, (σ i : ℕ) = (i.val + k) % n := by rfl

@[grind =] theorem isCyclicEquiv_iff {m n : ℕ} {σ : Fin m ≃ Fin n} :
    IsCyclicEquiv σ ↔ ∃ k : ℕ, ∀ i : Fin m, (σ i : ℕ) = (i.val + k) % n := by rfl

@[simp] theorem isCyclicEquiv_refl (n : ℕ) : IsCyclicEquiv (Equiv.refl (Fin n)) :=
  ⟨0, fun i ↦ by simp [Nat.mod_eq_of_lt i.isLt]⟩

/-- The inverse of a cyclic-shift equivalence is a cyclic-shift equivalence. -/
theorem IsCyclicEquiv.symm {m n : ℕ} {σ : Fin m ≃ Fin n} (h : IsCyclicEquiv σ) :
    IsCyclicEquiv σ.symm := by
  obtain rfl := eq_of_fin_equiv σ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun i ↦ i.elim0⟩
  · obtain ⟨k, hk⟩ := h
    refine ⟨m - k % m, fun j ↦ ?_⟩
    have hj : j.val = ((σ.symm j).val + k) % m := by
      simpa using congrArg Fin.val (σ.apply_symm_apply j).symm |>.trans (hk (σ.symm j))
    have hk_lt : k % m < m := Nat.mod_lt k hm
    calc (σ.symm j : ℕ)
        = ((σ.symm j).val + m + m * (k / m)) % m := by
            rw [Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt (σ.symm j).isLt]
      _ = ((σ.symm j).val + k + (m - k % m)) % m :=
            congrArg (· % m) (by have := Nat.div_add_mod k m; omega)
      _ = (j.val + (m - k % m)) % m := by rw [hj, Nat.mod_add_mod]

@[simp] theorem isCyclicEquiv_symm_iff {m n : ℕ} {σ : Fin m ≃ Fin n} :
    IsCyclicEquiv σ.symm ↔ IsCyclicEquiv σ := ⟨fun h ↦ h.symm, IsCyclicEquiv.symm⟩

/-- Composition of two cyclic-shift equivalences is a cyclic-shift equivalence. -/
theorem IsCyclicEquiv.trans {l m n : ℕ} {σ : Fin l ≃ Fin m} {τ : Fin m ≃ Fin n}
    (hσ : IsCyclicEquiv σ) (hτ : IsCyclicEquiv τ) : IsCyclicEquiv (σ.trans τ) := by
  obtain rfl := eq_of_fin_equiv σ; obtain rfl := eq_of_fin_equiv τ
  obtain ⟨k₁, hk₁⟩ := hσ; obtain ⟨k₂, hk₂⟩ := hτ
  exact ⟨k₁ + k₂, fun i ↦ by rw [Equiv.trans_apply, hk₂ (σ i), hk₁ i, Nat.mod_add_mod, add_assoc]⟩

/-- A bijection `σ : Fin m ≃ Fin n` is the order-preserving identity bijection if
`(σ i : ℕ) = i.1` for every `i : Fin m`. -/
def IsOrderEquiv {m n : ℕ} (σ : Fin m ≃ Fin n) : Prop := ∀ i : Fin m, (σ i : ℕ) = i.val

/-- Definitional expansion of `ThompsonGroupV.IsOrderEquiv`. -/
theorem isOrderEquiv_def {m n : ℕ} (σ : Fin m ≃ Fin n) :
    IsOrderEquiv σ = ∀ i : Fin m, (σ i : ℕ) = i.val := by rfl

@[grind =] theorem isOrderEquiv_iff {m n : ℕ} {σ : Fin m ≃ Fin n} :
    IsOrderEquiv σ ↔ ∀ i : Fin m, (σ i : ℕ) = i.val := by rfl

@[simp] theorem isOrderEquiv_refl (n : ℕ) : IsOrderEquiv (Equiv.refl (Fin n)) := fun _ ↦ rfl

/-- The inverse of an order-preserving leaf bijection is order-preserving. -/
theorem IsOrderEquiv.symm {m n : ℕ} {σ : Fin m ≃ Fin n} (h : IsOrderEquiv σ) :
    IsOrderEquiv σ.symm := fun j ↦ by simpa using (h (σ.symm j)).symm

@[simp] theorem isOrderEquiv_symm_iff {m n : ℕ} {σ : Fin m ≃ Fin n} :
    IsOrderEquiv σ.symm ↔ IsOrderEquiv σ := ⟨fun h ↦ h.symm, IsOrderEquiv.symm⟩

/-- Composition of two order-preserving leaf bijections is order-preserving. -/
theorem IsOrderEquiv.trans {l m n : ℕ} {σ : Fin l ≃ Fin m} {τ : Fin m ≃ Fin n}
    (hσ : IsOrderEquiv σ) (hτ : IsOrderEquiv τ) : IsOrderEquiv (σ.trans τ) :=
  fun i ↦ (hτ (σ i)).trans (hσ i)

/-- Every order-preserving leaf bijection is a cyclic shift (with shift `0`). -/
theorem IsOrderEquiv.isCyclicEquiv {m n : ℕ} {σ : Fin m ≃ Fin n} (h : IsOrderEquiv σ) :
    IsCyclicEquiv σ := by
  obtain rfl := eq_of_fin_equiv σ; exact ⟨0, fun i ↦ by simp [h i, Nat.mod_eq_of_lt i.isLt]⟩

/-- On `Fin n ≃ Fin n`, `IsOrderEquiv σ` holds iff `σ = Equiv.refl (Fin n)`. -/
theorem isOrderEquiv_iff_eq_refl {n : ℕ} {σ : Fin n ≃ Fin n} :
    IsOrderEquiv σ ↔ σ = Equiv.refl (Fin n) :=
  ⟨fun h ↦ Equiv.ext fun i ↦ Fin.ext (h i), fun h ↦ h ▸ isOrderEquiv_refl n⟩

private lemma le_val_of_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) :
    ∀ k (hk : k < m), k ≤ (f ⟨k, hk⟩ : ℕ)
  | 0, _ => Nat.zero_le _
  | k + 1, hk => Nat.succ_le_of_lt <| lt_of_le_of_lt
      (le_val_of_strictMono hf k (Nat.lt_of_succ_lt hk))
      (hf (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k))

/-- A bijection `σ : Fin m ≃ Fin n` satisfies `IsOrderEquiv σ` iff `σ` is strictly monotone. -/
theorem isOrderEquiv_iff_strictMono {m n : ℕ} {σ : Fin m ≃ Fin n} :
    IsOrderEquiv σ ↔ StrictMono σ := by
  refine ⟨fun h i j hij ↦ by change (σ i : ℕ) < (σ j : ℕ); rw [h i, h j]; exact hij, fun hmono ↦ ?_⟩
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
    · exact hab.ne (σ.symm.injective heq).symm
    · exact lt_asymm hab (by simpa using hmono hlt)
  exact fun i ↦ le_antisymm (by simpa using le_val_of_strictMono hsymm (σ i).val (σ i).isLt)
    (le_val_of_strictMono hmono i.val i.isLt)

/-- The cyclic adjacency break count of a bijection `σ : Fin m ≃ Fin n`: the number of indices
`i : Fin m` at which `σ ((i + 1) mod m)` differs from `(σ i + 1) mod n`. -/
def cyclicBreakCountEquiv {m n : ℕ} (σ : Fin m ≃ Fin n) : ℕ :=
  #{i : Fin m | (σ ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩ : ℕ) ≠ ((σ i : ℕ) + 1) % n}

/-- Definitional expansion of `ThompsonGroupV.cyclicBreakCountEquiv`. -/
theorem cyclicBreakCountEquiv_def {m n : ℕ} (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ =
      #{i : Fin m | (σ ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩ : ℕ) ≠ ((σ i : ℕ) + 1) % n} := by rfl

private def finSucc {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

private lemma cyclicBreakCountEquiv_eq_card_finSucc {m n : ℕ} (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ = #{i : Fin m | σ (finSucc i) ≠ finSucc (σ i)} := by
  simp only [cyclicBreakCountEquiv, finSucc, ne_eq, Fin.ext_iff]

private lemma finSucc_comm_of_isCyclicEquiv {m n : ℕ} {σ : Fin m ≃ Fin n}
    (hσ : IsCyclicEquiv σ) (i : Fin m) : σ (finSucc i) = finSucc (σ i) := by
  obtain rfl := eq_of_fin_equiv σ; obtain ⟨k, hk⟩ := hσ; apply Fin.ext
  change (σ ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩ : ℕ) = ((σ i : ℕ) + 1) % m
  rw [hk, hk, Nat.mod_add_mod, Nat.add_mod ((i.val + k) % m), Nat.mod_mod, ← Nat.add_mod,
    Nat.add_right_comm]

@[simp] theorem cyclicBreakCountEquiv_refl (n : ℕ) :
    cyclicBreakCountEquiv (Equiv.refl (Fin n)) = 0 := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc]; simp

/-- `cyclicBreakCountEquiv σ` never exceeds `m`. -/
theorem cyclicBreakCountEquiv_le {m n : ℕ} (σ : Fin m ≃ Fin n) : cyclicBreakCountEquiv σ ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

private lemma val_add_step_of_no_break {m : ℕ} (τ : Fin m ≃ Fin m) (a : ℕ) (ha : a < m) :
    ∀ s (hs : a + s < m),
      (∀ j (hj : j + 1 < m), a ≤ j → j < a + s →
        τ (finSucc ⟨j, by omega⟩) = finSucc (τ ⟨j, by omega⟩)) →
      (τ ⟨a + s, hs⟩ : ℕ) = ((τ ⟨a, ha⟩ : ℕ) + s) % m
  | 0, _, _ => by simp [Nat.mod_eq_of_lt (τ ⟨a, ha⟩).isLt]
  | s + 1, hs, hno => by
    have hstep := congrArg Fin.val (hno (a + s) (by omega) (by omega) (by omega))
    have hsucc : finSucc (⟨a + s, by omega⟩ : Fin m) = ⟨a + (s + 1), hs⟩ :=
      Fin.ext (by dsimp [finSucc]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hsucc] at hstep
    change (τ ⟨a + (s + 1), hs⟩ : ℕ) = ((τ ⟨a + s, by omega⟩ : ℕ) + 1) % m at hstep
    have ih := val_add_step_of_no_break τ a ha s (by omega) fun j hj haj _ ↦
      hno j hj haj (by omega)
    rw [hstep, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- For `0 < m`, `cyclicBreakCountEquiv σ = 0` if and only if `σ` is a cyclic shift. -/
theorem cyclicBreakCountEquiv_eq_zero_iff {m n : ℕ} (hm : 0 < m) (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ = 0 ↔ IsCyclicEquiv σ := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun H ↦ ?_, fun hσ i _ ↦ not_not.mpr (finSucc_comm_of_isCyclicEquiv hσ i)⟩
  obtain rfl := eq_of_fin_equiv σ
  refine ⟨(σ ⟨0, hm⟩ : ℕ), fun ⟨r, hr⟩ ↦ ?_⟩
  have := val_add_step_of_no_break σ 0 hm r (by simpa using hr) fun j _ _ _ ↦
    not_not.mp (H (Finset.mem_univ _))
  simpa [Nat.add_comm] using this

/-- Symmetry of cyclic adjacency breaks under inversion of `σ`. -/
@[simp] theorem cyclicBreakCountEquiv_symm {m n : ℕ} (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ.symm = cyclicBreakCountEquiv σ := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, cyclicBreakCountEquiv_eq_card_finSucc]; symm
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro heq; have := congrArg σ heq
    rw [σ.apply_symm_apply, σ.symm_apply_apply] at this; exact hi this.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro heq; apply hj
    calc σ.symm (finSucc j)
        = σ.symm (finSucc (σ (σ.symm j))) := by rw [σ.apply_symm_apply]
      _ = finSucc (σ.symm j) := by rw [← heq, σ.symm_apply_apply]

/-- Post-composing `σ` with a cyclic shift `τ` preserves `cyclicBreakCountEquiv`. -/
theorem cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right {l m n : ℕ}
    (σ : Fin l ≃ Fin m) {τ : Fin m ≃ Fin n} (hτ : IsCyclicEquiv τ) :
    cyclicBreakCountEquiv (σ.trans τ) = cyclicBreakCountEquiv σ := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, cyclicBreakCountEquiv_eq_card_finSucc]
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change τ (σ (finSucc i)) ≠ finSucc (τ (σ i)) ↔ σ (finSucc i) ≠ finSucc (σ i)
  rw [← finSucc_comm_of_isCyclicEquiv hτ (σ i), τ.injective.ne_iff]

/-- Pre-composing `τ` with a cyclic shift `σ` preserves `cyclicBreakCountEquiv`. -/
theorem cyclicBreakCountEquiv_trans_of_isCyclicEquiv_left {l m n : ℕ}
    {σ : Fin l ≃ Fin m} (hσ : IsCyclicEquiv σ) (τ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv (σ.trans τ) = cyclicBreakCountEquiv τ := by
  rw [← cyclicBreakCountEquiv_symm (σ.trans τ)]
  change cyclicBreakCountEquiv (τ.symm.trans σ.symm) = cyclicBreakCountEquiv τ
  rw [cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right τ.symm hσ.symm, cyclicBreakCountEquiv_symm]

private def rotEquiv {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hsum : k + (n - k % n) = n + n * (k / n) := by
      have := Nat.div_add_mod k n; have := Nat.mod_lt k hn; omega
    rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    apply Fin.ext; dsimp only
    have hsum : n - k % n + k = n + n * (k / n) := by
      have := Nat.div_add_mod k n; have := Nat.mod_lt k hn; omega
    rw [Nat.mod_add_mod, Nat.add_assoc, hsum, ← Nat.add_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma isCyclicEquiv_rotEquiv {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsCyclicEquiv (rotEquiv hn k) := ⟨k, fun _ ↦ rfl⟩

private lemma exists_normalized_break_last {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ Fin n)
    (hpos : 0 < cyclicBreakCountEquiv σ) :
    ∃ τ : Fin n ≃ Fin n,
      cyclicBreakCountEquiv τ = cyclicBreakCountEquiv σ ∧ τ ⟨0, hn⟩ = ⟨0, hn⟩ ∧
      τ (finSucc ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ≠
        finSucc (τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, Finset.card_pos] at hpos
  obtain ⟨u, hu⟩ := hpos; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  let σ₁ := (rotEquiv hn (u.val + 1)).trans σ
  let k₀ := (σ₁ ⟨0, hn⟩).val
  let τ := σ₁.trans (rotEquiv hn k₀).symm
  have hcyc₁ := isCyclicEquiv_rotEquiv hn (u.val + 1)
  have hcyc₂ := (isCyclicEquiv_rotEquiv hn k₀).symm
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right σ₁ hcyc₂,
      cyclicBreakCountEquiv_trans_of_isCyclicEquiv_left hcyc₁ σ]
  · simp only [τ, Equiv.trans_apply]
    have hrot0 : rotEquiv hn k₀ ⟨0, hn⟩ = σ₁ ⟨0, hn⟩ :=
      Fin.ext (by simp [rotEquiv, k₀, Nat.mod_eq_of_lt (σ₁ ⟨0, hn⟩).isLt])
    rw [← hrot0]; exact (rotEquiv hn k₀).symm_apply_apply ⟨0, hn⟩
  · have hrot_last : rotEquiv hn (u.val + 1) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = u := by
      apply Fin.ext; dsimp [rotEquiv]
      rw [show n - 1 + (u.val + 1) = u.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    intro hτ_eq
    have hσ₁_eq : σ₁ (finSucc ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
        finSucc (σ₁ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := (rotEquiv hn k₀).symm.injective
      (by simpa [τ, Equiv.trans_apply, finSucc_comm_of_isCyclicEquiv hcyc₂] using hτ_eq)
    exact hu (by simpa [σ₁, Equiv.trans_apply, finSucc_comm_of_isCyclicEquiv hcyc₁, hrot_last]
      using hσ₁_eq)

/-- **Spectral gap (part 1)**: no bijection `σ : Fin m ≃ Fin n` has
`cyclicBreakCountEquiv σ = 1`. -/
theorem cyclicBreakCountEquiv_ne_one {m n : ℕ} (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ ≠ 1 := by
  obtain rfl := eq_of_fin_equiv σ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cyclicBreakCountEquiv]
  · intro h1
    obtain ⟨τ, hτ_cnt, hτ0, hτ_last⟩ := exists_normalized_break_last hm σ (by omega)
    rw [h1, cyclicBreakCountEquiv_eq_card_finSucc, Finset.card_eq_one] at hτ_cnt
    obtain ⟨w, hw⟩ := hτ_cnt
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    obtain rfl : last = w := Finset.mem_singleton.mp (hw ▸ by simpa using hτ_last)
    have hno : ∀ j (hj : j + 1 < m), τ (finSucc ⟨j, by omega⟩) = finSucc (τ ⟨j, by omega⟩) := by
      intro j hj; by_contra hbr
      have hmem : (⟨j, by omega⟩ : Fin m) ∈ ({last} : Finset (Fin m)) :=
        hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩
      have := congrArg Fin.val (Finset.mem_singleton.mp hmem)
      dsimp [last] at this; omega
    have hord : IsOrderEquiv τ := fun ⟨r, hr⟩ ↦ by
      have := val_add_step_of_no_break τ 0 hm r (by simpa using hr) fun j hj _ _ ↦ hno j hj
      simpa [congrArg Fin.val hτ0, Nat.mod_eq_of_lt hr] using this
    have hzero := (cyclicBreakCountEquiv_eq_zero_iff hm τ).mpr hord.isCyclicEquiv
    rw [cyclicBreakCountEquiv_eq_card_finSucc, hw] at hzero; simp at hzero

/-- **Spectral gap (part 2)**: no bijection `σ : Fin m ≃ Fin n` has
`cyclicBreakCountEquiv σ = 2`. -/
theorem cyclicBreakCountEquiv_ne_two {m n : ℕ} (σ : Fin m ≃ Fin n) :
    cyclicBreakCountEquiv σ ≠ 2 := by
  obtain rfl := eq_of_fin_equiv σ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cyclicBreakCountEquiv]
  · intro h2
    obtain ⟨τ, hτ_cnt, hτ0, hτ_last⟩ := exists_normalized_break_last hm σ (by omega)
    let B := Finset.univ.filter (fun i : Fin m ↦ τ (finSucc i) ≠ finSucc (τ i))
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hlast_mem : last ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_last⟩
    have hB_card : B.card = 2 := by rw [← cyclicBreakCountEquiv_eq_card_finSucc, hτ_cnt, h2]
    obtain ⟨u, hw⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hlast_mem, hB_card] : (B.erase last).card = 1)
    have hu_erase : u ∈ B.erase last := hw ▸ Finset.mem_singleton_self u
    have hu_lt : u.val < m - 1 := by
      rcases lt_or_ge u.val (m - 1) with h | h
      · exact h
      · exact False.elim ((Finset.mem_erase.mp hu_erase).1 (Fin.ext (by dsimp [last]; omega)))
    have hno : ∀ j (hj : j + 1 < m), j ≠ u.val →
        τ (finSucc ⟨j, by omega⟩) = finSucc (τ ⟨j, by omega⟩) := by
      intro j hj hju; by_contra hbr
      have hne_last : (⟨j, by omega⟩ : Fin m) ≠ last := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last] at this; omega
      have hmem : (⟨j, by omega⟩ : Fin m) ∈ ({u} : Finset (Fin m)) :=
        hw ▸ Finset.mem_erase.mpr ⟨hne_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩⟩
      exact hju (congrArg Fin.val (Finset.mem_singleton.mp hmem))
    have hr_lt : u.val + 1 < m := by omega
    have hlow : ∀ j (hj : j < u.val + 1), (τ ⟨j, by omega⟩ : ℕ) = j := fun j hj ↦ by
      have := val_add_step_of_no_break τ 0 hm j (by omega) fun q hq _ _ ↦ hno q hq (by omega)
      simpa [congrArg Fin.val hτ0, Nat.mod_eq_of_lt (show j < m by omega)] using this
    have hhigh_mod : ∀ s (hs : u.val + 1 + s < m),
        (τ ⟨u.val + 1 + s, hs⟩ : ℕ) = ((τ ⟨u.val + 1, hr_lt⟩ : ℕ) + s) % m := fun s hs ↦
      val_add_step_of_no_break τ (u.val + 1) hr_lt s hs fun q hq _ _ ↦ hno q hq (by omega)
    have hr_val : (τ ⟨u.val + 1, hr_lt⟩ : ℕ) = u.val + 1 := by
      rcases lt_trichotomy (τ ⟨u.val + 1, hr_lt⟩ : ℕ) (u.val + 1) with hlt | heq | hgt
      · have heq : τ ⟨u.val + 1, hr_lt⟩ = τ ⟨(τ ⟨u.val + 1, hr_lt⟩).val, by omega⟩ :=
          Fin.ext (hlow _ hlt).symm
        have := congrArg Fin.val (τ.injective heq); dsimp at this; omega
      · exact heq
      · let s := m - (τ ⟨u.val + 1, hr_lt⟩ : ℕ)
        have hlt_m := (τ ⟨u.val + 1, hr_lt⟩).isLt
        have hs_lt : u.val + 1 + s < m := by omega
        have hzero_s : τ ⟨u.val + 1 + s, hs_lt⟩ = τ ⟨0, hm⟩ := by
          rw [hτ0]; apply Fin.ext
          rw [hhigh_mod s hs_lt, show (τ ⟨u.val + 1, hr_lt⟩ : ℕ) + s = m by omega, Nat.mod_self]
        have := congrArg Fin.val (τ.injective hzero_s); dsimp at this; omega
    have hord : IsOrderEquiv τ := fun ⟨j, hj⟩ ↦ by
      rcases lt_or_ge j (u.val + 1) with hjr | hjr
      · exact hlow j hjr
      · have hfin : (⟨j, hj⟩ : Fin m) = ⟨u.val + 1 + (j - (u.val + 1)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, hhigh_mod (j - (u.val + 1)) (by omega), hr_val]
        dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    have hzero := (cyclicBreakCountEquiv_eq_zero_iff hm τ).mpr hord.isCyclicEquiv
    have hcard0 : B.card = 0 := by rwa [← cyclicBreakCountEquiv_eq_card_finSucc]
    rw [hB_card] at hcard0; cases hcard0

/-- **Spectral gap characterization**: for `0 < m`, `σ : Fin m ≃ Fin n` is not a cyclic shift if
and only if `3 ≤ cyclicBreakCountEquiv σ`. -/
theorem not_isCyclicEquiv_iff_three_le_cyclicBreakCountEquiv {m n : ℕ} (hm : 0 < m)
    (σ : Fin m ≃ Fin n) : ¬ IsCyclicEquiv σ ↔ 3 ≤ cyclicBreakCountEquiv σ := by
  rw [← cyclicBreakCountEquiv_eq_zero_iff hm σ]
  have := cyclicBreakCountEquiv_ne_one σ; have := cyclicBreakCountEquiv_ne_two σ; omega

/-! ### 3. Single-leaf split lifting, general refinement lifting, and confluence -/

private def splitPhi {t : BinaryTree Unit} (m k : Fin t.numLeaves) :
    Fin (t.splitLeaf m).numLeaves :=
  ⟨if k.val < m.val then k.val else k.val + 1, by
    rw [t.numLeaves_splitLeaf]; have := k.isLt; split_ifs <;> omega⟩

private def splitEta {t : BinaryTree Unit} (m k : Fin t.numLeaves) :
    Fin (t.splitLeaf m).numLeaves :=
  ⟨if k.val ≤ m.val then k.val else k.val + 1, by
    rw [t.numLeaves_splitLeaf]; have := k.isLt; split_ifs <;> omega⟩

private def splitLeafSumEquiv (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    Fin (t.splitLeaf i).numLeaves ≃ {k : Fin t.numLeaves // k ≠ i} ⊕ Bool where
  toFun p :=
    if h₁ : p.val < i.val then
      .inl ⟨⟨p.val, lt_trans h₁ i.isLt⟩, fun heq ↦ h₁.ne (congrArg Fin.val heq)⟩
    else if _ : p.val = i.val then .inr false
    else if _ : p.val = i.val + 1 then .inr true
    else .inl ⟨⟨p.val - 1, by have := p.isLt.trans_eq (t.numLeaves_splitLeaf i); omega⟩,
      fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
  invFun
    | .inl ⟨k, _⟩ => splitPhi i k
    | .inr false => splitEta i i
    | .inr true => splitPhi i i
  left_inv p := by
    apply Fin.ext; dsimp [splitPhi, splitEta]
    by_cases h₁ : p.val < i.val <;> [simp [h₁]; by_cases h₂ : p.val = i.val]
    · simp [h₂]
    · by_cases h₃ : p.val = i.val + 1
      · simp [h₃]
      · simp [h₁, h₂, h₃, show ¬ p.val - 1 < i.val by omega]; omega
  right_inv
    | .inl ⟨k, hk⟩ => by
      have hkne : k.val ≠ i.val := Fin.val_ne_iff.mpr hk
      by_cases hlt : k.val < i.val
      · simp [splitPhi, hlt]
      · simp [splitPhi, hlt, show ¬ k.val + 1 < i.val by omega,
          show k.val + 1 ≠ i.val by omega, hkne]
    | .inr false => by simp [splitEta]
    | .inr true => by simp [splitPhi, show ¬ i.val + 1 < i.val by omega]

private lemma leafAddr_splitLeafSumEquiv_symm_inl (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (k : {k : Fin t.numLeaves // k ≠ i}) :
    (t.splitLeaf i).leafAddr ((splitLeafSumEquiv t i).symm (.inl k)) = t.leafAddr k.val := by
  by_cases hlt : k.val < i
  · have hidx : (splitLeafSumEquiv t i).symm (.inl k) =
        ⟨k.val.val, by
          rw [t.numLeaves_splitLeaf]; exact lt_trans k.val.isLt (Nat.lt_succ_self _)⟩ :=
      Fin.ext (by simp [splitLeafSumEquiv, splitPhi, hlt])
    rw [hidx, BinaryTree.leafAddr_splitLeaf_of_lt hlt]
  · have hidx : (splitLeafSumEquiv t i).symm (.inl k) =
        ⟨k.val.val + 1, by rw [t.numLeaves_splitLeaf]; exact Nat.succ_lt_succ k.val.isLt⟩ :=
      Fin.ext (by simp [splitLeafSumEquiv, splitPhi, hlt])
    have hgt : i.val + 1 < k.val.val + 1 := by
      have : k.val.val ≠ i.val := Fin.val_ne_iff.mpr k.property
      have : i.val ≤ k.val.val := le_of_not_gt hlt; omega
    rw [hidx, BinaryTree.leafAddr_splitLeaf_of_gt hgt]; simp

private lemma leafAddr_splitLeafSumEquiv_symm_inr (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (b : Bool) :
    (t.splitLeaf i).leafAddr ((splitLeafSumEquiv t i).symm (.inr b)) = t.leafAddr i ++ [b] := by
  cases b <;> simp [splitLeafSumEquiv, splitPhi, splitEta]

/-- Lift a leaf bijection `σ : Fin D.numLeaves ≃ Fin R.numLeaves` across a simultaneous single-leaf
caret split at `i : Fin D.numLeaves` and `σ i : Fin R.numLeaves`. -/
def splitLeafEquiv (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (i : Fin D.numLeaves) : Fin (D.splitLeaf i).numLeaves ≃ Fin (R.splitLeaf (σ i)).numLeaves :=
  (splitLeafSumEquiv D i).trans <|
    ((Equiv.subtypeEquiv σ (p := (· ≠ i)) (q := (· ≠ σ i))
      fun _ ↦ σ.injective.ne_iff.symm).sumCongr (Equiv.refl Bool)).trans
      (splitLeafSumEquiv R (σ i)).symm

private lemma splitLeafEquiv_symm_inl (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) (hk : k ≠ i) :
    splitLeafEquiv D R σ i ((splitLeafSumEquiv D i).symm (.inl ⟨k, hk⟩)) =
      (splitLeafSumEquiv R (σ i)).symm (.inl ⟨σ k, σ.injective.ne hk⟩) := by simp [splitLeafEquiv]

private lemma splitLeafEquiv_symm_inr (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (b : Bool) :
    splitLeafEquiv D R σ i ((splitLeafSumEquiv D i).symm (.inr b)) =
      (splitLeafSumEquiv R (σ i)).symm (.inr b) := by simp [splitLeafEquiv]

/-- Explicit index formula for `ThompsonGroupV.splitLeafEquiv`. -/
theorem splitLeafEquiv_def (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves)
    (i : Fin D.numLeaves) (p : Fin (D.splitLeaf i).numLeaves) :
    (splitLeafEquiv D R σ i p : ℕ) =
      if h₁ : p.val < i.val then
        if (σ ⟨p.val, lt_trans h₁ i.isLt⟩).val < (σ i).val then (σ ⟨p.val, lt_trans h₁ i.isLt⟩).val
        else (σ ⟨p.val, lt_trans h₁ i.isLt⟩).val + 1
      else if p.val = i.val then (σ i).val
      else if p.val = i.val + 1 then (σ i).val + 1
      else
        let r := σ ⟨p.val - 1, by have := p.isLt.trans_eq (D.numLeaves_splitLeaf i); omega⟩
        if r.val < (σ i).val then r.val else r.val + 1 := by
  dsimp [splitLeafEquiv, splitLeafSumEquiv, splitPhi, splitEta]
  by_cases h₁ : p.val < i.val <;> [simp [h₁]; by_cases h₂ : p.val = i.val]
  · simp [h₂]
  · by_cases h₃ : p.val = i.val + 1 <;> simp [h₁, h₂, h₃]

/-- Simultaneous caret splitting of leaf `i` in `D` and leaf `σ i` in `R` leaves the Cantor-space
homeomorphism `treePairHomeomorph D R σ` unchanged. -/
@[simp] theorem treePairHomeomorph_splitLeaf (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    treePairHomeomorph (D.splitLeaf i) (R.splitLeaf (σ i)) (splitLeafEquiv D R σ i) =
      treePairHomeomorph D R σ := by
  refine Homeomorph.ext fun x ↦ ?_
  rw [← (D.splitLeaf i).prependWord_leafAddr_leafTail x]
  generalize (D.splitLeaf i).leafIdx x = p; generalize (D.splitLeaf i).leafTail x = w
  rw [← (splitLeafSumEquiv D i).symm_apply_apply p]
  rcases splitLeafSumEquiv D i p with ⟨k, hk⟩ | b
  · rw [treePairHomeomorph_prependWord, splitLeafEquiv_symm_inl,
      leafAddr_splitLeafSumEquiv_symm_inl, leafAddr_splitLeafSumEquiv_symm_inl,
      treePairHomeomorph_prependWord]
  · rw [treePairHomeomorph_prependWord, splitLeafEquiv_symm_inr,
      leafAddr_splitLeafSumEquiv_symm_inr, leafAddr_splitLeafSumEquiv_symm_inr,
      PiNat.prependWord_append, PiNat.prependWord_append, treePairHomeomorph_prependWord]

private lemma splitPhi_injective {t : BinaryTree Unit} (m : Fin t.numLeaves) :
    Function.Injective (splitPhi m) := fun a b h ↦ by
  have hv := congrArg Fin.val h; dsimp [splitPhi] at hv; apply Fin.ext; split_ifs at hv <;> omega

private lemma splitEta_injective {t : BinaryTree Unit} (m : Fin t.numLeaves) :
    Function.Injective (splitEta m) := fun a b h ↦ by
  have hv := congrArg Fin.val h; dsimp [splitEta] at hv; apply Fin.ext; split_ifs at hv <;> omega

private lemma finSucc_splitPhi {t : BinaryTree Unit} (m k : Fin t.numLeaves) :
    finSucc (splitPhi m k) = splitEta m (finSucc k) := by
  apply Fin.ext; have hm := m.isLt; have hk := k.isLt
  dsimp only [finSucc, splitPhi, splitEta]; rw [t.numLeaves_splitLeaf m]
  by_cases hlt : k.val < m.val
  · simp [hlt, show k.val + 1 ≤ m.val by omega,
      Nat.mod_eq_of_lt (show k.val + 1 < t.numLeaves by omega),
      Nat.mod_eq_of_lt (show k.val + 1 < t.numLeaves + 1 by omega)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hlast | hmid
    · have hlast' : k.val + 1 = t.numLeaves := hlast
      simp [hlt, show (k.val + 1) % t.numLeaves = 0 by rw [hlast', Nat.mod_self],
        show (k.val + 1 + 1) % (t.numLeaves + 1) = 0 by rw [hlast', Nat.mod_self]]
    · simp [hlt, show ¬ k.val + 1 ≤ m.val by omega, Nat.mod_eq_of_lt hmid,
        Nat.mod_eq_of_lt (show k.val + 1 + 1 < t.numLeaves + 1 by omega)]

private lemma splitEta_eq_splitPhi {t : BinaryTree Unit} {m k : Fin t.numLeaves} (hne : k ≠ m) :
    splitEta m k = splitPhi m k := by
  apply Fin.ext; dsimp [splitPhi, splitEta]
  have : k.val ≠ m.val := Fin.val_ne_iff.mpr hne; split_ifs <;> omega

private lemma splitLeafEquiv_splitPhi (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) :
    splitLeafEquiv D R σ i (splitPhi i k) = splitPhi (σ i) (σ k) := by
  rcases eq_or_ne k i with rfl | hne
  · exact splitLeafEquiv_symm_inr D R σ k true
  · exact splitLeafEquiv_symm_inl D R σ i k hne

private lemma splitLeafEquiv_splitEta (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i k : Fin D.numLeaves) :
    splitLeafEquiv D R σ i (splitEta i k) = splitEta (σ i) (σ k) := by
  rcases eq_or_ne k i with rfl | hne
  · exact splitLeafEquiv_symm_inr D R σ k false
  · rw [splitEta_eq_splitPhi hne, splitLeafEquiv_splitPhi,
      splitEta_eq_splitPhi (σ.injective.ne hne)]

private lemma exists_splitPhi_of_ne {t : BinaryTree Unit} {i : Fin t.numLeaves}
    {p : Fin (t.splitLeaf i).numLeaves} (hp : p.val ≠ i.val) : ∃ k, splitPhi i k = p := by
  by_cases hlt : p.val < i.val
  · exact ⟨⟨p.val, lt_trans hlt i.isLt⟩, Fin.ext (by simp [splitPhi, hlt])⟩
  · refine ⟨⟨p.val - 1, by have := p.isLt.trans_eq (t.numLeaves_splitLeaf i); omega⟩, Fin.ext ?_⟩
    dsimp [splitPhi]; rw [ite_eq_right (by omega)]; omega

/-- Simultaneous caret splitting of leaf `i` in `D` and leaf `σ i` in `R` preserves the cyclic
adjacency break count `cyclicBreakCountEquiv`. -/
@[simp] theorem cyclicBreakCountEquiv_splitLeafEquiv (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    cyclicBreakCountEquiv (splitLeafEquiv D R σ i) = cyclicBreakCountEquiv σ := by
  rw [cyclicBreakCountEquiv_eq_card_finSucc, cyclicBreakCountEquiv_eq_card_finSucc]; symm
  refine Finset.card_bij (fun k _ ↦ splitPhi i k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ splitPhi_injective i h) fun p hp ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [finSucc_splitPhi, splitLeafEquiv_splitEta, splitLeafEquiv_splitPhi, finSucc_splitPhi]
    exact (splitEta_injective (σ i)).ne hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp_ne : p.val ≠ i.val := fun hpi ↦ hp <| by
      have hp_eq : p = splitEta i i := Fin.ext (by simp [splitEta, hpi])
      have hsucc_eq : finSucc p = splitPhi i i := by
        rcases p with ⟨pv, hpv⟩; dsimp at hpi; apply Fin.ext; dsimp only [finSucc, splitPhi]
        rw [D.numLeaves_splitLeaf i, hpi, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]; simp
      rw [hsucc_eq, splitLeafEquiv_splitPhi, hp_eq, splitLeafEquiv_splitEta]
      apply Fin.ext; dsimp only [finSucc, splitPhi, splitEta]
      rw [R.numLeaves_splitLeaf (σ i)]; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (σ i).isLt)]
    obtain ⟨k, rfl⟩ := exists_splitPhi_of_ne hp_ne
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun heq ↦ hp ?_⟩, rfl⟩
    rw [finSucc_splitPhi, splitLeafEquiv_splitEta, splitLeafEquiv_splitPhi, finSucc_splitPhi, heq]

@[simp] theorem isCyclicEquiv_splitLeafEquiv_iff (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    IsCyclicEquiv (splitLeafEquiv D R σ i) ↔ IsCyclicEquiv σ := by
  rw [← cyclicBreakCountEquiv_eq_zero_iff (D.splitLeaf i).numLeaves_pos,
    ← cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos, cyclicBreakCountEquiv_splitLeafEquiv]

/-- Simultaneous caret splitting preserves and reflects `IsOrderEquiv`. -/
@[simp] theorem isOrderEquiv_splitLeafEquiv_iff (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    IsOrderEquiv (splitLeafEquiv D R σ i) ↔ IsOrderEquiv σ := by
  constructor
  · intro h k
    have hi_eq : (σ i).val = i.val := by
      have := h (splitEta i i); rw [splitLeafEquiv_splitEta] at this; simpa [splitEta] using this
    have hk_eq : (splitPhi (σ i) (σ k) : ℕ) = (splitPhi i k : ℕ) := by
      rw [← splitLeafEquiv_splitPhi, h]
    dsimp [splitPhi] at hk_eq; rw [hi_eq] at hk_eq; split_ifs at hk_eq <;> omega
  · intro h p; rw [splitLeafEquiv_def, h i]
    by_cases h₁ : p.val < i.val <;>
      [simp [h₁, h ⟨p.val, lt_trans h₁ i.isLt⟩]; by_cases h₂ : p.val = i.val]
    · simp [h₂]
    · by_cases h₃ : p.val = i.val + 1
      · simp [h₃]
      · have hk_lt : p.val - 1 < D.numLeaves := by
          have := p.isLt.trans_eq (D.numLeaves_splitLeaf i); omega
        simp [h₁, h₂, h₃, h ⟨p.val - 1, hk_lt⟩, show ¬ p.val - 1 < i.val by omega]; omega

/-- **General refinement lifting**: for every tree-pair triple `(D, R, σ)` and every refinement
`hDD' : BinaryTree.IsRefinement D D'`, there exist a refinement `R'` of `R` and a lifted bijection
`σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves` representing the same Cantor-space homeomorphism, with
the same cyclic break count, equivalent `IsOrderEquiv` property, and compatible leaf-address
suffixes (`D'.leafAddr k = D.leafAddr i ++ u → R'.leafAddr (σ' k) = R.leafAddr (σ i) ++ u`). -/
theorem exists_refinement_treePair {D D' : BinaryTree Unit} (R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (hDD' : BinaryTree.IsRefinement D D') :
    ∃ (R' : BinaryTree Unit) (_ : BinaryTree.IsRefinement R R')
      (σ' : Fin D'.numLeaves ≃ Fin R'.numLeaves),
      treePairHomeomorph D' R' σ' = treePairHomeomorph D R σ ∧
      cyclicBreakCountEquiv σ' = cyclicBreakCountEquiv σ ∧
      (IsOrderEquiv σ' ↔ IsOrderEquiv σ) ∧
      ∀ (k : Fin D'.numLeaves) (i : Fin D.numLeaves) (u : List Bool),
        D'.leafAddr k = D.leafAddr i ++ u → R'.leafAddr (σ' k) = R.leafAddr (σ i) ++ u := by
  have hstar := BinaryTree.isRefinement_iff_splitStar.mp hDD'; clear hDD'
  induction hstar with
  | refl =>
    refine ⟨R, BinaryTree.IsRefinement.refl R, σ, rfl, rfl, Iff.rfl, fun k i u hk ↦ ?_⟩
    obtain rfl : k = i := by
      by_contra hne; exact (D.incomparable_leafAddr_of_ne hne).2 ⟨u, hk.symm⟩
    simp [List.append_right_eq_self.mp hk.symm]
  | @step D₂ hstar₂ m ih =>
    obtain ⟨R₂, hRR₂, σ₂, hhomeo, hcnt, hord, hsuff⟩ := ih
    refine ⟨R₂.splitLeaf (σ₂ m), hRR₂.trans (R₂.isRefinement_splitLeaf (σ₂ m)),
      splitLeafEquiv D₂ R₂ σ₂ m, (treePairHomeomorph_splitLeaf D₂ R₂ σ₂ m).trans hhomeo,
      (cyclicBreakCountEquiv_splitLeafEquiv D₂ R₂ σ₂ m).trans hcnt,
      (isOrderEquiv_splitLeafEquiv_iff D₂ R₂ σ₂ m).trans hord, fun p i u hp ↦ ?_⟩
    rw [← (splitLeafSumEquiv D₂ m).symm_apply_apply p] at hp ⊢
    generalize splitLeafSumEquiv D₂ m p = s at hp ⊢
    rcases s with ⟨k, hk⟩ | b
    · rw [leafAddr_splitLeafSumEquiv_symm_inl] at hp
      rw [splitLeafEquiv_symm_inl, leafAddr_splitLeafSumEquiv_symm_inl]; exact hsuff k i u hp
    · rw [leafAddr_splitLeafSumEquiv_symm_inr] at hp
      rw [splitLeafEquiv_symm_inr, leafAddr_splitLeafSumEquiv_symm_inr]
      obtain ⟨w₀, hw₀_mem, v, hv_eq⟩ :=
        (BinaryTree.isRefinement_iff_splitStar.mpr hstar₂) _ (D₂.leafAddr_mem_leaves m)
      obtain ⟨i', rfl⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hw₀_mem
      have hcmp : D.leafAddr i' ++ (v ++ [b]) = D.leafAddr i ++ u := by
        rw [← List.append_assoc, hv_eq, hp]
      obtain rfl : i' = i := by
        by_contra hne
        exact (PiNat.incomparable_append_of_incomparable (D.incomparable_leafAddr_of_ne hne)).ne
          hcmp
      rw [← List.append_cancel_left hcmp, ← List.append_assoc, ← hsuff m i' v hv_eq.symm]

private lemma exists_common_mid_treePair (D₁ M₁ M₂ R₂ : BinaryTree Unit)
    (σ₁ : Fin D₁.numLeaves ≃ Fin M₁.numLeaves) (σ₂ : Fin M₂.numLeaves ≃ Fin R₂.numLeaves) :
    ∃ (D' R' : BinaryTree Unit)
      (σ₁' : Fin D'.numLeaves ≃ Fin (M₂.supTree M₁).numLeaves)
      (σ₂' : Fin (M₂.supTree M₁).numLeaves ≃ Fin R'.numLeaves),
      treePairHomeomorph D' (M₂.supTree M₁) σ₁' = treePairHomeomorph D₁ M₁ σ₁ ∧
      treePairHomeomorph (M₂.supTree M₁) R' σ₂' = treePairHomeomorph M₂ R₂ σ₂ ∧
      cyclicBreakCountEquiv σ₁' = cyclicBreakCountEquiv σ₁ ∧
      cyclicBreakCountEquiv σ₂' = cyclicBreakCountEquiv σ₂ ∧
      (IsOrderEquiv σ₁' ↔ IsOrderEquiv σ₁) ∧ (IsOrderEquiv σ₂' ↔ IsOrderEquiv σ₂) := by
  obtain ⟨R', _, σ₂', h₂_hom, h₂_cnt, h₂_ord, _⟩ :=
    exists_refinement_treePair R₂ σ₂ (M₂.isRefinement_supTree_left M₁)
  obtain ⟨D', _, τ₁', h₁_inv_hom, h₁_inv_cnt, h₁_inv_ord, _⟩ :=
    exists_refinement_treePair D₁ σ₁.symm (M₂.isRefinement_supTree_right M₁)
  refine ⟨D', R', τ₁'.symm, σ₂', by simpa using congrArg Inv.inv h₁_inv_hom, h₂_hom, ?_, h₂_cnt,
    ?_, h₂_ord⟩
  · rw [cyclicBreakCountEquiv_symm, h₁_inv_cnt, cyclicBreakCountEquiv_symm]
  · rw [isOrderEquiv_symm_iff, h₁_inv_ord, isOrderEquiv_symm_iff]

private lemma exists_common_domain_eq {D₁ R₁ D₂ R₂ : BinaryTree Unit}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    ∃ (R' : BinaryTree Unit) (σ' : Fin (D₁.supTree D₂).numLeaves ≃ Fin R'.numLeaves),
      cyclicBreakCountEquiv σ' = cyclicBreakCountEquiv σ₁ ∧
      cyclicBreakCountEquiv σ' = cyclicBreakCountEquiv σ₂ ∧
      (IsOrderEquiv σ' ↔ IsOrderEquiv σ₁) ∧ (IsOrderEquiv σ' ↔ IsOrderEquiv σ₂) := by
  obtain ⟨R₁', _, σ₁', h₁_hom, h₁_cnt, h₁_ord, _⟩ :=
    exists_refinement_treePair R₁ σ₁ (D₁.isRefinement_supTree_left D₂)
  obtain ⟨R₂', _, σ₂', h₂_hom, h₂_cnt, h₂_ord, _⟩ :=
    exists_refinement_treePair R₂ σ₂ (D₁.isRefinement_supTree_right D₂)
  obtain ⟨rfl, hσ⟩ := treePairHomeomorph_eq_iff_same_domain.mp (h₁_hom.trans (h.trans h₂_hom.symm))
  obtain rfl := eq_of_heq hσ; exact ⟨R₁', σ₁', h₁_cnt, h₂_cnt, h₁_ord, h₂_ord⟩

/-- **Common-refinement confluence for cyclic break counts**: any two tree-pair triples defining the
same Cantor-space homeomorphism have equal `cyclicBreakCountEquiv`. -/
theorem cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : BinaryTree Unit}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    cyclicBreakCountEquiv σ₁ = cyclicBreakCountEquiv σ₂ := by
  obtain ⟨_, _, h₁, h₂, _, _⟩ := exists_common_domain_eq h; exact h₁.symm.trans h₂

/-- **Common-refinement confluence for cyclic shifts**: any two tree-pair triples defining the same
Cantor-space homeomorphism agree on `IsCyclicEquiv`. -/
theorem isCyclicEquiv_iff_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : BinaryTree Unit}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    IsCyclicEquiv σ₁ ↔ IsCyclicEquiv σ₂ := by
  rw [← cyclicBreakCountEquiv_eq_zero_iff D₁.numLeaves_pos,
    ← cyclicBreakCountEquiv_eq_zero_iff D₂.numLeaves_pos,
    cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq h]

/-- **Common-refinement confluence for order equivalences**: any two tree-pair triples defining the
same Cantor-space homeomorphism agree on `IsOrderEquiv`. -/
theorem isOrderEquiv_iff_of_treePairHomeomorph_eq {D₁ R₁ D₂ R₂ : BinaryTree Unit}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (h : treePairHomeomorph D₁ R₁ σ₁ = treePairHomeomorph D₂ R₂ σ₂) :
    IsOrderEquiv σ₁ ↔ IsOrderEquiv σ₂ := by
  obtain ⟨_, _, _, _, h₁, h₂⟩ := exists_common_domain_eq h; exact h₁.symm.trans h₂

end ThompsonGroupV

/-! ### 4. Thompson's group $V$ on Cantor space and cone-partition characterization -/

/-- Richard Thompson's group $V$, realized as the subgroup of `(ℕ → Bool) ≃ₜ (ℕ → Bool)` consisting
of all tree-pair prefix-substitution homeomorphisms `ThompsonGroupV.treePairHomeomorph D R σ`. -/
def thompsonVSubgroup : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) where
  carrier := {f | ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    ThompsonGroupV.treePairHomeomorph D R σ = f}
  one_mem' := ⟨.nil, .nil, Equiv.refl _, ThompsonGroupV.treePairHomeomorph_refl .nil⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, rfl⟩
    exact ⟨R, D, σ.symm, (ThompsonGroupV.inv_treePairHomeomorph D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, rfl⟩ ⟨D₁, M₁, σ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', h₁, h₂, _, _, _, _⟩ :=
      ThompsonGroupV.exists_common_mid_treePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', by rw [← ThompsonGroupV.treePairHomeomorph_mul_same, h₁, h₂]⟩

@[simp, grind =] theorem mem_thompsonVSubgroup_iff {f : (ℕ → Bool) ≃ₜ (ℕ → Bool)} :
    f ∈ thompsonVSubgroup ↔ ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      ThompsonGroupV.treePairHomeomorph D R σ = f := by rfl

/-- Every `ThompsonGroupV.treePairHomeomorph D R σ` belongs to `thompsonVSubgroup`. -/
theorem treePairHomeomorph_mem_thompsonVSubgroup (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    ThompsonGroupV.treePairHomeomorph D R σ ∈ thompsonVSubgroup := ⟨D, R, σ, rfl⟩

private lemma exists_tree_equiv_of_cone_partition {n : ℕ} (α : Fin n → List Bool)
    (hcov : (⋃ i, PiNat.wordCylinder (α i)) = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (PiNat.wordCylinder (α i)) (PiNat.wordCylinder (α j))) :
    ∃ (D : BinaryTree Unit) (e : Fin D.numLeaves ≃ Fin n), ∀ p, α (e p) = D.leafAddr p := by
  classical
  have hinj : Function.Injective α := fun i j hij ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := Bool) (α i)
    exact Set.disjoint_left.mp (hdisj hne) hx (hij ▸ hx)
  let S : Finset (List Bool) := Finset.univ.image α
  have hS_inc : (S : Set (List Bool)).Pairwise PiNat.Incomparable := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact PiNat.disjoint_wordCylinder_iff_incomparable.mp (hdisj fun hij ↦ huv (congrArg α hij))
  obtain ⟨D, hD, _⟩ :=
    BinaryTree.exists_unique_tree_of_cone_partition hS_inc (by simpa [S] using hcov)
  have hmem_S (p : Fin D.numLeaves) : ∃ i : Fin n, α i = D.leafAddr p := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hD ▸ List.mem_toFinset.mpr (D.leafAddr_mem_leaves p))
    exact ⟨i, hi⟩
  have hmem_D (i : Fin n) : ∃ p : Fin D.numLeaves, D.leafAddr p = α i :=
    BinaryTree.mem_leaves_iff_exists_leafAddr.mp
      (List.mem_toFinset.mp (hD.symm ▸ Finset.mem_image_of_mem α (Finset.mem_univ i)))
  exact ⟨D, ⟨fun p ↦ (hmem_S p).choose, fun i ↦ (hmem_D i).choose,
    fun p ↦ D.leafAddr_injective ((hmem_D _).choose_spec.trans (hmem_S p).choose_spec),
    fun i ↦ hinj ((hmem_S _).choose_spec.trans (hmem_D i).choose_spec)⟩,
    fun p ↦ (hmem_S p).choose_spec⟩

/-- **Cone-partition characterization of $V$**: a Cantor-space homeomorphism `f` belongs to
`thompsonVSubgroup` if and only if there exist finite clopen word-cone partitions `(α i)` and
`(β i)` of `ℕ → Bool` indexed by `Fin n` on which `f` acts by prefix substitution
`f (PiNat.prependWord (α i) w) = PiNat.prependWord (β i) w`. -/
theorem mem_thompsonVSubgroup_iff_exists_cone_partition {f : (ℕ → Bool) ≃ₜ (ℕ → Bool)} :
    f ∈ thompsonVSubgroup ↔
      ∃ (n : ℕ) (α β : Fin n → List Bool),
        (⋃ i, PiNat.wordCylinder (α i)) = Set.univ ∧
        Pairwise (fun i j ↦ Disjoint (PiNat.wordCylinder (α i)) (PiNat.wordCylinder (α j))) ∧
        (⋃ i, PiNat.wordCylinder (β i)) = Set.univ ∧
        Pairwise (fun i j ↦ Disjoint (PiNat.wordCylinder (β i)) (PiNat.wordCylinder (β j))) ∧
        ∀ (i : Fin n) (w : ℕ → Bool),
          f (PiNat.prependWord (α i) w) = PiNat.prependWord (β i) w := by
  constructor
  · rintro ⟨D, R, σ, rfl⟩
    refine ⟨D.numLeaves, D.leafAddr, fun i ↦ R.leafAddr (σ i),
      D.iUnion_wordCylinder_leafAddr, D.pairwise_disjoint_wordCylinder_leafAddr,
      Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr
        ⟨σ.symm (R.leafIdx y), by simpa using R.mem_wordCylinder_leafAddr_leafIdx y⟩,
      fun _ _ hij ↦ R.pairwise_disjoint_wordCylinder_leafAddr (σ.injective.ne hij),
      ThompsonGroupV.treePairHomeomorph_prependWord D R σ⟩
  · rintro ⟨n, α, β, hα_cov, hα_disj, hβ_cov, hβ_disj, hf⟩
    obtain ⟨D, eα, heα⟩ := exists_tree_equiv_of_cone_partition α hα_cov hα_disj
    obtain ⟨R, eβ, heβ⟩ := exists_tree_equiv_of_cone_partition β hβ_cov hβ_disj
    refine ⟨D, R, eα.trans eβ.symm, Homeomorph.ext fun x ↦ ?_⟩
    rw [← D.prependWord_leafAddr_leafTail x]
    generalize D.leafIdx x = p; generalize D.leafTail x = w
    rw [ThompsonGroupV.treePairHomeomorph_prependWord, Equiv.trans_apply,
      ← heβ (eβ.symm (eα p)), eβ.apply_symm_apply, ← heα p, hf]

/-- Richard Thompson's group $V$ on Cantor space `ℕ → Bool`, defined as the carrier subtype of
`thompsonVSubgroup ≤ (ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
abbrev ThompsonGroupV : Type := ↥thompsonVSubgroup

/-! ### 5. Tree-pair constructors, cyclic breaks on $V$, subgroups $T$ and $F$, and strictness -/

namespace ThompsonGroupV

/-- Construct an element of `ThompsonGroupV` from a domain tree `D`, a range tree `R`, and a leaf
bijection `σ : Fin D.numLeaves ≃ Fin R.numLeaves`. -/
def mkTreePair (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : ThompsonGroupV :=
  ⟨treePairHomeomorph D R σ, D, R, σ, rfl⟩

@[simp, grind =] theorem coe_mkTreePair (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (mkTreePair D R σ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) = treePairHomeomorph D R σ := by rfl

/-- Action of `g : ThompsonGroupV` on `x : ℕ → Bool` agrees with evaluating the underlying
homeomorphism `(g : (ℕ → Bool) ≃ₜ (ℕ → Bool))`. -/
theorem smul_def (g : ThompsonGroupV) (x : ℕ → Bool) :
    g • x = (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)) x := by rfl

@[simp, grind =] theorem mkTreePair_smul_prependWord (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) (w : ℕ → Bool) :
    mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w =
      PiNat.prependWord (R.leafAddr (σ i)) w := treePairHomeomorph_prependWord D R σ i w

@[simp] theorem mkTreePair_refl (D : BinaryTree Unit) :
    mkTreePair D D (Equiv.refl _) = 1 := Subtype.ext (treePairHomeomorph_refl D)

@[simp] theorem mkTreePair_inv (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    (mkTreePair D R σ)⁻¹ = mkTreePair R D σ.symm := Subtype.ext (inv_treePairHomeomorph D R σ)

/-- Multiplication of two elements of `ThompsonGroupV` sharing a common intermediate tree `M`. -/
theorem mkTreePair_mul_same (D M R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin M.numLeaves) (τ : Fin M.numLeaves ≃ Fin R.numLeaves) :
    mkTreePair M R τ * mkTreePair D M σ = mkTreePair D R (σ.trans τ) :=
  Subtype.ext (treePairHomeomorph_mul_same D M R σ τ)

@[simp] theorem mkTreePair_splitLeaf (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    mkTreePair (D.splitLeaf i) (R.splitLeaf (σ i)) (splitLeafEquiv D R σ i) = mkTreePair D R σ :=
  Subtype.ext (treePairHomeomorph_splitLeaf D R σ i)

/-- Every element of `ThompsonGroupV` is represented by some tree-pair triple `(D, R, σ)`. -/
theorem exists_mkTreePair (g : ThompsonGroupV) :
    ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves), mkTreePair D R σ = g := by
  obtain ⟨D, R, σ, h⟩ := g.property; exact ⟨D, R, σ, Subtype.ext h⟩

/-- Equal-domain uniqueness of `mkTreePair`. -/
theorem mkTreePair_eq_iff_same_domain {D R₁ R₂ : BinaryTree Unit}
    {σ₁ : Fin D.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D.numLeaves ≃ Fin R₂.numLeaves} :
    mkTreePair D R₁ σ₁ = mkTreePair D R₂ σ₂ ↔ R₁ = R₂ ∧ HEq σ₁ σ₂ := by
  rw [Subtype.ext_iff, coe_mkTreePair, coe_mkTreePair, treePairHomeomorph_eq_iff_same_domain]

@[simp, grind =] theorem mkTreePair_inj_right {D R : BinaryTree Unit}
    {σ₁ σ₂ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ₁ = mkTreePair D R σ₂ ↔ σ₁ = σ₂ := by
  rw [Subtype.ext_iff, coe_mkTreePair, coe_mkTreePair, treePairHomeomorph_inj_right]

/-- The well-defined cyclic adjacency break invariant `b : ThompsonGroupV → ℕ`, independent of the
chosen representing tree-pair triple. -/
noncomputable def cyclicBreakCount (g : ThompsonGroupV) : ℕ :=
  cyclicBreakCountEquiv (exists_mkTreePair g).choose_spec.choose_spec.choose

@[simp, grind =] theorem cyclicBreakCount_mkTreePair (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    cyclicBreakCount (mkTreePair D R σ) = cyclicBreakCountEquiv σ :=
  cyclicBreakCountEquiv_eq_of_treePairHomeomorph_eq <| congrArg Subtype.val
    (exists_mkTreePair (mkTreePair D R σ)).choose_spec.choose_spec.choose_spec

/-- Characterizing equation for `ThompsonGroupV.cyclicBreakCount`. -/
theorem cyclicBreakCount_def (g : ThompsonGroupV) :
    cyclicBreakCount g =
      cyclicBreakCountEquiv (exists_mkTreePair g).choose_spec.choose_spec.choose := by rfl

@[simp] theorem cyclicBreakCount_one : cyclicBreakCount 1 = 0 := by
  rw [← mkTreePair_refl .nil, cyclicBreakCount_mkTreePair, cyclicBreakCountEquiv_refl]

@[simp] theorem cyclicBreakCount_inv (g : ThompsonGroupV) :
    cyclicBreakCount g⁻¹ = cyclicBreakCount g := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_inv, cyclicBreakCount_mkTreePair, cyclicBreakCount_mkTreePair,
    cyclicBreakCountEquiv_symm]

/-- **Spectral gap on $V$ (part 1)**: `cyclicBreakCount g ≠ 1` for every `g : ThompsonGroupV`. -/
theorem cyclicBreakCount_ne_one (g : ThompsonGroupV) : cyclicBreakCount g ≠ 1 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g; simpa using cyclicBreakCountEquiv_ne_one σ

/-- **Spectral gap on $V$ (part 2)**: `cyclicBreakCount g ≠ 2` for every `g : ThompsonGroupV`. -/
theorem cyclicBreakCount_ne_two (g : ThompsonGroupV) : cyclicBreakCount g ≠ 2 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g; simpa using cyclicBreakCountEquiv_ne_two σ

private lemma exists_common_mid_mkTreePair (D₁ M₁ M₂ R₂ : BinaryTree Unit)
    (σ₁ : Fin D₁.numLeaves ≃ Fin M₁.numLeaves) (σ₂ : Fin M₂.numLeaves ≃ Fin R₂.numLeaves) :
    ∃ (D' R' : BinaryTree Unit)
      (σ₁' : Fin D'.numLeaves ≃ Fin (M₂.supTree M₁).numLeaves)
      (σ₂' : Fin (M₂.supTree M₁).numLeaves ≃ Fin R'.numLeaves),
      mkTreePair M₂ R₂ σ₂ * mkTreePair D₁ M₁ σ₁ = mkTreePair D' R' (σ₁'.trans σ₂') ∧
      cyclicBreakCountEquiv σ₁' = cyclicBreakCountEquiv σ₁ ∧
      cyclicBreakCountEquiv σ₂' = cyclicBreakCountEquiv σ₂ ∧
      (IsCyclicEquiv σ₁' ↔ IsCyclicEquiv σ₁) ∧ (IsCyclicEquiv σ₂' ↔ IsCyclicEquiv σ₂) ∧
      (IsOrderEquiv σ₁' ↔ IsOrderEquiv σ₁) ∧ (IsOrderEquiv σ₂' ↔ IsOrderEquiv σ₂) := by
  obtain ⟨D', R', σ₁', σ₂', h₁, h₂, hc₁, hc₂, ho₁, ho₂⟩ :=
    exists_common_mid_treePair D₁ M₁ M₂ R₂ σ₁ σ₂
  refine ⟨D', R', σ₁', σ₂', Subtype.ext (by
    rw [Subgroup.coe_mul, coe_mkTreePair, coe_mkTreePair, coe_mkTreePair,
      ← treePairHomeomorph_mul_same, h₁, h₂]), hc₁, hc₂, ?_, ?_, ho₁, ho₂⟩
  · rw [← cyclicBreakCountEquiv_eq_zero_iff D'.numLeaves_pos, hc₁,
      cyclicBreakCountEquiv_eq_zero_iff D₁.numLeaves_pos]
  · rw [← cyclicBreakCountEquiv_eq_zero_iff (M₂.supTree M₁).numLeaves_pos, hc₂,
      cyclicBreakCountEquiv_eq_zero_iff M₂.numLeaves_pos]

/-- Richard Thompson's circle group $T$, realized as the subgroup of `ThompsonGroupV` represented
by tree-pair triples whose leaf bijection is a cyclic shift (`IsCyclicEquiv`). -/
def thompsonT : Subgroup ThompsonGroupV where
  carrier := {g | ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    IsCyclicEquiv σ ∧ mkTreePair D R σ = g}
  one_mem' := ⟨.nil, .nil, Equiv.refl _, isCyclicEquiv_refl _, mkTreePair_refl .nil⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨R, D, σ.symm, hσ.symm, (mkTreePair_inv D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ ⟨D₁, M₁, σ₁, hσ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', hmul, _, _, hcyc₁, hcyc₂, _, _⟩ :=
      exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', (hcyc₁.mpr hσ₁).trans (hcyc₂.mpr hσ₂), hmul.symm⟩

@[grind =] theorem mem_thompsonT_iff {g : ThompsonGroupV} :
    g ∈ thompsonT ↔ ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      IsCyclicEquiv σ ∧ mkTreePair D R σ = g := by rfl

@[simp, grind =] theorem mkTreePair_mem_thompsonT_iff {D R : BinaryTree Unit}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ ∈ thompsonT ↔ IsCyclicEquiv σ :=
  ⟨fun ⟨_, _, _, hσ', heq⟩ ↦
    (isCyclicEquiv_iff_of_treePairHomeomorph_eq (congrArg Subtype.val heq)).mp hσ',
   fun hσ ↦ ⟨D, R, σ, hσ, rfl⟩⟩

/-- An element `g : ThompsonGroupV` belongs to `thompsonT` iff `cyclicBreakCount g = 0`. -/
theorem mem_thompsonT_iff_cyclicBreakCount_eq_zero {g : ThompsonGroupV} :
    g ∈ thompsonT ↔ cyclicBreakCount g = 0 := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonT_iff, cyclicBreakCount_mkTreePair,
    cyclicBreakCountEquiv_eq_zero_iff D.numLeaves_pos]

/-- **Spectral gap characterization of $V \setminus T$**: `g ∉ thompsonT` iff
`3 ≤ cyclicBreakCount g`. -/
theorem notMem_thompsonT_iff_three_le_cyclicBreakCount {g : ThompsonGroupV} :
    g ∉ thompsonT ↔ 3 ≤ cyclicBreakCount g := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonT_iff, cyclicBreakCount_mkTreePair,
    not_isCyclicEquiv_iff_three_le_cyclicBreakCountEquiv D.numLeaves_pos]

/-- Left multiplication by an element of `thompsonT` preserves `cyclicBreakCount`. -/
theorem cyclicBreakCount_mul_left_of_mem_thompsonT {t g : ThompsonGroupV} (ht : t ∈ thompsonT) :
    cyclicBreakCount (t * g) = cyclicBreakCount g := by
  obtain ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ := ht; obtain ⟨D₁, M₁, σ₁, rfl⟩ := exists_mkTreePair g
  obtain ⟨D', R', σ₁', σ₂', hmul, hcnt₁, _, _, hcyc₂, _, _⟩ :=
    exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
  rw [hmul, cyclicBreakCount_mkTreePair, cyclicBreakCount_mkTreePair,
    cyclicBreakCountEquiv_trans_of_isCyclicEquiv_right σ₁' (hcyc₂.mpr hσ₂), hcnt₁]

/-- Right multiplication by an element of `thompsonT` preserves `cyclicBreakCount`. -/
theorem cyclicBreakCount_mul_right_of_mem_thompsonT {g t : ThompsonGroupV} (ht : t ∈ thompsonT) :
    cyclicBreakCount (g * t) = cyclicBreakCount g := by
  rw [← cyclicBreakCount_inv (g * t), mul_inv_rev,
    cyclicBreakCount_mul_left_of_mem_thompsonT (thompsonT.inv_mem ht), cyclicBreakCount_inv]

/-- Two-sided $T$-bi-invariance of `cyclicBreakCount` on `ThompsonGroupV`. -/
theorem cyclicBreakCount_mul_left_right_of_mem_thompsonT {t₁ g t₂ : ThompsonGroupV}
    (ht₁ : t₁ ∈ thompsonT) (ht₂ : t₂ ∈ thompsonT) :
    cyclicBreakCount (t₁ * g * t₂) = cyclicBreakCount g := by
  rw [cyclicBreakCount_mul_right_of_mem_thompsonT ht₂,
    cyclicBreakCount_mul_left_of_mem_thompsonT ht₁]

/-- Richard Thompson's group $F$, realized as the subgroup of `ThompsonGroupV` represented by
tree-pair triples whose leaf bijection is order-preserving (`IsOrderEquiv`). -/
def thompsonF : Subgroup ThompsonGroupV where
  carrier := {g | ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
    IsOrderEquiv σ ∧ mkTreePair D R σ = g}
  one_mem' := ⟨.nil, .nil, Equiv.refl _, isOrderEquiv_refl _, mkTreePair_refl .nil⟩
  inv_mem' := by
    rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨R, D, σ.symm, hσ.symm, (mkTreePair_inv D R σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M₂, R₂, σ₂, hσ₂, rfl⟩ ⟨D₁, M₁, σ₁, hσ₁, rfl⟩
    obtain ⟨D', R', σ₁', σ₂', hmul, _, _, _, _, hord₁, hord₂⟩ :=
      exists_common_mid_mkTreePair D₁ M₁ M₂ R₂ σ₁ σ₂
    exact ⟨D', R', σ₁'.trans σ₂', (hord₁.mpr hσ₁).trans (hord₂.mpr hσ₂), hmul.symm⟩

@[grind =] theorem mem_thompsonF_iff {g : ThompsonGroupV} :
    g ∈ thompsonF ↔ ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      IsOrderEquiv σ ∧ mkTreePair D R σ = g := by rfl

@[simp, grind =] theorem mkTreePair_mem_thompsonF_iff {D R : BinaryTree Unit}
    {σ : Fin D.numLeaves ≃ Fin R.numLeaves} :
    mkTreePair D R σ ∈ thompsonF ↔ IsOrderEquiv σ :=
  ⟨fun ⟨_, _, _, hσ', heq⟩ ↦
    (isOrderEquiv_iff_of_treePairHomeomorph_eq (congrArg Subtype.val heq)).mp hσ',
   fun hσ ↦ ⟨D, R, σ, hσ, rfl⟩⟩

/-- Subgroup inclusion $F \le T$ inside `ThompsonGroupV`. -/
theorem thompsonF_le_thompsonT : thompsonF ≤ thompsonT := by
  rintro _ ⟨D, R, σ, hσ, rfl⟩; exact ⟨D, R, σ, hσ.isCyclicEquiv, rfl⟩

private lemma toLex_prependWord_lt_iff (w : List Bool) (u v : ℕ → Bool) :
    toLex (PiNat.prependWord w u) < toLex (PiNat.prependWord w v) ↔ toLex u < toLex v := by
  change Pi.Lex (· < ·) (· < ·) (PiNat.prependWord w u) (PiNat.prependWord w v) ↔
    Pi.Lex (· < ·) (· < ·) u v
  constructor
  · rintro ⟨k, h_eq, h_lt⟩
    rcases lt_or_ge k w.length with hkw | hkw
    · rw [PiNat.prependWord_apply_of_lt hkw, PiNat.prependWord_apply_of_lt hkw] at h_lt
      exact False.elim (lt_irrefl _ h_lt)
    · refine ⟨k - w.length, fun j hj ↦ by simpa using h_eq (w.length + j) (by omega), ?_⟩
      rw [(Nat.add_sub_of_le hkw).symm] at h_lt; simpa using h_lt
  · rintro ⟨m, h_eq, h_lt⟩
    refine ⟨w.length + m, fun j hj ↦ ?_, by simpa using h_lt⟩
    rcases lt_or_ge j w.length with hjw | hjw
    · rw [PiNat.prependWord_apply_of_lt hjw, PiNat.prependWord_apply_of_lt hjw]
    · rw [PiNat.prependWord_apply_of_le hjw, PiNat.prependWord_apply_of_le hjw]
      exact h_eq (j - w.length) (by omega)

/-- **Lexicographic order characterization of $F$** ($F = V \cap \mathrm{Aut}(\mathfrak{C},
\le_{\mathrm{lex}})$): an element `g : ThompsonGroupV` belongs to `thompsonF` if and only if its
action on Cantor space `ℕ → Bool` is strictly monotone with respect to the lexicographic order. -/
theorem mem_thompsonF_iff_strictMono_toLex {g : ThompsonGroupV} :
    g ∈ thompsonF ↔ ∀ x y : ℕ → Bool, toLex x < toLex y → toLex (g • x) < toLex (g • y) := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [mkTreePair_mem_thompsonF_iff, isOrderEquiv_iff_strictMono]
  constructor
  · intro hmono x y hxy
    let i := D.leafIdx x; let j := D.leafIdx y
    rcases lt_trichotomy i j with hij | heq | hji
    · have hgx : mkTreePair D R σ • x ∈ PiNat.wordCylinder (R.leafAddr (σ i)) := by
        rw [← D.prependWord_leafAddr_leafTail x, mkTreePair_smul_prependWord]
        exact PiNat.prependWord_mem_wordCylinder _ _
      have hgy : mkTreePair D R σ • y ∈ PiNat.wordCylinder (R.leafAddr (σ j)) := by
        rw [← D.prependWord_leafAddr_leafTail y, mkTreePair_smul_prependWord]
        exact PiNat.prependWord_mem_wordCylinder _ _
      exact PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (R.addrLt_leafAddr_iff.mpr (hmono hij)) _ hgx _ hgy
    · rw [← D.prependWord_leafAddr_leafTail x, ← D.prependWord_leafAddr_leafTail y] at hxy ⊢
      change toLex (PiNat.prependWord (D.leafAddr i) (D.leafTail x)) <
        toLex (PiNat.prependWord (D.leafAddr j) (D.leafTail y)) at hxy
      rw [heq, toLex_prependWord_lt_iff] at hxy
      change toLex (mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) (D.leafTail x)) <
        toLex (mkTreePair D R σ • PiNat.prependWord (D.leafAddr j) (D.leafTail y))
      rwa [heq, mkTreePair_smul_prependWord, mkTreePair_smul_prependWord, toLex_prependWord_lt_iff]
    · exact False.elim <| lt_asymm hxy <| PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (D.addrLt_leafAddr_iff.mpr hji) y (D.mem_wordCylinder_leafAddr_leafIdx y)
        x (D.mem_wordCylinder_leafAddr_leafIdx x)
  · intro hlex i j hij
    let z : ℕ → Bool := fun _ ↦ false
    have hgxy := hlex _ _ <| PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
      (D.addrLt_leafAddr_iff.mpr hij) _ (PiNat.prependWord_mem_wordCylinder _ z) _
      (PiNat.prependWord_mem_wordCylinder _ z)
    rw [mkTreePair_smul_prependWord, mkTreePair_smul_prependWord] at hgxy
    rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hgxy; exact False.elim (lt_irrefl _ hgxy)
    · exact False.elim <| lt_asymm hgxy <| PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt.mp
        (R.addrLt_leafAddr_iff.mpr hgt) _ (PiNat.prependWord_mem_wordCylinder _ z)
        _ (PiNat.prependWord_mem_wordCylinder _ z)

/-- The root-caret swap $c \in T \setminus F$ exchanging `0 w` and `1 w` on `.nil △ .nil`. -/
def rootSwap : ThompsonGroupV :=
  mkTreePair (.nil △ .nil) (.nil △ .nil) (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩)

/-- `rootSwap` belongs to `thompsonT`. -/
theorem rootSwap_mem_thompsonT : rootSwap ∈ thompsonT := by
  rw [mem_thompsonT_iff_cyclicBreakCount_eq_zero, rootSwap, cyclicBreakCount_mkTreePair]; decide

/-- `rootSwap` does not belong to `thompsonF`. -/
theorem rootSwap_notMem_thompsonF : rootSwap ∉ thompsonF := by
  rw [rootSwap, mkTreePair_mem_thompsonF_iff, isOrderEquiv_iff]
  intro h; have h0 := h ⟨0, by decide⟩; revert h0; decide

/-- Strict subgroup inclusion $F < T$ inside `ThompsonGroupV`. -/
theorem thompsonF_lt_thompsonT : thompsonF < thompsonT :=
  lt_of_le_not_ge thompsonF_le_thompsonT fun hle ↦
    rootSwap_notMem_thompsonF (hle rootSwap_mem_thompsonT)

/-- `thompsonF` is a proper subgroup of `thompsonT`. -/
theorem thompsonF_ne_thompsonT : thompsonF ≠ thompsonT := thompsonF_lt_thompsonT.ne

/-- The elementary cone swap $(00\;01) \in V \setminus T$ exchanging `00 w` and `01 w` while fixing
`1 w`, achieving the minimal nonzero cyclic break count $3$. -/
def swapZeroZeroZeroOne : ThompsonGroupV :=
  mkTreePair ((.nil △ .nil) △ .nil) ((.nil △ .nil) △ .nil)
    (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩)

/-- The cone swap `swapZeroZeroZeroOne` has cyclic adjacency break count $3$. -/
@[simp] theorem cyclicBreakCount_swapZeroZeroZeroOne :
    cyclicBreakCount swapZeroZeroZeroOne = 3 := by
  rw [swapZeroZeroZeroOne, cyclicBreakCount_mkTreePair]; decide

/-- `swapZeroZeroZeroOne` does not belong to `thompsonT`. -/
theorem swapZeroZeroZeroOne_notMem_thompsonT : swapZeroZeroZeroOne ∉ thompsonT := by
  rw [notMem_thompsonT_iff_three_le_cyclicBreakCount, cyclicBreakCount_swapZeroZeroZeroOne]

/-- Strict subgroup inclusion $T < V$ (`thompsonT < ⊤`) inside `ThompsonGroupV`. -/
theorem thompsonT_lt_top : thompsonT < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    swapZeroZeroZeroOne_notMem_thompsonT (htop ▸ Subgroup.mem_top _)

/-- `thompsonT` is a proper subgroup of `ThompsonGroupV`. -/
theorem thompsonT_ne_top : thompsonT ≠ ⊤ := thompsonT_lt_top.ne

/-- The elementary cone swap $(00\;10) \in V \setminus T$ exchanging `00 w` and `10 w` while fixing
`01 w` and `11 w`, having cyclic break count $4$. -/
def swapZeroZeroOneZero : ThompsonGroupV :=
  mkTreePair ((.nil △ .nil) △ (.nil △ .nil)) ((.nil △ .nil) △ (.nil △ .nil))
    (Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩)

/-- The cone swap `swapZeroZeroOneZero` has cyclic adjacency break count $4$. -/
@[simp] theorem cyclicBreakCount_swapZeroZeroOneZero :
    cyclicBreakCount swapZeroZeroOneZero = 4 := by
  rw [swapZeroZeroOneZero, cyclicBreakCount_mkTreePair]; decide

/-- `swapZeroZeroOneZero` does not belong to `thompsonT`. -/
theorem swapZeroZeroOneZero_notMem_thompsonT : swapZeroZeroOneZero ∉ thompsonT := by
  rw [notMem_thompsonT_iff_three_le_cyclicBreakCount, cyclicBreakCount_swapZeroZeroOneZero]; omega

/-- Separation of $(T, T)$-double cosets in $V$: `swapZeroZeroZeroOne` (break count $3$) and
`swapZeroZeroOneZero` (break count $4$) lie in disjoint double cosets $T g T$. -/
theorem mul_swapZeroZeroZeroOne_mul_ne_swapZeroZeroOneZero {t₁ t₂ : ThompsonGroupV}
    (ht₁ : t₁ ∈ thompsonT) (ht₂ : t₂ ∈ thompsonT) :
    t₁ * swapZeroZeroZeroOne * t₂ ≠ swapZeroZeroOneZero := by
  intro heq; have hcnt := congrArg cyclicBreakCount heq
  rw [cyclicBreakCount_mul_left_right_of_mem_thompsonT ht₁ ht₂,
    cyclicBreakCount_swapZeroZeroZeroOne, cyclicBreakCount_swapZeroZeroOneZero] at hcnt
  omega

end ThompsonGroupV
