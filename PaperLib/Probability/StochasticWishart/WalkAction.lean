module

public import PaperLib.Probability.StochasticWishart.WalkClassification

/-!
# Symmetries, Morphisms, and Head Contraction on Bipartite Closed Walks

Shared cyclic-shift, reversal, label-transport, and head-contraction operations on
`BipartiteClosedWalk`:

1. Cyclic index operations `addIdx`, `negIdx`, `revIdx`, and `addIdxEquiv` on `Fin p`.
2. Equivalence `bipartiteClosedWalkEquivProd` with function pairs `(Fin p → R) × (Fin p → C)` and
   the resulting `Fintype` instance `instFintypeBipartiteClosedWalk`.
3. Cyclic shift `BipartiteClosedWalk.shift`, reversal `BipartiteClosedWalk.reverse`, label map
   `BipartiteClosedWalk.map`, and head contraction `BipartiteClosedWalk.dropHead`, preserving
   vertex supports, edge supports, and edge multiplicities as appropriate.
4. Row/column vertex projections `rowFinset`, `colFinset` and the bridge-step parity identity
   `card_filter_evenEdge_eq_oddEdge_of_bridge`.

## Main declarations

* `ProbabilityTheory.BipartiteClosedWalk.addIdx`, `negIdx`, `revIdx`, `addIdxEquiv`.
* `ProbabilityTheory.bipartiteClosedWalkEquivProd`,
  `ProbabilityTheory.BipartiteClosedWalk.instFintypeBipartiteClosedWalk`.
* `ProbabilityTheory.BipartiteClosedWalk.shift`, `reverse`, `map`, `dropHead`.
* `ProbabilityTheory.BipartiteClosedWalk.rowFinset`, `colFinset`,
  `card_vertexFinset_eq_rowFinset_add_colFinset`, `card_filter_evenEdge_eq_oddEdge_of_bridge`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset SimpleGraph

namespace BipartiteClosedWalk

variable {R C R' C' : Type*} {p r : ℕ}

section IndexOps

/-- Cyclic index addition on `Fin p`. -/
def addIdx {p : ℕ} (s t : Fin p) : Fin p := ⟨(s.val + t.val) % p, Nat.mod_lt _ t.pos⟩

/-- Cyclic index negation on `Fin p`. -/
def negIdx {p : ℕ} (s : Fin p) : Fin p := ⟨(p - s.val) % p, Nat.mod_lt _ s.pos⟩

/-- Reversal index `r - 1 - k` on `Fin r`. -/
def revIdx {r : ℕ} (k : Fin r) : Fin r := ⟨r - 1 - k.val, by omega⟩

@[simp, grind =]
lemma val_addIdx {p : ℕ} (s t : Fin p) : (addIdx s t).val = (s.val + t.val) % p := rfl

@[simp, grind =]
lemma val_negIdx {p : ℕ} (s : Fin p) : (negIdx s).val = (p - s.val) % p := rfl

@[simp, grind =]
lemma val_revIdx {r : ℕ} (k : Fin r) : (revIdx k).val = r - 1 - k.val := rfl

@[simp]
lemma addIdx_zero {p : ℕ} (s : Fin p) : addIdx s ⟨0, s.pos⟩ = s := by
  ext; simp [Nat.mod_eq_of_lt s.isLt]

@[simp]
lemma zero_addIdx {p : ℕ} (t : Fin p) : addIdx ⟨0, t.pos⟩ t = t := by
  ext; simp [Nat.mod_eq_of_lt t.isLt]

lemma addIdx_assoc {p : ℕ} (a b c : Fin p) :
    addIdx (addIdx a b) c = addIdx a (addIdx b c) := by
  ext; simp only [val_addIdx, Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

@[simp]
lemma addIdx_negIdx {p : ℕ} (s : Fin p) : addIdx s (negIdx s) = ⟨0, s.pos⟩ := by
  ext; have hs := s.isLt; simp only [val_addIdx, val_negIdx, Nat.add_mod_mod]
  rw [Nat.add_sub_cancel' hs.le, Nat.mod_self]

@[simp]
lemma negIdx_addIdx {p : ℕ} (s : Fin p) : addIdx (negIdx s) s = ⟨0, s.pos⟩ := by
  ext; have hs := s.isLt; simp only [val_addIdx, val_negIdx, Nat.mod_add_mod]
  rw [Nat.sub_add_cancel hs.le, Nat.mod_self]

@[simp]
lemma negIdx_negIdx {p : ℕ} (s : Fin p) : negIdx (negIdx s) = s := by
  ext; have hs := s.isLt
  by_cases hs0 : s.val = 0
  · simp [val_negIdx, hs0]
  · have hlt : p - s.val < p := by omega
    rw [val_negIdx, val_negIdx, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega

lemma negIdx_injective {p : ℕ} : Function.Injective (negIdx (p := p)) :=
  Function.LeftInverse.injective negIdx_negIdx

lemma addIdx_nextIdx {p : ℕ} (s t : Fin p) : nextIdx (addIdx s t) = addIdx s (nextIdx t) := by
  ext; simp only [val_nextIdx, val_addIdx, Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

lemma addIdx_injective {p : ℕ} (s : Fin p) : Function.Injective (addIdx s) := by
  intro t₁ t₂ h
  have h' := congrArg (addIdx (negIdx s)) h
  simpa [← addIdx_assoc] using h'

/-- The cyclic index addition permutation `t ↦ s + t` on `Fin p`. -/
def addIdxEquiv {p : ℕ} (s : Fin p) : Fin p ≃ Fin p where
  toFun := addIdx s
  invFun := addIdx (negIdx s)
  left_inv t := by rw [← addIdx_assoc, negIdx_addIdx, zero_addIdx]
  right_inv t := by rw [← addIdx_assoc, addIdx_negIdx, zero_addIdx]

@[simp, grind =]
lemma addIdxEquiv_apply {p : ℕ} (s t : Fin p) : addIdxEquiv s t = addIdx s t := rfl

@[simp, grind =]
lemma addIdxEquiv_symm_apply {p : ℕ} (s t : Fin p) :
    (addIdxEquiv s).symm t = addIdx (negIdx s) t := rfl

@[simp]
lemma revIdx_revIdx {r : ℕ} (k : Fin r) : revIdx (revIdx k) = k := by
  ext; have hk := k.isLt; simp only [val_revIdx]; omega

lemma revIdx_injective {r : ℕ} : Function.Injective (revIdx (r := r)) :=
  Function.LeftInverse.injective revIdx_revIdx

end IndexOps

end BipartiteClosedWalk

section FintypeEquiv

variable {R C : Type*} {p : ℕ}

/-- Product equivalence identifying `BipartiteClosedWalk R C p` with `(Fin p → R) × (Fin p → C)`.
-/
def bipartiteClosedWalkEquivProd (R C : Type*) (p : ℕ) :
    BipartiteClosedWalk R C p ≃ (Fin p → R) × (Fin p → C) where
  toFun w := (w.row, w.col)
  invFun x := { row := x.1, col := x.2 }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma bipartiteClosedWalkEquivProd_apply (w : BipartiteClosedWalk R C p) :
    bipartiteClosedWalkEquivProd R C p w = (w.row, w.col) := rfl

@[simp, grind =]
lemma bipartiteClosedWalkEquivProd_symm_row (x : (Fin p → R) × (Fin p → C)) :
    ((bipartiteClosedWalkEquivProd R C p).symm x).row = x.1 := rfl

@[simp, grind =]
lemma bipartiteClosedWalkEquivProd_symm_col (x : (Fin p → R) × (Fin p → C)) :
    ((bipartiteClosedWalkEquivProd R C p).symm x).col = x.2 := rfl

end FintypeEquiv

namespace BipartiteClosedWalk

variable {R C R' C' : Type*} {p r : ℕ}

instance instFintypeBipartiteClosedWalk [Fintype R] [Fintype C] (p : ℕ) :
    Fintype (BipartiteClosedWalk R C p) :=
  Fintype.ofEquiv _ (bipartiteClosedWalkEquivProd R C p).symm

section Shift

/-- Cyclic shift of a bipartite closed walk `w` by `s : Fin p` steps. -/
def shift (w : BipartiteClosedWalk R C p) (s : Fin p) : BipartiteClosedWalk R C p where
  row t := w.row (addIdx s t)
  col t := w.col (addIdx s t)

lemma shift_def (w : BipartiteClosedWalk R C p) (s : Fin p) :
    w.shift s = { row := fun t ↦ w.row (addIdx s t), col := fun t ↦ w.col (addIdx s t) } := rfl

@[simp, grind =]
lemma shift_row (w : BipartiteClosedWalk R C p) (s t : Fin p) :
    (w.shift s).row t = w.row (addIdx s t) := rfl

@[simp, grind =]
lemma shift_col (w : BipartiteClosedWalk R C p) (s t : Fin p) :
    (w.shift s).col t = w.col (addIdx s t) := rfl

@[simp, grind =]
lemma shift_evenEdge (w : BipartiteClosedWalk R C p) (s t : Fin p) :
    (w.shift s).evenEdge t = w.evenEdge (addIdx s t) := rfl

lemma shift_oddEdge (w : BipartiteClosedWalk R C p) (s t : Fin p) :
    (w.shift s).oddEdge t = w.oddEdge (addIdx s t) := by
  simp only [oddEdge_apply, shift_row, shift_col, addIdx_nextIdx]

private lemma div_two_add_two_mul_mod {p : ℕ} (k : Fin (2 * p)) (s : Fin p) :
    (k.val + 2 * s.val) % (2 * p) / 2 = (s.val + k.val / 2) % p := by
  rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ zero_lt_two, Nat.add_comm]

@[simp, grind =]
lemma shift_edgeAt (w : BipartiteClosedWalk R C p) (s : Fin p) (k : Fin (2 * p)) :
    (w.shift s).edgeAt k =
      w.edgeAt ⟨(k.val + 2 * s.val) % (2 * p), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
  have hpar : (k.val + 2 * s.val) % (2 * p) % 2 = k.val % 2 := by
    have h2 : 2 ∣ 2 * p := ⟨p, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h2, Nat.add_mul_mod_self_left]
  rw [edgeAt_def, edgeAt_def, hpar]
  by_cases h : k.val % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, shift_evenEdge]
    congr 1; ext; exact (div_two_add_two_mul_mod k s).symm
  · rw [ite_eq_right h, ite_eq_right h, shift_oddEdge]
    congr 1; ext; exact (div_two_add_two_mul_mod k s).symm

@[simp]
lemma shift_zero (w : BipartiteClosedWalk R C p) (hp : 0 < p) : w.shift ⟨0, hp⟩ = w := by
  ext t <;> simp

@[simp]
lemma shift_shift (w : BipartiteClosedWalk R C p) (s₁ s₂ : Fin p) :
    (w.shift s₁).shift s₂ = w.shift (addIdx s₁ s₂) := by
  ext t <;> simp [addIdx_assoc]

lemma shift_negIdx_shift (w : BipartiteClosedWalk R C p) (s : Fin p) :
    (w.shift s).shift (negIdx s) = w := by rw [shift_shift, addIdx_negIdx, shift_zero]

lemma shift_shift_negIdx (w : BipartiteClosedWalk R C p) (s : Fin p) :
    (w.shift (negIdx s)).shift s = w := by rw [shift_shift, negIdx_addIdx, shift_zero]

@[simp]
lemma vertexFinset_shift [DecidableEq R] [DecidableEq C]
    (w : BipartiteClosedWalk R C p) (s : Fin p) :
    (w.shift s).vertexFinset = w.vertexFinset := by
  ext v; simp only [mem_vertexFinset, shift_row, shift_col]
  exact ⟨by rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩],
    by rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;>
      [exact Or.inl ⟨addIdx (negIdx s) t, by rw [← addIdx_assoc, addIdx_negIdx, zero_addIdx]⟩;
       exact Or.inr ⟨addIdx (negIdx s) t, by rw [← addIdx_assoc, addIdx_negIdx, zero_addIdx]⟩]⟩

@[simp]
lemma edgeMult_shift [DecidableEq R] [DecidableEq C]
    (w : BipartiteClosedWalk R C p) (s : Fin p) (e : R × C) :
    (w.shift s).edgeMult e = w.edgeMult e := by
  rw [edgeMult_def, edgeMult_def]
  congr 1
  · refine Finset.card_bij (fun t _ ↦ addIdx s t)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h ↦ addIdx_injective s h) (fun t ht ↦ ?_)
    exact ⟨addIdx (negIdx s) t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [shift_evenEdge, ← addIdx_assoc, addIdx_negIdx, zero_addIdx]
      exact (Finset.mem_filter.mp ht).2⟩, by rw [← addIdx_assoc, addIdx_negIdx, zero_addIdx]⟩
  · refine Finset.card_bij (fun t _ ↦ addIdx s t)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have ht' := (Finset.mem_filter.mp ht).2
        rw [shift_oddEdge] at ht'; exact ht'⟩)
      (fun _ _ _ _ h ↦ addIdx_injective s h) (fun t ht ↦ ?_)
    exact ⟨addIdx (negIdx s) t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have ht' := (Finset.mem_filter.mp ht).2
      rw [shift_oddEdge, ← addIdx_assoc, addIdx_negIdx, zero_addIdx]; exact ht'⟩,
      by rw [← addIdx_assoc, addIdx_negIdx, zero_addIdx]⟩

@[simp]
lemma edgeFinset_shift [DecidableEq R] [DecidableEq C]
    (w : BipartiteClosedWalk R C p) (s : Fin p) :
    (w.shift s).edgeFinset = w.edgeFinset := by ext e; simp [mem_edgeFinset]

end Shift

section Reverse

/-- Reversal of a bipartite closed walk `c` anchored at `c.col 0`. -/
def reverse (c : BipartiteClosedWalk R C r) : BipartiteClosedWalk R C r where
  row k := c.row (revIdx k)
  col k := c.col (negIdx k)

lemma reverse_def (c : BipartiteClosedWalk R C r) :
    c.reverse = { row := fun k ↦ c.row (revIdx k), col := fun k ↦ c.col (negIdx k) } := rfl

@[simp, grind =]
lemma reverse_row (c : BipartiteClosedWalk R C r) (k : Fin r) :
    c.reverse.row k = c.row (revIdx k) := rfl

@[simp, grind =]
lemma reverse_col (c : BipartiteClosedWalk R C r) (k : Fin r) :
    c.reverse.col k = c.col (negIdx k) := rfl

lemma reverse_col_zero (c : BipartiteClosedWalk R C r) (hr : 0 < r) :
    c.reverse.col ⟨0, hr⟩ = c.col ⟨0, hr⟩ := by simp [negIdx]

private lemma negIdx_nextIdx_eq_revIdx {r : ℕ} (k : Fin r) :
    negIdx (nextIdx k) = revIdx k := by
  ext; have hk := k.isLt; simp only [val_negIdx, val_nextIdx, val_revIdx]
  by_cases h : k.val + 1 < r
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
  · have htop : k.val + 1 = r := by omega
    rw [htop, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega

private lemma nextIdx_revIdx_eq_negIdx {r : ℕ} (k : Fin r) :
    nextIdx (revIdx k) = negIdx k := by
  ext; have hk := k.isLt; simp only [val_nextIdx, val_revIdx, val_negIdx]
  by_cases hk0 : k.val = 0
  · simp [hk0, Nat.sub_add_cancel k.pos]
  · rw [show r - 1 - k.val + 1 = r - k.val by omega]

lemma reverse_evenEdge (c : BipartiteClosedWalk R C r) (k : Fin r) :
    c.reverse.evenEdge k = c.oddEdge (revIdx k) := by
  simp only [evenEdge_apply, oddEdge_apply, reverse_row, reverse_col, nextIdx_revIdx_eq_negIdx]

lemma reverse_oddEdge (c : BipartiteClosedWalk R C r) (k : Fin r) :
    c.reverse.oddEdge k = c.evenEdge (revIdx k) := by
  simp only [oddEdge_apply, evenEdge_apply, reverse_row, reverse_col, negIdx_nextIdx_eq_revIdx]

@[simp, grind =]
lemma reverse_edgeAt (c : BipartiteClosedWalk R C r) (k : Fin (2 * r)) :
    c.reverse.edgeAt k = c.edgeAt ⟨2 * r - 1 - k.val, by omega⟩ := by
  have hk := k.isLt
  simp only [edgeAt_def]
  by_cases hpar : k.val % 2 = 0
  · have hpar' : (2 * r - 1 - k.val) % 2 ≠ 0 := by omega
    rw [ite_eq_left hpar, ite_eq_right hpar', reverse_evenEdge]
    congr 1; ext; simp only [val_revIdx]; omega
  · have hpar' : (2 * r - 1 - k.val) % 2 = 0 := by omega
    rw [ite_eq_right hpar, ite_eq_left hpar', reverse_oddEdge]
    congr 1; ext; simp only [val_revIdx]; omega

@[simp]
lemma reverse_reverse (c : BipartiteClosedWalk R C r) : c.reverse.reverse = c := by
  ext k <;> simp

@[simp]
lemma vertexFinset_reverse [DecidableEq R] [DecidableEq C] (c : BipartiteClosedWalk R C r) :
    c.reverse.vertexFinset = c.vertexFinset := by
  ext v; simp only [mem_vertexFinset, reverse_row, reverse_col]
  exact ⟨by rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩],
    by rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
      [exact Or.inl ⟨revIdx k, by simp⟩; exact Or.inr ⟨negIdx k, by simp⟩]⟩

@[simp]
lemma edgeMult_reverse [DecidableEq R] [DecidableEq C]
    (c : BipartiteClosedWalk R C r) (e : R × C) :
    c.reverse.edgeMult e = c.edgeMult e := by
  rw [edgeMult_def, edgeMult_def, add_comm]
  congr 1
  · refine Finset.card_bij (fun k _ ↦ revIdx k) (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        have hk' := (Finset.mem_filter.mp hk).2; rwa [reverse_oddEdge] at hk'⟩)
      (fun _ _ _ _ h ↦ revIdx_injective h) (fun k hk ↦ ⟨revIdx k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [reverse_oddEdge, revIdx_revIdx]; exact (Finset.mem_filter.mp hk).2⟩,
        revIdx_revIdx k⟩)
  · refine Finset.card_bij (fun k _ ↦ revIdx k) (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        have hk' := (Finset.mem_filter.mp hk).2; rwa [reverse_evenEdge] at hk'⟩)
      (fun _ _ _ _ h ↦ revIdx_injective h) (fun k hk ↦ ⟨revIdx k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [reverse_evenEdge, revIdx_revIdx]; exact (Finset.mem_filter.mp hk).2⟩,
        revIdx_revIdx k⟩)

@[simp]
lemma edgeFinset_reverse [DecidableEq R] [DecidableEq C] (c : BipartiteClosedWalk R C r) :
    c.reverse.edgeFinset = c.edgeFinset := by ext e; simp [mem_edgeFinset]

lemma injective_reverse_row_iff (c : BipartiteClosedWalk R C r) :
    Function.Injective c.reverse.row ↔ Function.Injective c.row :=
  ⟨fun h k₁ k₂ hk ↦ revIdx_injective (h (a₁ := revIdx k₁) (a₂ := revIdx k₂) (by simpa using hk)),
   fun h _ _ hk ↦ revIdx_injective (h hk)⟩

lemma injective_reverse_col_iff (c : BipartiteClosedWalk R C r) :
    Function.Injective c.reverse.col ↔ Function.Injective c.col :=
  ⟨fun h k₁ k₂ hk ↦ negIdx_injective (h (a₁ := negIdx k₁) (a₂ := negIdx k₂) (by simpa using hk)),
   fun h _ _ hk ↦ negIdx_injective (h hk)⟩

end Reverse

section Map

/-- Pushforward of a bipartite closed walk along label maps `f : R → R'` and `g : C → C'`. -/
def map (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) :
    BipartiteClosedWalk R' C' p where
  row t := f (w.row t)
  col t := g (w.col t)

lemma map_def (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) :
    w.map f g = { row := fun t ↦ f (w.row t), col := fun t ↦ g (w.col t) } := rfl

@[simp, grind =]
lemma map_row (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) (t : Fin p) :
    (w.map f g).row t = f (w.row t) := rfl

@[simp, grind =]
lemma map_col (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) (t : Fin p) :
    (w.map f g).col t = g (w.col t) := rfl

@[simp, grind =]
lemma map_evenEdge (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) (t : Fin p) :
    (w.map f g).evenEdge t = (f (w.row t), g (w.col t)) := rfl

@[simp, grind =]
lemma map_oddEdge (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) (t : Fin p) :
    (w.map f g).oddEdge t = (f (w.row t), g (w.col (nextIdx t))) := rfl

@[simp, grind =]
lemma map_edgeAt (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) (k : Fin (2 * p)) :
    (w.map f g).edgeAt k = Prod.map f g (w.edgeAt k) := by
  simp only [edgeAt_def]; split_ifs <;> rfl

@[simp]
lemma vertexFinset_map [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) :
    (w.map f g).vertexFinset = w.vertexFinset.image (Sum.map f g) := by
  ext v; simp only [mem_vertexFinset, Finset.mem_image, map_row, map_col]
  exact ⟨by rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;>
      [exact ⟨Sum.inl (w.row t), Or.inl ⟨t, rfl⟩, rfl⟩;
       exact ⟨Sum.inr (w.col t), Or.inr ⟨t, rfl⟩, rfl⟩],
    by rintro ⟨x, ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩ <;> [exact Or.inl ⟨t, rfl⟩; exact Or.inr ⟨t, rfl⟩]⟩

@[simp]
lemma edgeFinset_map [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    (f : R → R') (g : C → C') (w : BipartiteClosedWalk R C p) :
    (w.map f g).edgeFinset = w.edgeFinset.image (Prod.map f g) := by
  ext e; simp only [edgeFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;>
      [exact ⟨w.evenEdge t, Or.inl ⟨t, rfl⟩, rfl⟩; exact ⟨w.oddEdge t, Or.inr ⟨t, rfl⟩, rfl⟩],
    by rintro ⟨e', ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩ <;> [exact Or.inl ⟨t, rfl⟩; exact Or.inr ⟨t, rfl⟩]⟩

lemma edgeMult_map_of_injective [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    {f : R → R'} {g : C → C'} (hf : Function.Injective f) (hg : Function.Injective g)
    (w : BipartiteClosedWalk R C p) (r₀ : R) (c₀ : C) :
    (w.map f g).edgeMult (f r₀, g c₀) = w.edgeMult (r₀, c₀) := by
  rw [edgeMult_def, edgeMult_def]
  congr 1 <;>
  · refine Finset.card_bij (fun t _ ↦ t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ h) (fun t ht ↦ ?_)
    · have h := (Finset.mem_filter.mp ht).2
      simp only [map_evenEdge, map_oddEdge, Prod.mk.injEq] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf h.1, hg h.2]⟩
    · have h := (Finset.mem_filter.mp ht).2
      simp only [evenEdge_apply, oddEdge_apply, Prod.mk.injEq] at h
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h.1, h.2]⟩, rfl⟩

end Map

section DropHead

/-- Contract the initial step `(col 0, row 0)` of a walk of length `2 * (p + 1)` to obtain a walk
of length `2 * p`. -/
def dropHead (w : BipartiteClosedWalk R C (p + 1)) : BipartiteClosedWalk R C p where
  row t := w.row t.succ
  col t := w.col t.succ

lemma dropHead_def (w : BipartiteClosedWalk R C (p + 1)) :
    w.dropHead = { row := fun t ↦ w.row t.succ, col := fun t ↦ w.col t.succ } := rfl

@[simp, grind =]
lemma dropHead_row (w : BipartiteClosedWalk R C (p + 1)) (t : Fin p) :
    w.dropHead.row t = w.row t.succ := rfl

@[simp, grind =]
lemma dropHead_col (w : BipartiteClosedWalk R C (p + 1)) (t : Fin p) :
    w.dropHead.col t = w.col t.succ := rfl

@[simp, grind =]
lemma dropHead_evenEdge (w : BipartiteClosedWalk R C (p + 1)) (t : Fin p) :
    w.dropHead.evenEdge t = w.evenEdge t.succ := rfl

end DropHead

section VertexProjections

/-- The set of row vertices visited by a closed walk `w`. -/
def rowFinset [DecidableEq R] (w : BipartiteClosedWalk R C p) : Finset R :=
  Finset.univ.image w.row

/-- The set of column vertices visited by a closed walk `w`. -/
def colFinset [DecidableEq C] (w : BipartiteClosedWalk R C p) : Finset C :=
  Finset.univ.image w.col

@[simp, grind =]
lemma mem_rowFinset [DecidableEq R] (w : BipartiteClosedWalk R C p) (x : R) :
    x ∈ w.rowFinset ↔ ∃ t : Fin p, w.row t = x := by simp [rowFinset, eq_comm]

@[simp, grind =]
lemma mem_colFinset [DecidableEq C] (w : BipartiteClosedWalk R C p) (y : C) :
    y ∈ w.colFinset ↔ ∃ t : Fin p, w.col t = y := by simp [colFinset, eq_comm]

lemma card_vertexFinset_eq_rowFinset_add_colFinset [DecidableEq R] [DecidableEq C]
    (w : BipartiteClosedWalk R C p) :
    w.vertexFinset.card = w.rowFinset.card + w.colFinset.card := by
  have hv : w.vertexFinset =
      w.rowFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        w.colFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; simp [mem_vertexFinset, mem_rowFinset, mem_colFinset, eq_comm]
  rw [hv, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; rintro v hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨b, _, h⟩; cases h

/-- For any bridge edge `e₀` of `E ⊇ w.edgeFinset`, `w` traverses `e₀` equally many times in the
`C → R` (`evenEdge`) and `R → C` (`oddEdge`) directions. -/
lemma card_filter_evenEdge_eq_oddEdge_of_bridge [DecidableEq R] [DecidableEq C]
    (w : BipartiteClosedWalk R C p) {E : Finset (R × C)} (hE : w.edgeFinset ⊆ E) {e₀ : R × C}
    (hbridge : ¬ (bipartiteEdgeGraph (E.erase e₀)).Reachable (Sum.inl e₀.1) (Sum.inr e₀.2)) :
    (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card =
      (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e₀).card := by
  classical
  let A : R ⊕ C → Prop := fun v ↦ (bipartiteEdgeGraph (E.erase e₀)).Reachable (Sum.inl e₀.1) v
  let g : R ⊕ C → ℤ := fun v ↦ if A v then 1 else 0
  have hcompat : ∀ {u v : R ⊕ C} {e : R × C}, e ∈ E → e ≠ e₀ →
      ((u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)) →
      g u = g v := by
    intro u v e he hne huv
    have hadj : (bipartiteEdgeGraph (E.erase e₀)).Adj u v :=
      ⟨e.1, e.2, Finset.mem_erase.mpr ⟨hne, he⟩, huv⟩
    simp [g, show A u ↔ A v from
      ⟨fun hu ↦ hu.trans hadj.reachable, fun hv ↦ hv.trans hadj.symm.reachable⟩]
  have he₀_inl : g (Sum.inl e₀.1) = 1 := by simp [g, A, Reachable.rfl]
  have he₀_inr : g (Sum.inr e₀.2) = 0 := by simp [g, A, hbridge]
  have heven_diff : ∀ t : Fin p,
      g (Sum.inl (w.row t)) - g (Sum.inr (w.col t)) = if w.evenEdge t = e₀ then 1 else 0 := by
    intro t; by_cases heq : w.evenEdge t = e₀
    · have h1 : w.row t = e₀.1 := congrArg Prod.fst heq
      have h2 : w.col t = e₀.2 := congrArg Prod.snd heq
      rw [ite_eq_left heq, h1, h2, he₀_inl, he₀_inr]; omega
    · have hcg := hcompat (hE (w.evenEdge_mem_edgeFinset t)) heq (Or.inl ⟨rfl, rfl⟩)
      rw [ite_eq_right heq]; exact sub_eq_zero.mpr hcg
  have hodd_diff : ∀ t : Fin p,
      g (Sum.inr (w.col (nextIdx t))) - g (Sum.inl (w.row t)) =
        -(if w.oddEdge t = e₀ then 1 else 0) := by
    intro t; by_cases heq : w.oddEdge t = e₀
    · have h1 : w.row t = e₀.1 := congrArg Prod.fst heq
      have h2 : w.col (nextIdx t) = e₀.2 := congrArg Prod.snd heq
      rw [ite_eq_left heq, h1, h2, he₀_inl, he₀_inr]; omega
    · have hcg := hcompat (hE (w.oddEdge_mem_edgeFinset t)) heq (Or.inr ⟨rfl, rfl⟩)
      rw [ite_eq_right heq, neg_zero]; exact sub_eq_zero.mpr hcg
  have htele : ∑ t : Fin p,
      ((g (Sum.inl (w.row t)) - g (Sum.inr (w.col t))) +
        (g (Sum.inr (w.col (nextIdx t))) - g (Sum.inl (w.row t)))) = 0 := by
    simp_rw [show ∀ t : Fin p, (g (Sum.inl (w.row t)) - g (Sum.inr (w.col t))) +
        (g (Sum.inr (w.col (nextIdx t))) - g (Sum.inl (w.row t))) =
        g (Sum.inr (w.col (nextIdx t))) - g (Sum.inr (w.col t)) from fun t ↦ by omega,
      Finset.sum_sub_distrib]
    have hshift := Equiv.sum_comp (nextIdxEquiv p) (fun t ↦ g (Sum.inr (w.col t)))
    simp only [nextIdxEquiv_apply] at hshift; rw [hshift, sub_self]
  simp_rw [heven_diff, hodd_diff, Finset.sum_add_distrib, Finset.sum_neg_distrib] at htele
  have hcast : ∀ (P : Fin p → Prop) [DecidablePred P],
      (∑ t : Fin p, if P t then (1 : ℤ) else 0) = ((Finset.univ.filter P).card : ℤ) := by
    intro P _; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
  rw [hcast, hcast] at htele; omega

end VertexProjections

end BipartiteClosedWalk

end ProbabilityTheory
