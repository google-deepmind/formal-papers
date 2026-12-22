module

public import PaperLib.Combinatorics.SignedMatroid.MatroidLemmas
public import PaperLib.Combinatorics.SignedMatroid.SignedSet

import PaperLib.Combinatorics.Matroid.Flat

/-!
# Matroid Orientations, Orthogonal Dual Signatures, Minty's Colored Lemma, and Minors

This module formalizes circuit-elimination orientations (`Matroid.Orientation`) of matroids in the
sense of Bland–Las Vergnas and Hochstättler–Kaspar, establishes uniqueness and existence of the
orthogonal cocircuit signature `O.cocircuits` for finitary matroids, proves Minty's colored
painting lemma and the finite Farkas lemma, derives the converse constructor
`Matroid.Orientation.ofOrthogonalSignatures` and duality `Matroid.Orientation.dual`, and defines
oriented deletion, contraction, and restriction minors.

## Main declarations

- `Matroid.SatisfiesCircuitElimination`, `Matroid.Orientation`, `Matroid.Orientation.reorient`:
  signed circuit elimination and circuit-signature orientations of `M : Matroid α`, together with
  reorientation invariance.
- `Matroid.eq_or_eq_neg_of_forall_orthogonal_isSignature`, `Matroid.signature_cocircuits_unique`,
  `Matroid.Orientation.cocircuits`, `Matroid.Orientation.isSignature_cocircuits`:
  uniqueness and finitary existence of the orthogonal cocircuit signature `O.cocircuits`.
- `Matroid.exists_isCircuit_or_isCocircuit_colored_of_orthogonal`,
  `Matroid.not_exists_isCircuit_and_isCocircuit_colored_of_orthogonal`,
  `Matroid.satisfiesCircuitElimination_of_orthogonal`,
  `Matroid.Orientation.ofOrthogonalSignatures`, `Matroid.Orientation.dual`:
  Minty's colored painting lemma for orthogonal signatures, the converse orientation constructor,
  and dual orientations.
- `Matroid.Orientation.not_exists_isPositive_circuit_and_cocircuit`,
  `Matroid.Orientation.exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite`,
  `Matroid.Orientation.exists_isPositive_circuit_xor_cocircuit_of_finite`:
  exclusivity and the finite oriented-matroid Farkas lemma.
- `Matroid.Orientation.delete`, `Matroid.Orientation.contract`, `Matroid.Orientation.restrict`:
  oriented minors under deletion, contraction, and restriction with exact circuit and cocircuit
  characterizations.
- `Matroid.Orientation.freeOn`, `Matroid.unifTwoThreeOrientation`:
  concrete orientation and Farkas witnesses on `freeOn` and `unif 2 3`.

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Signed Circuit Elimination and `Matroid.Orientation` -/

section Elimination

variable {α : Type*} {𝒪 : Set (SignedSet α)} {T : Set α}

/-- A collection `𝒪` of signed sets satisfies *signed circuit elimination* if whenever `C₀, C₁ ∈ 𝒪`
are neither equal nor opposite and `e ∈ C₀.pos ∩ C₁.neg`, there exists `C ∈ 𝒪` with
`C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e}` and `C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e}`. -/
def SatisfiesCircuitElimination (𝒪 : Set (SignedSet α)) : Prop :=
  ∀ ⦃C₀ C₁ : SignedSet α⦄, C₀ ∈ 𝒪 → C₁ ∈ 𝒪 → C₁ ≠ C₀ → C₁ ≠ -C₀ →
    ∀ ⦃e : α⦄, e ∈ C₀.pos ∩ C₁.neg →
      ∃ C ∈ 𝒪, C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e} ∧ C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e}

/-- Unfolding equation for `Matroid.SatisfiesCircuitElimination`. -/
theorem satisfiesCircuitElimination_def (𝒪 : Set (SignedSet α)) :
    SatisfiesCircuitElimination 𝒪 ↔
      ∀ ⦃C₀ C₁ : SignedSet α⦄, C₀ ∈ 𝒪 → C₁ ∈ 𝒪 → C₁ ≠ C₀ → C₁ ≠ -C₀ →
        ∀ ⦃e : α⦄, e ∈ C₀.pos ∩ C₁.neg →
          ∃ C ∈ 𝒪, C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e} ∧ C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e} :=
  Iff.rfl

@[grind =]
theorem satisfiesCircuitElimination_iff :
    SatisfiesCircuitElimination 𝒪 ↔
      ∀ ⦃C₀ C₁ : SignedSet α⦄, C₀ ∈ 𝒪 → C₁ ∈ 𝒪 → C₁ ≠ C₀ → C₁ ≠ -C₀ →
        ∀ ⦃e : α⦄, e ∈ C₀.pos ∩ C₁.neg →
          ∃ C ∈ 𝒪, C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e} ∧ C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e} :=
  Iff.rfl

private lemma supp_subset_of_elim {C C₀ C₁ : SignedSet α} {e : α}
    (hp : C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e}) (hn : C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e}) :
    C.supp ⊆ (C₀.supp ∪ C₁.supp) \ {e} := fun _ hx ↦
  hx.elim
    (fun h ↦ ⟨(hp h).1.imp (fun h0 ↦ C₀.pos_subset_supp h0) (fun h1 ↦ C₁.pos_subset_supp h1),
      (hp h).2⟩)
    (fun h ↦ ⟨(hn h).1.imp (fun h0 ↦ C₀.neg_subset_supp h0) (fun h1 ↦ C₁.neg_subset_supp h1),
      (hn h).2⟩)

private lemma reorient_elim_subsets {C C₀ C₁ : SignedSet α} {T : Set α} {e : α}
    (hpos : C.pos ⊆ (C₀.pos ∪ C₁.pos) \ {e}) (hneg : C.neg ⊆ (C₀.neg ∪ C₁.neg) \ {e}) :
    (C.reorient T).pos ⊆ ((C₀.reorient T).pos ∪ (C₁.reorient T).pos) \ {e} ∧
      (C.reorient T).neg ⊆ ((C₀.reorient T).neg ∪ (C₁.reorient T).neg) \ {e} := by
  refine ⟨?_, ?_⟩
  · rintro x (⟨hxpos, hxT⟩ | ⟨hxneg, hxT⟩)
    · exact ⟨(hpos hxpos).1.imp (fun h ↦ Or.inl ⟨h, hxT⟩) (fun h ↦ Or.inl ⟨h, hxT⟩), (hpos hxpos).2⟩
    · exact ⟨(hneg hxneg).1.imp (fun h ↦ Or.inr ⟨h, hxT⟩) (fun h ↦ Or.inr ⟨h, hxT⟩), (hneg hxneg).2⟩
  · rintro x (⟨hxneg, hxT⟩ | ⟨hxpos, hxT⟩)
    · exact ⟨(hneg hxneg).1.imp (fun h ↦ Or.inl ⟨h, hxT⟩) (fun h ↦ Or.inl ⟨h, hxT⟩), (hneg hxneg).2⟩
    · exact ⟨(hpos hxpos).1.imp (fun h ↦ Or.inr ⟨h, hxT⟩) (fun h ↦ Or.inr ⟨h, hxT⟩), (hpos hxpos).2⟩

/-- Reorientation along `T` preserves signed circuit elimination. -/
theorem SatisfiesCircuitElimination.reorient (h𝒪 : SatisfiesCircuitElimination 𝒪) (T : Set α) :
    SatisfiesCircuitElimination ((fun X ↦ X.reorient T) '' 𝒪) := by
  rintro _ _ ⟨C₀, hC₀, rfl⟩ ⟨C₁, hC₁, rfl⟩ hne hneg e ⟨he0, he1⟩
  dsimp only at hne hneg he0 he1 ⊢
  have hne' : C₁ ≠ C₀ := fun h ↦ hne (congrArg (fun X ↦ X.reorient T) h)
  have hneg' : C₁ ≠ -C₀ := fun h ↦ hneg (by rw [h, SignedSet.reorient_neg])
  rcases he0 with ⟨he0p, heT⟩ | ⟨he0n, heT⟩
  · obtain ⟨C, hC, hpos, hnegC⟩ :=
      h𝒪 hC₀ hC₁ hne' hneg' ⟨he0p, he1.elim And.left fun h ↦ (heT h.2).elim⟩
    exact ⟨C.reorient T, ⟨C, hC, rfl⟩, reorient_elim_subsets hpos hnegC⟩
  · obtain ⟨C, hC, hpos, hnegC⟩ :=
      h𝒪 hC₁ hC₀ hne'.symm (fun h ↦ hneg' (by rw [h, neg_neg]))
        ⟨he1.elim (fun h ↦ (h.2 heT).elim) And.left, he0n⟩
    rw [union_comm C₁.pos C₀.pos] at hpos; rw [union_comm C₁.neg C₀.neg] at hnegC
    exact ⟨C.reorient T, ⟨C, hC, rfl⟩, reorient_elim_subsets hpos hnegC⟩

/-- Reorientation along `T` preserves `SatisfiesCircuitElimination` in both directions. -/
@[simp]
theorem satisfiesCircuitElimination_reorient_iff :
    SatisfiesCircuitElimination ((fun X ↦ X.reorient T) '' 𝒪) ↔
      SatisfiesCircuitElimination 𝒪 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reorient T⟩
  have himg : (fun X : SignedSet α ↦ X.reorient T) '' ((fun X ↦ X.reorient T) '' 𝒪) = 𝒪 := by
    rw [← image_comp]
    have hcomp : (fun X : SignedSet α ↦ (X.reorient T).reorient T) = id :=
      funext fun X ↦ SignedSet.reorient_reorient X T
    change (fun X : SignedSet α ↦ (X.reorient T).reorient T) '' 𝒪 = 𝒪
    rw [hcomp, image_id]
  simpa only [himg] using h.reorient T

end Elimination

/-- A circuit-signature orientation of a matroid `M : Matroid α`: a signature `circuits` of the
circuits of `M` satisfying the Bland–Las Vergnas signed circuit-elimination axiom. -/
@[ext]
structure Orientation {α : Type*} (M : Matroid α) where
  /-- The signed circuits of the orientation. -/
  circuits : Set (SignedSet α)
  /-- `circuits` is a signature of `{C | M.IsCircuit C}`. -/
  isSignature_circuits : SignedSet.IsSignature {C | M.IsCircuit C} circuits
  /-- `circuits` satisfies signed circuit elimination. -/
  circuit_elim : SatisfiesCircuitElimination circuits

namespace Orientation

section Basic

variable {α : Type*} {M : Matroid α} (O : M.Orientation) {C C₀ C₁ : SignedSet α} {S T : Set α}

/-- Every signed circuit in `O.circuits` has support equal to a circuit of `M`. -/
theorem isCircuit_of_mem (hC : C ∈ O.circuits) : M.IsCircuit C.supp :=
  O.isSignature_circuits.supp_mem hC

/-- Every signature `O.circuits` is closed under negation. -/
theorem neg_mem (hC : C ∈ O.circuits) : -C ∈ O.circuits :=
  O.isSignature_circuits.neg_mem hC

/-- Every circuit `S` of `M` is the support of a signed circuit in `O.circuits`. -/
theorem exists_mem_circuits (hS : M.IsCircuit S) : ∃ C ∈ O.circuits, C.supp = S :=
  O.isSignature_circuits.exists_mem_supp_eq hS

/-- Any two signed circuits in `O.circuits` with the same support are equal or opposite. -/
theorem eq_or_eq_neg_of_supp_eq (hC₀ : C₀ ∈ O.circuits) (hC₁ : C₁ ∈ O.circuits)
    (hsupp : C₀.supp = C₁.supp) : C₁ = C₀ ∨ C₁ = -C₀ :=
  O.isSignature_circuits.eq_or_eq_neg_of_supp_eq hC₀ hC₁ hsupp

/-- No signed circuit in `O.circuits` equals its own negation. -/
theorem ne_neg (hC : C ∈ O.circuits) : C ≠ -C :=
  O.isSignature_circuits.ne_neg hC

/-- Reorienting an orientation `O` along `T` reverses signs on `T` and preserves signs outside
`T`. -/
def reorient (O : M.Orientation) (T : Set α) : M.Orientation where
  circuits := (fun X ↦ X.reorient T) '' O.circuits
  isSignature_circuits := O.isSignature_circuits.reorient T
  circuit_elim := O.circuit_elim.reorient T

@[simp]
theorem reorient_circuits (O : M.Orientation) (T : Set α) :
    (O.reorient T).circuits = (fun X ↦ X.reorient T) '' O.circuits := rfl

/-- Membership in `(O.reorient T).circuits` is membership of `C.reorient T` in `O.circuits`. -/
theorem mem_reorient_circuits_iff {O : M.Orientation} {T : Set α} {C : SignedSet α} :
    C ∈ (O.reorient T).circuits ↔ C.reorient T ∈ O.circuits :=
  ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (SignedSet.reorient_reorient X T).symm ▸ hX,
    fun h ↦ ⟨C.reorient T, h, SignedSet.reorient_reorient C T⟩⟩

@[simp]
theorem reorient_reorient (O : M.Orientation) (T : Set α) : (O.reorient T).reorient T = O := by
  ext C; simp

@[simp]
theorem reorient_empty (O : M.Orientation) : O.reorient ∅ = O := by
  ext C; simp

end Basic

end Orientation

/-! ### 2. Uniqueness and Existence of Orthogonal Cocircuit Signatures -/

section CocircuitSignature

variable {α : Type*} {M : Matroid α}

private lemma exists_mem_isSignature_supp_eq_pos {ℱ : Set (Set α)} {𝒪 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature ℱ 𝒪) {F : Set α} (hF : F ∈ ℱ) {e : α} (heF : e ∈ F) :
    ∃ X ∈ 𝒪, X.supp = F ∧ e ∈ X.pos := by
  obtain ⟨X, hX, hXsupp⟩ := h𝒪.exists_mem_supp_eq hF
  rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hXsupp ▸ heF) with hp | hn
  · exact ⟨X, hX, hXsupp, SignedSet.apply_eq_one_iff.mp hp⟩
  · exact ⟨-X, h𝒪.neg_mem hX, by simpa using hXsupp, SignedSet.apply_eq_one_iff.mp (by simp [hn])⟩

private lemma exists_mem_isSignature_supp_eq_neg {ℱ : Set (Set α)} {𝒪 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature ℱ 𝒪) {F : Set α} (hF : F ∈ ℱ) {e : α} (heF : e ∈ F) :
    ∃ X ∈ 𝒪, X.supp = F ∧ e ∈ X.neg := by
  obtain ⟨X, hX, hXsupp, heXp⟩ := exists_mem_isSignature_supp_eq_pos h𝒪 hF heF
  exact ⟨-X, h𝒪.neg_mem hX, by simpa using hXsupp, heXp⟩

private lemma eq_of_forall_orthogonal_of_apply_eq {𝒪 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪) {D : Set α} (hD : M.IsCocircuit D)
    {D₁ D₂ : SignedSet α} (hD₁_supp : D₁.supp = D) (hD₂_supp : D₂.supp = D)
    (hD₁ : ∀ C ∈ 𝒪, C.Orthogonal D₁) (hD₂ : ∀ C ∈ 𝒪, C.Orthogonal D₂)
    {e : α} (heD : e ∈ D) (heEq : D₁ e = D₂ e) : D₂ = D₁ := by
  apply SignedSet.ext_apply; intro f
  by_cases hfD : f ∈ D
  · obtain rfl | hne := eq_or_ne f e
    · exact heEq.symm
    · obtain ⟨C₀, hC₀, hinter⟩ := hD.exists_isCircuit_inter_eq_pair heD hfD hne.symm
      obtain ⟨C, hC, hCsupp⟩ := h𝒪.exists_mem_supp_eq hC₀
      have h1 := (SignedSet.orthogonal_pair_iff (by rwa [hCsupp, hD₁_supp])).mp (hD₁ C hC)
      have h2 := (SignedSet.orthogonal_pair_iff (by rwa [hCsupp, hD₂_supp])).mp (hD₂ C hC)
      have hmul : C f * D₂ f = C f * D₁ f := neg_inj.mp (by rw [← h2, ← h1, heEq])
      have hfC : f ∈ C.supp :=
        hCsupp ▸ (hinter.symm.subset (mem_insert_of_mem e (mem_singleton f))).1
      rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp hfC with hCf | hCf <;>
        exact mul_left_cancel₀ (by simp [hCf]) hmul
  · rw [SignedSet.apply_of_notMem_supp (X := D₂) (hD₂_supp.symm ▸ hfD),
      SignedSet.apply_of_notMem_supp (X := D₁) (hD₁_supp.symm ▸ hfD)]

/-- **Uniqueness of Orthogonal Cocircuit Signing**: for any matroid `M` and any signature `𝒪` of
its circuits, any two signings `D₁, D₂` of a cocircuit `D` that are orthogonal to every `C ∈ 𝒪`
satisfy `D₂ = D₁ ∨ D₂ = -D₁`. -/
theorem eq_or_eq_neg_of_forall_orthogonal_isSignature {𝒪 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪) {D : Set α} (hD : M.IsCocircuit D)
    {D₁ D₂ : SignedSet α} (hD₁_supp : D₁.supp = D) (hD₂_supp : D₂.supp = D)
    (hD₁ : ∀ C ∈ 𝒪, C.Orthogonal D₁) (hD₂ : ∀ C ∈ 𝒪, C.Orthogonal D₂) :
    D₂ = D₁ ∨ D₂ = -D₁ := by
  obtain ⟨e, heD⟩ := hD.nonempty
  rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hD₁_supp ▸ heD) with h1 | h1 <;>
    rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp (hD₂_supp ▸ heD) with h2 | h2
  · exact Or.inl (eq_of_forall_orthogonal_of_apply_eq h𝒪 hD hD₁_supp hD₂_supp hD₁ hD₂ heD
      (h1.trans h2.symm))
  · exact Or.inr (neg_eq_iff_eq_neg.mp (eq_of_forall_orthogonal_of_apply_eq h𝒪 hD hD₁_supp
      (by simp [hD₂_supp]) hD₁ (fun C hC ↦ (hD₂ C hC).neg_right) heD (by simp [h1, h2])))
  · exact Or.inr (neg_eq_iff_eq_neg.mp (eq_of_forall_orthogonal_of_apply_eq h𝒪 hD hD₁_supp
      (by simp [hD₂_supp]) hD₁ (fun C hC ↦ (hD₂ C hC).neg_right) heD (by simp [h1, h2])))
  · exact Or.inl (eq_of_forall_orthogonal_of_apply_eq h𝒪 hD hD₁_supp hD₂_supp hD₁ hD₂ heD
      (h1.trans h2.symm))

/-- **Uniqueness of Orthogonal Cocircuit Signature**: if `𝒪` is a signature of the circuits of `M`
and `𝒟` is a signature of the cocircuits of `M` pairwise orthogonal to `𝒪`, then `𝒟` consists
precisely of those signed cocircuits orthogonal to every member of `𝒪`. -/
theorem signature_cocircuits_unique {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) :
    𝒟 = {D : SignedSet α | M.IsCocircuit D.supp ∧ ∀ C ∈ 𝒪, C.Orthogonal D} := by
  ext D; simp only [mem_ofPred_eq]
  refine ⟨fun hD ↦ ⟨h𝒟.supp_mem hD, fun C hC ↦ horth C hC D hD⟩, fun ⟨hDsupp, hDorth⟩ ↦ ?_⟩
  obtain ⟨D₁, hD₁, hD₁supp⟩ := h𝒟.exists_mem_supp_eq hDsupp
  exact (eq_or_eq_neg_of_forall_orthogonal_isSignature h𝒪 hDsupp hD₁supp rfl
    (fun C hC ↦ horth C hC D₁ hD₁) hDorth).elim (· ▸ hD₁) (· ▸ h𝒟.neg_mem hD₁)

private lemma elim_opp_circuits {O : M.Orientation} {C₁ C₂ : SignedSet α} {f : α}
    (hC₁ : C₁ ∈ O.circuits) (hC₂ : C₂ ∈ O.circuits) (hneg : C₂ ≠ -C₁)
    (hf₁ : f ∈ C₁.supp) (hf₂ : f ∈ C₂.supp) (hfne : C₁ f ≠ C₂ f) :
    ∃ C ∈ O.circuits, C.pos ⊆ (C₁.pos ∪ C₂.pos) \ {f} ∧ C.neg ⊆ (C₁.neg ∪ C₂.neg) \ {f} := by
  have hne : C₂ ≠ C₁ := fun h ↦ hfne (by rw [h])
  rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp hf₁ with h1 | h1 <;>
    rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp hf₂ with h2 | h2
  · exact (hfne (h1.trans h2.symm)).elim
  · exact O.circuit_elim hC₁ hC₂ hne hneg
      ⟨SignedSet.apply_eq_one_iff.mp h1, SignedSet.apply_eq_neg_one_iff.mp h2⟩
  · obtain ⟨C, hC, hp, hn⟩ := O.circuit_elim hC₂ hC₁ hne.symm (fun h ↦ hneg (by rw [h, neg_neg]))
      ⟨SignedSet.apply_eq_one_iff.mp h2, SignedSet.apply_eq_neg_one_iff.mp h1⟩
    rw [union_comm C₂.pos C₁.pos] at hp; rw [union_comm C₂.neg C₁.neg] at hn
    exact ⟨C, hC, hp, hn⟩
  · exact (hfne (h1.trans h2.symm)).elim

private lemma insert_indep_of_subset_compl_isCocircuit {K I : Set α} {e : α}
    (hK : M.IsCocircuit K) (hIH : I ⊆ M.E \ K) (hI : M.Indep I) (heK : e ∈ K) :
    M.Indep (insert e I) := by
  obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hK
  exact (hI.insert_indep_iff_of_notMem fun h ↦ (hIH h).2 heK).mpr ⟨hKE heK, fun h ↦
    ((M.closure_subset_closure hIH).trans_eq hH.isFlat.closure h).2 heK⟩

private lemma fundCircuit_inter_isCocircuit_eq_pair {K J : Set α} {e₀ f : α}
    (hK : M.IsCocircuit K) (hF_circ : M.IsCircuit (M.fundCircuit f J)) (hJK : J ∩ K = {e₀})
    (he₀K : e₀ ∈ K) (hfK : f ∈ K) : M.fundCircuit f J ∩ K = {e₀, f} := by
  refine Subset.antisymm (fun x ⟨hxF, hxK⟩ ↦ ?_)
    (pair_subset ⟨?_, he₀K⟩ ⟨M.mem_fundCircuit f J, hfK⟩)
  · rcases M.fundCircuit_subset_insert f J hxF with rfl | hxJ
    · exact mem_insert_of_mem _ (mem_singleton _)
    · have hmem : x ∈ ({e₀} : Set α) := hJK ▸ ⟨hxJ, hxK⟩
      rw [mem_singleton_iff.mp hmem]; exact mem_insert _ _
  · by_contra he₀F
    refine hF_circ.inter_isCocircuit_ne_singleton hK (Subset.antisymm (fun x ⟨hxF, hxK⟩ ↦ ?_)
      (singleton_subset_iff.mpr ⟨M.mem_fundCircuit f J, hfK⟩))
    rw [mem_singleton_iff]
    rcases M.fundCircuit_subset_insert f J hxF with rfl | hxJ
    · rfl
    · have hmem : x ∈ ({e₀} : Set α) := hJK ▸ ⟨hxJ, hxK⟩
      exact (he₀F (mem_singleton_iff.mp hmem ▸ hxF)).elim

private lemma stepA_adjacent_indep_sign_eq {O : M.Orientation} {K I I' : Set α} {e₀ f y : α}
    (hK : M.IsCocircuit K) (he₀K : e₀ ∈ K) (hfK : f ∈ K)
    (hIH : I ⊆ M.E \ K) (hI : M.Indep I) (hyH : y ∈ M.E \ K) (hyI : y ∉ I)
    (hI'sub : I' ⊆ insert y I) {C₁ C₂ : SignedSet α} (hC₁ : C₁ ∈ O.circuits)
    (hC₂ : C₂ ∈ O.circuits) (hC₁sub : C₁.supp ⊆ {e₀, f} ∪ I)
    (hC₂sub : C₂.supp ⊆ {e₀, f} ∪ I') (he₀₁ : e₀ ∈ C₁.neg) (he₀₂ : e₀ ∈ C₂.neg)
    (hf₁ : f ∈ C₁.supp) (hf₂ : f ∈ C₂.supp) : C₁ f = C₂ f := by
  by_contra hfne
  have hins_ind : M.Indep (insert e₀ I) := insert_indep_of_subset_compl_isCocircuit hK hIH hI he₀K
  have hneg₁₂ : C₂ ≠ -C₁ := fun h ↦ by
    have hv := congr_arg (fun Z : SignedSet α ↦ Z e₀) h
    rw [SignedSet.apply_neg, SignedSet.apply_of_mem_neg he₀₂, SignedSet.apply_of_mem_neg he₀₁] at hv
    omega
  obtain ⟨C₃, hC₃, hC₃p, hC₃n⟩ := elim_opp_circuits hC₁ hC₂ hneg₁₂ hf₁ hf₂ hfne
  have hC₃_circ : M.IsCircuit C₃.supp := O.isCircuit_of_mem hC₃
  have hC₃sub : C₃.supp ⊆ insert e₀ (insert y I) := fun x hx ↦ by
    obtain ⟨hx1 | hx2, hxf⟩ := supp_subset_of_elim hC₃p hC₃n hx
    · rcases hC₁sub hx1 with (rfl | rfl) | hxI
      · exact mem_insert _ _
      · exact (hxf rfl).elim
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ hxI)
    · rcases hC₂sub hx2 with (rfl | rfl) | hxI'
      · exact mem_insert _ _
      · exact (hxf rfl).elim
      · exact mem_insert_of_mem _ (hI'sub hxI')
  have he₀C₃ : e₀ ∉ C₃.supp := fun he₀ ↦ hC₃_circ.inter_isCocircuit_ne_singleton hK
    (Subset.antisymm (fun x ⟨hxC₃, hxK⟩ ↦ mem_singleton_iff.mpr <| by
      rcases hC₃sub hxC₃ with rfl | rfl | hxI
      · rfl
      · exact (hyH.2 hxK).elim
      · exact ((hIH hxI).2 hxK).elim) (singleton_subset_iff.mpr ⟨he₀, he₀K⟩))
  have hC₃_ins : C₃.supp ⊆ insert y I := fun x hx ↦ (hC₃sub hx).resolve_left fun h ↦ he₀C₃ (h ▸ hx)
  have hyC₃ : y ∈ C₃.supp := by
    by_contra hynot
    exact hC₃_circ.not_indep (hI.subset fun x hx ↦ (hC₃_ins hx).resolve_left fun h ↦ hynot (h ▸ hx))
  have hyC₁ : y ∉ C₁.supp := fun hy1 ↦ by
    rcases hC₁sub hy1 with (rfl | rfl) | hy1I
    · exact hyH.2 he₀K
    · exact hyH.2 hfK
    · exact hyI hy1I
  have hy_eq : C₃ y = C₂ y := by
    rcases hyC₃ with hyp | hyn
    · rw [SignedSet.apply_of_mem_pos hyp,
        SignedSet.apply_of_mem_pos (((hC₃p hyp).1).resolve_left fun h ↦
          hyC₁ (C₁.pos_subset_supp h))]
    · rw [SignedSet.apply_of_mem_neg hyn,
        SignedSet.apply_of_mem_neg (((hC₃n hyn).1).resolve_left fun h ↦
          hyC₁ (C₁.neg_subset_supp h))]
  have hyC₂ : y ∈ C₂.supp := SignedSet.apply_ne_zero_iff.mp
    (hy_eq ▸ SignedSet.apply_ne_zero_iff.mpr hyC₃)
  have he₀_negC₃ : e₀ ∉ (-C₃).supp := by simpa using he₀C₃
  have hf_negC₃ : f ∉ (-C₃).supp := fun hf3 ↦ by
    rw [SignedSet.supp_neg] at hf3
    exact (hC₃_ins hf3).elim (fun h ↦ hyH.2 (h ▸ hfK)) (fun h ↦ (hIH h).2 hfK)
  have hneg_neg32 : (-C₃) ≠ -C₂ := fun h ↦
    he₀_negC₃ (h ▸ (SignedSet.supp_neg C₂).symm ▸ C₂.neg_subset_supp he₀₂)
  have hyne : C₂ y ≠ (-C₃) y := by
    rw [SignedSet.apply_neg, ← hy_eq]
    rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp hyC₃ with h | h <;> omega
  obtain ⟨C₄, hC₄, hC₄p, hC₄n⟩ :=
    elim_opp_circuits hC₂ (O.neg_mem hC₃) hneg_neg32 hyC₂ (by simpa using hyC₃) hyne
  have hC₄sub : C₄.supp ⊆ insert f (insert e₀ I) := fun x hx ↦ by
    obtain ⟨hx2 | hx3, hxy⟩ := supp_subset_of_elim hC₄p hC₄n hx
    · rcases hC₂sub hx2 with (rfl | rfl) | hxI'
      · exact mem_insert_of_mem _ (mem_insert _ _)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ ((hI'sub hxI').resolve_left hxy))
    · rw [SignedSet.supp_neg] at hx3
      exact mem_insert_of_mem _ (mem_insert_of_mem _ ((hC₃_ins hx3).resolve_left hxy))
  have hC₁sub' : C₁.supp ⊆ insert f (insert e₀ I) := fun x hx ↦ by
    rcases hC₁sub hx with (rfl | rfl) | hxI
    · exact mem_insert_of_mem _ (mem_insert _ _)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ hxI)
  have hsupp_eq : C₁.supp = C₄.supp :=
    (O.isCircuit_of_mem hC₁).eq_fundCircuit_of_subset hins_ind hC₁sub' |>.trans
      ((O.isCircuit_of_mem hC₄).eq_fundCircuit_of_subset hins_ind hC₄sub).symm
  have he₀C₄_neg : e₀ ∈ C₄.neg := (hsupp_eq ▸ C₁.neg_subset_supp he₀₁).resolve_left fun he₀p ↦
    ((hC₄p he₀p).1).elim (C₂.notMem_pos_of_mem_neg he₀₂)
      (fun h ↦ he₀_negC₃ ((-C₃).pos_subset_supp h))
  have hC₄_eq_C₁ : C₄ = C₁ := (O.eq_or_eq_neg_of_supp_eq hC₁ hC₄ hsupp_eq).resolve_right fun h ↦ by
    have hv := congr_arg (fun Z : SignedSet α ↦ Z e₀) h
    rw [SignedSet.apply_neg, SignedSet.apply_of_mem_neg he₀C₄_neg,
      SignedSet.apply_of_mem_neg he₀₁] at hv
    omega
  subst hC₄_eq_C₁
  rcases hf₁ with hfp | hfn
  · exact ((hC₄p hfp).1).elim (fun h ↦ hfne (by rw [SignedSet.apply_of_mem_pos hfp,
      SignedSet.apply_of_mem_pos h])) (fun h ↦ hf_negC₃ ((-C₃).pos_subset_supp h))
  · exact ((hC₄n hfn).1).elim (fun h ↦ hfne (by rw [SignedSet.apply_of_mem_neg hfn,
      SignedSet.apply_of_mem_neg h])) (fun h ↦ hf_negC₃ ((-C₃).neg_subset_supp h))

private lemma stepB_ind {O : M.Orientation} {K X : Set α} {e₀ f : α}
    (hK : M.IsCocircuit K) (he₀K : e₀ ∈ K) (hfK : f ∈ K) (hf_ne : f ≠ e₀)
    (hXfin : X.Finite) (hXH : X ⊆ M.E \ K) (hf_cl_X : f ∈ M.closure (insert e₀ X)) :
    ∀ n : ℕ, ∀ I I' : Set α, M.IsBasis I X → M.IsBasis I' X → (I \ I').ncard = n →
      ∀ C C' : SignedSet α, C ∈ O.circuits → C' ∈ O.circuits → C.supp ⊆ {e₀, f} ∪ I →
      C'.supp ⊆ {e₀, f} ∪ I' → e₀ ∈ C.neg → e₀ ∈ C'.neg → f ∈ C.supp → f ∈ C'.supp →
      C f = C' f := by
  have hXE : X ⊆ M.E := hXH.trans sdiff_subset
  intro n
  induction n with
  | zero =>
    intro I I' hI hI' hcard C C' hC hC' hCsub hC'sub heC heC' _ _
    have hII' : I = I' := hI.eq_of_subset_indep hI'.indep
      (sdiff_eq_empty.mp ((ncard_eq_zero (hXfin.subset hI.subset).sdiff).mp hcard)) hI'.subset
    subst hII'
    have hins := insert_indep_of_subset_compl_isCocircuit hK (hI.subset.trans hXH) hI.indep he₀K
    have mk_sub (Z : SignedSet α) (hZ : Z.supp ⊆ {e₀, f} ∪ I) : Z.supp ⊆ insert f (insert e₀ I) :=
      fun x hx ↦ by
        rcases hZ hx with (rfl | rfl) | h
        · exact mem_insert_of_mem _ (mem_insert _ _)
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_insert_of_mem _ h)
    have hsupp_eq := (O.isCircuit_of_mem hC).eq_fundCircuit_of_subset hins (mk_sub C hCsub) |>.trans
      ((O.isCircuit_of_mem hC').eq_fundCircuit_of_subset hins (mk_sub C' hC'sub)).symm
    refine (O.eq_or_eq_neg_of_supp_eq hC hC' hsupp_eq).elim (fun h ↦ by rw [h]) fun h ↦ ?_
    have hv := congr_arg (fun Z : SignedSet α ↦ Z e₀) h
    rw [SignedSet.apply_neg, SignedSet.apply_of_mem_neg heC', SignedSet.apply_of_mem_neg heC] at hv
    omega
  | succ n ih =>
    intro I I' hI hI' hcard C C' hC hC' hCsub hC'sub heC heC' hfC hfC'
    have hIfin : I.Finite := hXfin.subset hI.subset
    obtain ⟨x, hxI, hxI'⟩ := (ncard_pos hIfin.sdiff).mp (by rw [hcard]; exact Nat.succ_pos n)
    obtain ⟨y, hy, hI''_base⟩ := hI.isBase_restrict.exchange hI'.isBase_restrict ⟨hxI, hxI'⟩
    have hI'' : M.IsBasis (insert y (I \ {x})) X := (isBase_restrict_iff hXE).mp hI''_base
    let I'' := insert y (I \ {x})
    have hI''H : I'' ⊆ M.E \ K := hI''.subset.trans hXH
    have hins'' := insert_indep_of_subset_compl_isCocircuit hK hI''H hI''.indep he₀K
    have hf_cl_I'' : f ∈ M.closure (insert e₀ I'') := by
      have hcl_eq : M.closure (insert e₀ I'') = M.closure (insert e₀ X) := by
        rw [← singleton_union, ← singleton_union (a := e₀) (s := X),
          closure_union_congr_right hI''.closure_eq_closure]
      exact hcl_eq ▸ hf_cl_X
    have hf_notMem_I'' : f ∉ insert e₀ I'' := fun h ↦
      h.elim hf_ne fun hfI'' ↦ (hI''H hfI'').2 hfK
    let F'' := M.fundCircuit f (insert e₀ I'')
    have hF''_circ : M.IsCircuit F'' := hins''.fundCircuit_isCircuit hf_cl_I'' hf_notMem_I''
    have hinsK : insert e₀ I'' ∩ K = {e₀} := by
      ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hz, hzK⟩ ↦ hz.elim id fun h ↦ ((hI''H h).2 hzK).elim,
        fun h ↦ ⟨Or.inl h, h ▸ he₀K⟩⟩
    have hF''K := fundCircuit_inter_isCocircuit_eq_pair hK hF''_circ hinsK he₀K hfK
    obtain ⟨C'', hC'', hC''supp, he₀''⟩ := exists_mem_isSignature_supp_eq_neg O.isSignature_circuits
      hF''_circ (hF''K.symm.subset (mem_insert e₀ {f})).1
    have hC''sub : C''.supp ⊆ {e₀, f} ∪ I'' := fun z hz ↦ by
      rw [hC''supp] at hz
      rcases M.fundCircuit_subset_insert f (insert e₀ I'') hz with rfl | rfl | hzI''
      · exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
      · exact Or.inl (mem_insert _ _)
      · exact Or.inr hzI''
    have hstepA := stepA_adjacent_indep_sign_eq hK he₀K hfK (hI.subset.trans hXH) hI.indep
      (hXH (hI'.subset hy.1)) hy.2 (insert_subset_insert sdiff_subset) hC hC'' hCsub hC''sub
      heC he₀'' hfC (hC''supp ▸ M.mem_fundCircuit f (insert e₀ I''))
    have hcard'' : (I'' \ I').ncard = n := by
      have heq : I'' \ I' = (I \ I') \ {x} := by
        ext z; simp only [I'', mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hz, hzn⟩ ↦ hz.elim (fun h ↦ (hzn (h ▸ hy.1)).elim) fun h ↦ ⟨⟨h.1, hzn⟩, h.2⟩,
          fun ⟨⟨hzI, hzn⟩, hzx⟩ ↦ ⟨Or.inr ⟨hzI, hzx⟩, hzn⟩⟩
      rw [heq, ncard_sdiff_singleton_of_mem (show x ∈ I \ I' from ⟨hxI, hxI'⟩), hcard]; omega
    exact hstepA.trans (ih I'' I' hI'' hI' hcard'' C'' C' hC'' hC' hC''sub hC'sub
      he₀'' heC' (hC''supp ▸ M.mem_fundCircuit f (insert e₀ I'')) hfC')

private lemma stepB_pair_sign_eq [M.Finitary] {O : M.Orientation} {K : Set α} {e₀ f : α}
    (hK : M.IsCocircuit K) (he₀K : e₀ ∈ K) (hfK : f ∈ K) (hf_ne : f ≠ e₀)
    {C₁ C₂ : SignedSet α} (hC₁ : C₁ ∈ O.circuits) (hC₂ : C₂ ∈ O.circuits)
    (hinter₁ : C₁.supp ∩ K = {e₀, f}) (hinter₂ : C₂.supp ∩ K = {e₀, f})
    (he₀₁ : e₀ ∈ C₁.neg) (he₀₂ : e₀ ∈ C₂.neg) : C₁ f = C₂ f := by
  let J₁ := C₁.supp \ K; let J₂ := C₂.supp \ K
  have hJ₁H : J₁ ⊆ M.E \ K := fun x hx ↦ ⟨(O.isCircuit_of_mem hC₁).subset_ground hx.1, hx.2⟩
  have hJ₂H : J₂ ⊆ M.E \ K := fun x hx ↦ ⟨(O.isCircuit_of_mem hC₂).subset_ground hx.1, hx.2⟩
  have hJ₁_ind : M.Indep J₁ := (O.isCircuit_of_mem hC₁).ssubset_indep <|
    ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ (hEq ▸ C₁.neg_subset_supp he₀₁).2 he₀K⟩
  have hJ₂_ind : M.Indep J₂ := (O.isCircuit_of_mem hC₂).ssubset_indep <|
    ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ (hEq ▸ C₂.neg_subset_supp he₀₂).2 he₀K⟩
  let X := J₁ ∪ J₂
  have hXfin : X.Finite :=
    (O.isCircuit_of_mem hC₁).finite.sdiff.union (O.isCircuit_of_mem hC₂).finite.sdiff
  have hXH : X ⊆ M.E \ K := union_subset hJ₁H hJ₂H
  obtain ⟨I₁, hI₁, hJ₁I₁⟩ :=
    hJ₁_ind.subset_isBasis_of_subset subset_union_left (hXH.trans sdiff_subset)
  obtain ⟨I₂, hI₂, hJ₂I₂⟩ :=
    hJ₂_ind.subset_isBasis_of_subset subset_union_right (hXH.trans sdiff_subset)
  have hf₁ : f ∈ C₁.supp := (hinter₁.symm.subset (mem_insert_of_mem e₀ (mem_singleton f))).1
  have hf₂ : f ∈ C₂.supp := (hinter₂.symm.subset (mem_insert_of_mem e₀ (mem_singleton f))).1
  have hC₁sub_X : C₁.supp \ {f} ⊆ insert e₀ X := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact mem_insert_iff.mpr ((mem_insert_iff.mp (hinter₁ ▸ ⟨hx.1, hxK⟩)).imp_right fun h ↦
        (hx.2 (mem_singleton_iff.mp h)).elim)
    · exact mem_insert_of_mem _ (Or.inl ⟨hx.1, hxK⟩)
  have hf_cl_X := M.closure_subset_closure hC₁sub_X
    ((O.isCircuit_of_mem hC₁).mem_closure_sdiff_singleton_of_mem hf₁)
  refine stepB_ind hK he₀K hfK hf_ne hXfin hXH hf_cl_X
    (I₁ \ I₂).ncard I₁ I₂ hI₁ hI₂ rfl C₁ C₂ hC₁ hC₂ ?_ ?_ he₀₁ he₀₂ hf₁ hf₂
  · classical exact fun x hx ↦
      if hxK : x ∈ K then Or.inl (hinter₁ ▸ ⟨hx, hxK⟩) else Or.inr (hJ₁I₁ ⟨hx, hxK⟩)
  · classical exact fun x hx ↦
      if hxK : x ∈ K then Or.inl (hinter₂ ▸ ⟨hx, hxK⟩) else Or.inr (hJ₂I₂ ⟨hx, hxK⟩)

private lemma orthogonal_signed_cocircuit_contradiction [M.Finitary] (O : M.Orientation)
    {K B : Set α} {e₀ : α} {D : SignedSet α} (hK : M.IsCocircuit K) (he₀K : e₀ ∈ K)
    (hKE : K ⊆ M.E) (hB : M.IsBase B) (hBK : B ∩ K = {e₀}) (hDe₀ : D e₀ = 1)
    (hD_match : ∀ {f : α} {C : SignedSet α}, f ∈ K \ {e₀} → C ∈ O.circuits →
      C.supp ∩ K = {e₀, f} → e₀ ∈ C.neg → C f = D f) :
    ∀ n : ℕ, ∀ C₁ : SignedSet α, C₁ ∈ O.circuits → (C₁.supp ∩ K).Nonempty →
      C₁.supp \ B ⊆ K → (C₁.supp \ B).ncard = n → (∀ x ∈ C₁.supp ∩ K, C₁ x = D x) → False := by
  intro n
  refine Nat.strong_induction_on n fun n ih C₁ hC₁ hC₁ne hC₁_sdiff hcard hC₁agree ↦ ?_
  have hC₁fin : C₁.supp.Finite := (O.isCircuit_of_mem hC₁).finite
  have hne_sdiff : (C₁.supp \ B).Nonempty := by
    by_contra hnot_ne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot_ne
    exact (O.isCircuit_of_mem hC₁).not_indep (hB.indep.subset hnot_ne)
  obtain ⟨f, hfC₁, hfB⟩ := hne_sdiff
  have hfK : f ∈ K := hC₁_sdiff ⟨hfC₁, hfB⟩
  have hf_ne : f ≠ e₀ := fun h ↦ hfB (h ▸ (hBK.symm.subset rfl).1)
  let F := M.fundCircuit f B
  have hF_circ : M.IsCircuit F := hB.fundCircuit_isCircuit (hKE hfK) hfB
  have hFK := fundCircuit_inter_isCocircuit_eq_pair hK hF_circ hBK he₀K hfK
  obtain ⟨C_f, hC_f, hC_fsupp, he₀_neg_Cf⟩ := exists_mem_isSignature_supp_eq_neg
    O.isSignature_circuits hF_circ (hFK.symm.subset (mem_insert e₀ {f})).1
  have hC₁_eq_Cf : C₁ f = C_f f :=
    (hC₁agree f ⟨hfC₁, hfK⟩).trans (hD_match ⟨hfK, hf_ne⟩ hC_f (hC_fsupp ▸ hFK) he₀_neg_Cf).symm
  have hneg_elim : (-C_f) ≠ -C₁ := fun h ↦ by
    have heq : C_f = C₁ := neg_inj.mp h
    have h1 := hC₁agree e₀ ⟨heq ▸ C_f.neg_subset_supp he₀_neg_Cf, he₀K⟩
    have h2 := SignedSet.apply_of_mem_neg he₀_neg_Cf
    rw [← heq, h2, hDe₀] at h1; omega
  have hfne_elim : C₁ f ≠ (-C_f) f := by
    rw [SignedSet.apply_neg, ← hC₁_eq_Cf]
    rcases SignedSet.apply_eq_one_or_neg_one_of_mem_supp hfC₁ with h | h <;> omega
  obtain ⟨C', hC', hC'p, hC'n⟩ := elim_opp_circuits hC₁ (O.neg_mem hC_f) hneg_elim
    hfC₁ (by simpa [hC_fsupp] using M.mem_fundCircuit f B) hfne_elim
  have hC'sub := supp_subset_of_elim hC'p hC'n
  have hC'_sdiff : C'.supp \ B ⊆ (C₁.supp \ B) \ {f} := fun x ⟨hxC', hxB⟩ ↦ by
    obtain ⟨hx1 | hx2, hxf⟩ := hC'sub hxC'
    · exact ⟨⟨hx1, hxB⟩, hxf⟩
    · rw [SignedSet.supp_neg, hC_fsupp] at hx2
      rcases M.fundCircuit_subset_insert f B hx2 with rfl | hxB'
      · exact (hxf rfl).elim
      · exact (hxB hxB').elim
  have hC'_sdiff_K : C'.supp \ B ⊆ K := hC'_sdiff.trans (sdiff_subset.trans hC₁_sdiff)
  have hC'_sdiff_ne : (C'.supp \ B).Nonempty := by
    by_contra hnot_ne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hnot_ne
    exact (O.isCircuit_of_mem hC').not_indep (hB.indep.subset hnot_ne)
  have hC'_lt : (C'.supp \ B).ncard < n := by
    rw [← hcard]
    exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hC'_sdiff.trans sdiff_subset, fun hEq ↦
      (hC'_sdiff (hEq ▸ show f ∈ C₁.supp \ B from ⟨hfC₁, hfB⟩)).2 rfl⟩) hC₁fin.sdiff
  refine ih (C'.supp \ B).ncard hC'_lt C' hC'
    (let ⟨z, hz⟩ := hC'_sdiff_ne; ⟨z, hz.1, hC'_sdiff_K hz⟩) hC'_sdiff_K rfl fun x ⟨hxC', hxK⟩ ↦ ?_
  by_cases hxe₀ : x = e₀
  · subst hxe₀
    have he₀_not_neg : x ∉ C'.neg := fun he₀n ↦ by
      rcases (hC'n he₀n).1 with h1n | h2n
      · have hv := hC₁agree x ⟨C₁.neg_subset_supp h1n, he₀K⟩
        rw [SignedSet.apply_of_mem_neg h1n, hDe₀] at hv; omega
      · exact C_f.notMem_pos_of_mem_neg he₀_neg_Cf h2n
    rw [SignedSet.apply_of_mem_pos (hxC'.resolve_right he₀_not_neg), hDe₀]
  · have hx_not_negCf : x ∉ (-C_f).supp := fun hmem ↦ by
      rw [SignedSet.supp_neg, hC_fsupp] at hmem
      have hpair : x ∈ ({e₀, f} : Set α) := hFK ▸ ⟨hmem, hxK⟩
      rcases hpair with rfl | rfl
      · exact hxe₀ rfl
      · exact (hC'sub hxC').2 rfl
    rcases hxC' with hxp | hxn
    · have hx1p := ((hC'p hxp).1).resolve_right fun h ↦ hx_not_negCf ((-C_f).pos_subset_supp h)
      rw [SignedSet.apply_of_mem_pos hxp, ← SignedSet.apply_of_mem_pos hx1p]
      exact hC₁agree x ⟨C₁.pos_subset_supp hx1p, hxK⟩
    · have hx1n := ((hC'n hxn).1).resolve_right fun h ↦ hx_not_negCf ((-C_f).neg_subset_supp h)
      rw [SignedSet.apply_of_mem_neg hxn, ← SignedSet.apply_of_mem_neg hx1n]
      exact hC₁agree x ⟨C₁.neg_subset_supp hx1n, hxK⟩

private lemma exists_orthogonal_signed_cocircuit [M.Finitary] (O : M.Orientation)
    {K : Set α} (hK : M.IsCocircuit K) :
    ∃ D : SignedSet α, D.supp = K ∧ ∀ C ∈ O.circuits, C.Orthogonal D := by
  classical
  obtain ⟨e₀, he₀K⟩ := hK.nonempty
  obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hK
  let D_pos : Set α := insert e₀ {f ∈ K \ {e₀} |
    ∃ C ∈ O.circuits, C.supp ∩ K = {e₀, f} ∧ e₀ ∈ C.neg ∧ f ∈ C.pos}
  let D_neg : Set α := {f ∈ K \ {e₀} |
    ∃ C ∈ O.circuits, C.supp ∩ K = {e₀, f} ∧ e₀ ∈ C.neg ∧ f ∈ C.neg}
  have hD_disj : Disjoint D_pos D_neg := disjoint_left.mpr <| by
    rintro x (rfl | ⟨⟨hxK, hxne⟩, C₁, hC₁, hinter₁, he₀₁, hx₁⟩)
      ⟨⟨hxK₂, hxne₂⟩, C₂, hC₂, hinter₂, he₀₂, hx₂⟩
    · exact hxne₂ rfl
    · have hv := stepB_pair_sign_eq hK he₀K hxK hxne hC₁ hC₂ hinter₁ hinter₂ he₀₁ he₀₂
      rw [SignedSet.apply_of_mem_pos hx₁, SignedSet.apply_of_mem_neg hx₂] at hv; omega
  let D : SignedSet α := ⟨D_pos, D_neg, hD_disj⟩
  have hDsupp : D.supp = K := by
    ext x; rw [SignedSet.mem_supp_iff]
    refine ⟨fun h ↦ h.elim (fun hp ↦ hp.elim (· ▸ he₀K) (·.1.1)) (·.1.1), fun hxK ↦ ?_⟩
    obtain rfl | hxne := eq_or_ne x e₀
    · exact Or.inl (Or.inl rfl)
    · obtain ⟨C₀, hC₀, hinter⟩ := hK.exists_isCircuit_inter_eq_pair he₀K hxK hxne.symm
      obtain ⟨C, hC, hCsupp, he₀C⟩ := exists_mem_isSignature_supp_eq_neg O.isSignature_circuits
        hC₀ (hinter.symm.subset (mem_insert e₀ {x})).1
      have hinterC : C.supp ∩ K = {e₀, x} := hCsupp ▸ hinter
      rcases (hinterC.symm.subset (mem_insert_of_mem e₀ (mem_singleton x))).1 with hxp | hxn
      · exact Or.inl (Or.inr ⟨⟨hxK, hxne⟩, C, hC, hinterC, he₀C, hxp⟩)
      · exact Or.inr ⟨⟨hxK, hxne⟩, C, hC, hinterC, he₀C, hxn⟩
  have hDe₀ : D e₀ = 1 := SignedSet.apply_of_mem_pos (Or.inl rfl)
  have hD_match : ∀ {f : α} {C : SignedSet α}, f ∈ K \ {e₀} → C ∈ O.circuits →
      C.supp ∩ K = {e₀, f} → e₀ ∈ C.neg → C f = D f := by
    intro f C hfK hC hinter he₀C
    rcases (hinter.symm.subset (mem_insert_of_mem e₀ (mem_singleton f))).1 with hfp | hfn
    · have hDp : f ∈ D.pos := Or.inr ⟨hfK, C, hC, hinter, he₀C, hfp⟩
      rw [SignedSet.apply_of_mem_pos hfp, SignedSet.apply_of_mem_pos hDp]
    · have hDn : f ∈ D.neg := ⟨hfK, C, hC, hinter, he₀C, hfn⟩
      rw [SignedSet.apply_of_mem_neg hfn, SignedSet.apply_of_mem_neg hDn]
  refine ⟨D, hDsupp, fun C hC ↦ ?_⟩
  by_contra hnot
  rw [SignedSet.orthogonal_def] at hnot; push Not at hnot
  obtain ⟨hne, hfail⟩ := hnot
  rw [hDsupp] at hne hfail
  obtain ⟨C₀, hC₀, hC₀ne, hC₀agree⟩ :
      ∃ C₀ ∈ O.circuits, (C₀.supp ∩ K).Nonempty ∧ ∀ x ∈ C₀.supp ∩ K, C₀ x = D x := by
    by_cases heq : C.restrict (C.supp ∩ K) = D.restrict (C.supp ∩ K)
    · refine ⟨C, hC, hne, fun x hx ↦ ?_⟩
      have hv := congr_arg (fun Z : SignedSet α ↦ Z x) heq
      rwa [SignedSet.restrict_apply_of_mem hx, SignedSet.restrict_apply_of_mem hx] at hv
    · refine ⟨-C, O.neg_mem hC, by simpa using hne, fun x hx ↦ ?_⟩
      rw [SignedSet.supp_neg] at hx
      have hv := congr_arg (fun Z : SignedSet α ↦ Z x) (hfail heq)
      rw [SignedSet.restrict_apply_of_mem hx, SignedSet.apply_neg,
        SignedSet.restrict_apply_of_mem hx] at hv
      have hnv := neg_eq_iff_eq_neg.mp hv.symm
      rw [SignedSet.apply_neg, ← hnv]
  let J := C₀.supp \ K
  have hJ_ind : M.Indep J := (O.isCircuit_of_mem hC₀).ssubset_indep <|
    ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ by
      obtain ⟨z, hzC, hzK⟩ := hC₀ne; exact (hEq ▸ hzC).2 hzK⟩
  obtain ⟨I, hI, hJI⟩ := hJ_ind.subset_isBasis_of_subset (X := M.E \ K)
    (fun x hx ↦ ⟨(O.isCircuit_of_mem hC₀).subset_ground hx.1, hx.2⟩) sdiff_subset
  let B := insert e₀ I
  have hB_cl : M.closure B = M.E := by
    dsimp only [B]
    rw [← closure_insert_closure_eq_closure_insert, hI.closure_eq_closure, hH.isFlat.closure]
    exact hH.closure_insert_eq_ground ⟨hKE he₀K, fun h ↦ h.2 he₀K⟩
  have hB : M.IsBase B := isBase_iff_indep_closure_eq.mpr
    ⟨insert_indep_of_subset_compl_isCocircuit hK hI.subset hI.indep he₀K, hB_cl⟩
  have hBK : B ∩ K = {e₀} := by
    ext x; simp only [B, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxK⟩ ↦ hx.elim id fun hxI ↦ ((hI.subset hxI).2 hxK).elim,
      fun h ↦ ⟨Or.inl h, h ▸ he₀K⟩⟩
  have hC₀_sdiff : C₀.supp \ B ⊆ K := fun x hx ↦ by
    by_contra hxK; exact hx.2 (mem_insert_of_mem e₀ (hJI ⟨hx.1, hxK⟩))
  exact orthogonal_signed_cocircuit_contradiction O hK he₀K hKE hB hBK hDe₀ hD_match
    (C₀.supp \ B).ncard C₀ hC₀ hC₀ne hC₀_sdiff rfl hC₀agree

namespace Orientation

/-- The orthogonal cocircuit signature `O.cocircuits` of an orientation `O : M.Orientation`,
consisting of all signed cocircuits `D` orthogonal to every signed circuit in `O.circuits`. -/
def cocircuits {α : Type*} {M : Matroid α} (O : M.Orientation) : Set (SignedSet α) :=
  {D : SignedSet α | M.IsCocircuit D.supp ∧ ∀ C ∈ O.circuits, C.Orthogonal D}

/-- Unfolding equation for `Matroid.Orientation.cocircuits`. -/
theorem cocircuits_def {α : Type*} {M : Matroid α} (O : M.Orientation) :
    O.cocircuits = {D : SignedSet α | M.IsCocircuit D.supp ∧ ∀ C ∈ O.circuits, C.Orthogonal D} :=
  rfl

/-- Every signed cocircuit in `O.cocircuits` has support equal to a cocircuit of `M`. -/
theorem isCocircuit_of_mem {α : Type*} {M : Matroid α} (O : M.Orientation) {D : SignedSet α}
    (hD : D ∈ O.cocircuits) : M.IsCocircuit D.supp :=
  hD.1

/-- Every `C ∈ O.circuits` and `D ∈ O.cocircuits` are orthogonal. -/
theorem orthogonal_of_mem {α : Type*} {M : Matroid α} (O : M.Orientation) {C D : SignedSet α}
    (hC : C ∈ O.circuits) (hD : D ∈ O.cocircuits) : C.Orthogonal D :=
  hD.2 C hC

/-- **Existence of Orthogonal Cocircuit Signature**: for every finitary matroid `M` and
orientation `O : M.Orientation`, `O.cocircuits` is a signature of the cocircuits of `M`. -/
theorem isSignature_cocircuits {α : Type*} {M : Matroid α} [M.Finitary] (O : M.Orientation) :
    SignedSet.IsSignature {K | M.IsCocircuit K} O.cocircuits := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    exact ⟨hD.1, by simpa only [SignedSet.supp_neg] using hD.1, fun C hC ↦ (hD.2 C hC).neg_right⟩
  · intro K hK
    obtain ⟨D, hDsupp, hDorth⟩ := exists_orthogonal_signed_cocircuit O hK
    exact ⟨hK.nonempty, D, ⟨hDsupp ▸ hK, hDorth⟩, hDsupp⟩
  · intro D₁ hD₁ D₂ hD₂ hsupp
    exact eq_or_eq_neg_of_forall_orthogonal_isSignature O.isSignature_circuits
      hD₁.1 rfl hsupp.symm hD₁.2 hD₂.2

/-- Any cocircuit signature `𝒟` orthogonal to `O.circuits` coincides with `O.cocircuits`. -/
theorem cocircuits_eq_of_isSignature {α : Type*} {M : Matroid α} (O : M.Orientation)
    {𝒟 : Set (SignedSet α)} (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ O.circuits, ∀ D ∈ 𝒟, C.Orthogonal D) : O.cocircuits = 𝒟 :=
  (signature_cocircuits_unique O.isSignature_circuits h𝒟 horth).symm

@[simp]
theorem reorient_cocircuits {α : Type*} {M : Matroid α} (O : M.Orientation) (T : Set α) :
    (O.reorient T).cocircuits = (fun X ↦ X.reorient T) '' O.cocircuits := by
  ext D
  simp only [cocircuits_def, mem_ofPred_eq, reorient_circuits, mem_image]
  constructor
  · rintro ⟨hDsupp, hDorth⟩
    refine ⟨D.reorient T, ⟨by simpa using hDsupp, fun C hC ↦ ?_⟩, SignedSet.reorient_reorient D T⟩
    have h := hDorth (C.reorient T) ⟨C, hC, rfl⟩
    rwa [← SignedSet.orthogonal_reorient_iff C (D.reorient T) T, SignedSet.reorient_reorient]
  · rintro ⟨D₀, ⟨hD₀supp, hD₀orth⟩, rfl⟩
    refine ⟨by simpa using hD₀supp, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    exact (hD₀orth C hC).reorient T

/-- Membership in `(O.reorient T).cocircuits` is membership of `D.reorient T` in `O.cocircuits`. -/
theorem mem_reorient_cocircuits_iff {α : Type*} {M : Matroid α} {O : M.Orientation} {T : Set α}
    {D : SignedSet α} : D ∈ (O.reorient T).cocircuits ↔ D.reorient T ∈ O.cocircuits := by
  rw [reorient_cocircuits]
  exact ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (SignedSet.reorient_reorient X T).symm ▸ hX,
    fun h ↦ ⟨D.reorient T, h, SignedSet.reorient_reorient D T⟩⟩

end Orientation

end CocircuitSignature

/-! ### 3. Orthogonal Dual Pairs, Minty's Colored Lemma, Converse, and Minors -/

section MintyAndMinors

variable {α : Type*}

private lemma sdiff_eq_restrict_compl_ground {X : SignedSet α} {E F : Set α} (hXE : X.supp ⊆ E) :
    X.sdiff F = X.restrict (E \ F) := by
  apply SignedSet.ext_apply; intro e
  by_cases heF : e ∈ F
  · simp [heF]
  · by_cases heE : e ∈ E
    · simp [heF, heE]
    · rw [SignedSet.sdiff_apply_of_notMem heF,
        SignedSet.restrict_apply_of_notMem (fun (h : e ∈ E \ F) ↦ heE h.1),
        SignedSet.apply_of_notMem_supp (fun h ↦ heE (hXE h))]

private lemma restrict_eq_sdiff_compl_ground {X : SignedSet α} {E R : Set α} (hXE : X.supp ⊆ E) :
    X.restrict R = X.sdiff (E \ R) := by
  apply SignedSet.ext_apply; intro e
  by_cases heR : e ∈ R
  · simp [heR]
  · by_cases heE : e ∈ E
    · simp [heR, heE]
    · rw [SignedSet.restrict_apply_of_notMem heR,
        SignedSet.sdiff_apply_of_notMem (fun (h : e ∈ E \ R) ↦ heE h.1),
        SignedSet.apply_of_notMem_supp (fun h ↦ heE (hXE h))]

/-- If `X.supp` is disjoint from `F` and `X` is orthogonal to `Y`, then `X` is orthogonal to
`Y.sdiff F`. -/
theorem orthogonal_sdiff_of_disjoint {X Y : SignedSet α} {F : Set α}
    (hdisj : Disjoint X.supp F) (horth : X.Orthogonal Y) : X.Orthogonal (Y.sdiff F) := by
  rw [SignedSet.orthogonal_iff_exists_same_and_opp] at horth ⊢
  intro hne
  have hinter : X.supp ∩ (Y.sdiff F).supp = X.supp ∩ Y.supp := by
    rw [SignedSet.supp_sdiff]; ext z
    exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, disjoint_left.mp hdisj hx⟩⟩
  rw [hinter] at hne ⊢
  obtain ⟨⟨e, he, heq⟩, ⟨f, hf, hfeq⟩⟩ := horth hne
  exact ⟨⟨e, he, by rw [SignedSet.sdiff_apply_of_notMem (disjoint_left.mp hdisj he.1), heq]⟩,
    ⟨f, hf, by rw [SignedSet.sdiff_apply_of_notMem (disjoint_left.mp hdisj hf.1), hfeq]⟩⟩

/-- Deletion reduction of an orthogonal pair of circuit and cocircuit signatures. -/
theorem delete_isSignature_and_orthogonal {M : Matroid α} {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) (F : Set α) :
    SignedSet.IsSignature {C | (M ＼ F).IsCircuit C} {C ∈ 𝒪 | Disjoint C.supp F} ∧
      SignedSet.IsSignature {K | (M ＼ F).IsCocircuit K}
        {D' : SignedSet α | (M ＼ F).IsCocircuit D'.supp ∧ ∃ D ∈ 𝒟, D' = D.sdiff F} ∧
      ∀ C ∈ {C ∈ 𝒪 | Disjoint C.supp F},
        ∀ D ∈ {D' : SignedSet α | (M ＼ F).IsCocircuit D'.supp ∧ ∃ D ∈ 𝒟, D' = D.sdiff F},
          C.Orthogonal D := by
  let 𝒪_del := {C ∈ 𝒪 | Disjoint C.supp F}
  let 𝒟_del := {D' : SignedSet α | (M ＼ F).IsCocircuit D'.supp ∧ ∃ D ∈ 𝒟, D' = D.sdiff F}
  have hsigC : SignedSet.IsSignature {C | (M ＼ F).IsCircuit C} 𝒪_del := by
    refine ⟨?_, ?_, fun C₁ h₁ C₂ h₂ hsupp ↦ h𝒪.eq_or_eq_neg_of_supp_eq h₁.1 h₂.1 hsupp⟩
    · rintro C ⟨hC, hd⟩
      exact ⟨delete_isCircuit_iff.mpr ⟨h𝒪.supp_mem hC, hd⟩, h𝒪.neg_mem hC, by simpa using hd⟩
    · intro K hK
      have hKd : M.IsCircuit K ∧ Disjoint K F := delete_isCircuit_iff.mp hK
      obtain ⟨C, hC, hCsupp⟩ := h𝒪.exists_mem_supp_eq hKd.1
      exact ⟨hKd.1.nonempty, C, ⟨hC, hCsupp ▸ hKd.2⟩, hCsupp⟩
  have horth_del : ∀ C ∈ 𝒪_del, ∀ D ∈ 𝒟_del, C.Orthogonal D := by
    rintro C ⟨hC, hdisj⟩ _ ⟨_, D, hD, rfl⟩
    exact orthogonal_sdiff_of_disjoint hdisj (horth C hC D hD)
  have hsigD : SignedSet.IsSignature {K | (M ＼ F).IsCocircuit K} 𝒟_del := by
    refine ⟨?_, ?_, fun D₁ hD₁ D₂ hD₂ hsupp ↦ eq_or_eq_neg_of_forall_orthogonal_isSignature hsigC
      hD₁.1 rfl hsupp.symm (fun C hC ↦ horth_del C hC D₁ hD₁)
      (fun C hC ↦ horth_del C hC D₂ hD₂)⟩
    · rintro _ ⟨hD'supp, D, hD, rfl⟩
      exact ⟨hD'supp, by simpa only [SignedSet.supp_neg] using hD'supp,
        -D, h𝒟.neg_mem hD, (SignedSet.sdiff_neg D F).symm⟩
    · intro K hK
      obtain ⟨K', hK', hEq⟩ := hK.exists_isCocircuit_sdiff_eq_of_delete
      obtain ⟨D, hD, hDsupp⟩ := h𝒟.exists_mem_supp_eq hK'
      have hsupp : (D.sdiff F).supp = K := by rw [SignedSet.supp_sdiff, hDsupp, ← hEq]
      exact ⟨hK.nonempty, D.sdiff F, ⟨hsupp ▸ hK, D, hD, rfl⟩, hsupp⟩
  exact ⟨hsigC, hsigD, horth_del⟩

/-- Contraction reduction of an orthogonal pair of circuit and cocircuit signatures. -/
theorem contract_isSignature_and_orthogonal {M : Matroid α} {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) (F : Set α) :
    SignedSet.IsSignature {C | (M ／ F).IsCircuit C}
        {C' : SignedSet α | (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ 𝒪, C' = C.sdiff F} ∧
      SignedSet.IsSignature {K | (M ／ F).IsCocircuit K} {D ∈ 𝒟 | Disjoint D.supp F} ∧
      ∀ C ∈ {C' : SignedSet α | (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ 𝒪, C' = C.sdiff F},
        ∀ D ∈ {D ∈ 𝒟 | Disjoint D.supp F}, C.Orthogonal D := by
  obtain ⟨hsigD', hsigC', horth_dual'⟩ := delete_isSignature_and_orthogonal
    (by simpa [isCocircuit_def] using h𝒟 : SignedSet.IsSignature {C | M✶.IsCircuit C} 𝒟)
    (by simpa [isCocircuit_def, dual_dual] using h𝒪 :
      SignedSet.IsSignature {K | M✶.IsCocircuit K} 𝒪)
    (fun D hD C hC ↦ (horth C hC D hD).symm) F
  have hC : {C' : SignedSet α | (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ 𝒪, C' = C.sdiff F} =
      {C' : SignedSet α | (M✶ ＼ F).IsCocircuit C'.supp ∧ ∃ C ∈ 𝒪, C' = C.sdiff F} := by
    ext C'; simp [isCocircuit_def, dual_delete]
  rw [hC]
  have hsigC : SignedSet.IsSignature {C | (M ／ F).IsCircuit C}
      {C' : SignedSet α | (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ 𝒪, C' = C.sdiff F} := by
    have hcc : {C | (M ／ F).IsCircuit C} = {K | (M✶ ＼ F).IsCocircuit K} := by
      ext X; simp [isCocircuit_def, dual_delete]
    rw [hcc]; exact hsigC'
  have hsigD : SignedSet.IsSignature {K | (M ／ F).IsCocircuit K}
      {D ∈ 𝒟 | Disjoint D.supp F} := by
    have hdd : {K | (M ／ F).IsCocircuit K} = {C | (M✶ ＼ F).IsCircuit C} := by
      ext X; simp [isCocircuit_def, dual_contract]
    rw [hdd]; exact hsigD'
  exact ⟨hsigC, hsigD, fun C hC D hD ↦ (horth_dual' D hD C hC).symm⟩

/-- **Exclusivity of Minty's Colored Painting Lemma**: under a tripartition `R ∪ G ∪ W` with
`e ∈ R` and `G, W` disjoint, no orthogonal pair `(𝒪, 𝒟)` can simultaneously admit a red/green
element through `e` (positive on `R`) and a red/white element through `e` (positive on `R`). -/
theorem not_exists_isCircuit_and_isCocircuit_colored_of_orthogonal
    {𝒪 𝒟 : Set (SignedSet α)} (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D)
    {e : α} {R G W : Set α} (hGW : Disjoint G W) :
    ¬ ((∃ C ∈ 𝒪, e ∈ C.pos ∧ C.supp ⊆ R ∪ G ∧ C.supp ∩ R ⊆ C.pos) ∧
        (∃ D ∈ 𝒟, e ∈ D.pos ∧ D.supp ⊆ R ∪ W ∧ D.supp ∩ R ⊆ D.pos)) := by
  rintro ⟨⟨C, hC, heC, hCRG, hCRp⟩, ⟨D, hD, heD, hDRW, hDRp⟩⟩
  have hne : (C.supp ∩ D.supp).Nonempty := ⟨e, C.pos_subset_supp heC, D.pos_subset_supp heD⟩
  obtain ⟨_, ⟨f, ⟨hfC, hfD⟩, hfeq⟩⟩ :=
    (SignedSet.orthogonal_iff_exists_same_and_opp.mp (horth C hC D hD)) hne
  have hfR : f ∈ R := (hCRG hfC).elim id fun hfG ↦
    (hDRW hfD).elim id fun hfW ↦ (disjoint_left.mp hGW hfG hfW).elim
  have hCf1 := SignedSet.apply_of_mem_pos (hCRp ⟨hfC, hfR⟩)
  have hDf1 := SignedSet.apply_of_mem_pos (hDRp ⟨hfD, hfR⟩)
  omega

private lemma colored_painting_aux {e : α} :
    ∀ n : ℕ, ∀ {N : Matroid α} {𝒪₁ 𝒟₁ : Set (SignedSet α)} {R₁ G₁ W₁ : Set α},
      N.E.Finite → SignedSet.IsSignature {C | N.IsCircuit C} 𝒪₁ →
      SignedSet.IsSignature {K | N.IsCocircuit K} 𝒟₁ →
      (∀ C ∈ 𝒪₁, ∀ D ∈ 𝒟₁, C.Orthogonal D) →
      N.E = R₁ ∪ G₁ ∪ W₁ → e ∈ R₁ → Disjoint R₁ G₁ → Disjoint R₁ W₁ → Disjoint G₁ W₁ →
      (R₁ \ {e}).ncard = n →
      (∃ C ∈ 𝒪₁, e ∈ C.pos ∧ C.supp ⊆ R₁ ∪ G₁ ∧ C.supp ∩ R₁ ⊆ C.pos) ∨
        (∃ D ∈ 𝒟₁, e ∈ D.pos ∧ D.supp ⊆ R₁ ∪ W₁ ∧ D.supp ∩ R₁ ⊆ D.pos) := by
  intro n
  induction n with
  | zero =>
    intro N 𝒪₁ 𝒟₁ R₁ G₁ W₁ hNfin hsig1 hsig1D _ hpart1 heR1 _ _ _ hcard1
    have hR₁fin : R₁.Finite := hNfin.subset (hpart1 ▸ subset_union_left.trans subset_union_left)
    have hR₁_eq : R₁ = {e} := Subset.antisymm
      (sdiff_eq_empty.mp ((ncard_eq_zero hR₁fin.sdiff).mp hcard1)) (singleton_subset_iff.mpr heR1)
    have hcov : N.E \ {e} ⊆ G₁ ∪ W₁ := by
      rw [hpart1, hR₁_eq]; rintro x ⟨(rfl | hxG) | hxW, hne⟩
      · exact (hne rfl).elim
      · exact Or.inl hxG
      · exact Or.inr hxW
    rcases exists_isCircuit_or_exists_isCocircuit_of_partition
        (hpart1 ▸ Or.inl (Or.inl heR1)) hcov with
      ⟨C₀, hC₀, heC₀, hC₀sub⟩ | ⟨D₀, hD₀, heD₀, hD₀sub⟩
    · obtain ⟨C, hC, hCsupp, heC⟩ := exists_mem_isSignature_supp_eq_pos hsig1 hC₀ heC₀
      exact Or.inl ⟨C, hC, heC, by rwa [hCsupp, hR₁_eq, singleton_union],
        fun x ⟨_, hxR⟩ ↦ (mem_singleton_iff.mp (hR₁_eq ▸ hxR)) ▸ heC⟩
    · obtain ⟨D, hD, hDsupp, heD⟩ := exists_mem_isSignature_supp_eq_pos hsig1D hD₀ heD₀
      exact Or.inr ⟨D, hD, heD, by rwa [hDsupp, hR₁_eq, singleton_union],
        fun x ⟨_, hxR⟩ ↦ (mem_singleton_iff.mp (hR₁_eq ▸ hxR)) ▸ heD⟩
  | succ n ih =>
    intro N 𝒪₁ 𝒟₁ R₁ G₁ W₁ hNfin hsig1 hsig1D horth1 hpart1 heR1 hRG1 hRW1 hGW1 hcard1
    have hR₁fin : R₁.Finite := hNfin.subset (hpart1 ▸ subset_union_left.trans subset_union_left)
    obtain ⟨f, hfR, hf_ne_mem⟩ := (ncard_pos hR₁fin.sdiff).mp (by rw [hcard1]; exact Nat.succ_pos n)
    have hf_ne : f ≠ e := hf_ne_mem
    let R' := R₁ \ {f}
    have heR' : e ∈ R' := ⟨heR1, hf_ne.symm⟩
    have hcard' : (R' \ {e}).ncard = n := by
      rw [show R' \ {e} = (R₁ \ {e}) \ {f} by ext z; simp [R']; tauto,
        ncard_sdiff_singleton_of_mem (show f ∈ R₁ \ {e} from ⟨hfR, hf_ne⟩), hcard1]; omega
    have hpart' : (N ＼ {f}).E = R' ∪ G₁ ∪ W₁ := by
      rw [delete_ground, hpart1]; ext z; simp only [R', mem_sdiff, mem_union, mem_singleton_iff]
      refine ⟨fun ⟨h, hzf⟩ ↦ h.elim (fun h1 ↦ h1.elim (fun hr ↦ Or.inl (Or.inl ⟨hr, hzf⟩))
        (fun hg ↦ Or.inl (Or.inr hg))) Or.inr, fun h ↦ h.elim (fun h1 ↦ h1.elim
        (fun ⟨hr, hzf⟩ ↦ ⟨Or.inl (Or.inl hr), hzf⟩)
        (fun hg ↦ ⟨Or.inl (Or.inr hg), fun h ↦ disjoint_left.mp hRG1 hfR (h ▸ hg)⟩))
        (fun hw ↦ ⟨Or.inr hw, fun h ↦ disjoint_left.mp hRW1 hfR (h ▸ hw)⟩)⟩
    obtain ⟨hsig_del, hsig_delD, horth_del⟩ :=
      delete_isSignature_and_orthogonal hsig1 hsig1D horth1 {f}
    rcases ih hNfin.sdiff hsig_del hsig_delD horth_del hpart' heR'
        (hRG1.mono_left sdiff_subset) (hRW1.mono_left sdiff_subset) hGW1 hcard' with
      ⟨C, hC, heC, hCsub, hCRp⟩ | ⟨D', hD', heD', hD'sub, hD'Rp⟩
    · refine Or.inl ⟨C, hC.1, heC, hCsub.trans (union_subset_union_left G₁ sdiff_subset), ?_⟩
      rintro x ⟨hxC, hxR⟩
      exact hCRp ⟨hxC, ⟨hxR, fun h ↦ disjoint_left.mp hC.2 hxC (mem_singleton_iff.mpr h)⟩⟩
    · obtain ⟨_, D₁, hD₁, rfl⟩ := hD'
      have hD₁_supp : D₁.supp ⊆ R₁ ∪ W₁ := fun x hx ↦
        (eq_or_ne x f).elim (fun h ↦ Or.inl (h ▸ hfR)) fun hxf ↦
          (hD'sub (by simpa [hxf] using hx)).elim (fun h ↦ Or.inl h.1) Or.inr
      have heD₁ : e ∈ D₁.pos := (SignedSet.sdiff_pos D₁ {f} ▸ heD').1
      have hD₁_Rp : D₁.supp ∩ R' ⊆ D₁.pos := fun x ⟨hxD₁, hxR'⟩ ↦
        (hD'Rp ⟨by simpa [hxR'.2] using hxD₁, hxR'⟩).1
      by_cases hfD₁n : f ∈ D₁.neg
      · obtain ⟨hsig_con, hsig_conD, horth_con⟩ :=
          contract_isSignature_and_orthogonal hsig1 hsig1D horth1 {f}
        have hpart_con : (N ／ {f}).E = R' ∪ G₁ ∪ W₁ := by
          simpa only [contract_ground, delete_ground] using hpart'
        rcases ih hNfin.sdiff hsig_con hsig_conD horth_con hpart_con heR'
            (hRG1.mono_left sdiff_subset) (hRW1.mono_left sdiff_subset) hGW1 hcard' with
          ⟨C', hC', heC', hC'sub, hC'Rp⟩ | ⟨D, hD, heD, hDsub, hDRp⟩
        · obtain ⟨_, C₂, hC₂, rfl⟩ := hC'
          have hC₂_supp : C₂.supp ⊆ R₁ ∪ G₁ := fun x hx ↦
            (eq_or_ne x f).elim (fun h ↦ Or.inl (h ▸ hfR)) fun hxf ↦
              (hC'sub (by simpa [hxf] using hx)).elim (fun h ↦ Or.inl h.1) Or.inr
          have heC₂ : e ∈ C₂.pos := (SignedSet.sdiff_pos C₂ {f} ▸ heC').1
          have hC₂_Rp : C₂.supp ∩ R' ⊆ C₂.pos := fun x ⟨hxC₂, hxR'⟩ ↦
            (hC'Rp ⟨by simpa [hxR'.2] using hxC₂, hxR'⟩).1
          by_cases hfC₂n : f ∈ C₂.neg
          · exfalso
            obtain ⟨_, ⟨z, ⟨hzC₂, hzD₁⟩, hzeq⟩⟩ :=
              (SignedSet.orthogonal_iff_exists_same_and_opp.mp (horth1 C₂ hC₂ D₁ hD₁))
                ⟨e, C₂.pos_subset_supp heC₂, D₁.pos_subset_supp heD₁⟩
            have hzR₁ : z ∈ R₁ := (hC₂_supp hzC₂).elim id fun hzG ↦
              (hD₁_supp hzD₁).elim id fun hzW ↦ (disjoint_left.mp hGW1 hzG hzW).elim
            obtain rfl | hzf := eq_or_ne z f
            · rw [SignedSet.apply_of_mem_neg hfC₂n, SignedSet.apply_of_mem_neg hfD₁n] at hzeq; omega
            · have h1 := SignedSet.apply_of_mem_pos (hC₂_Rp ⟨hzC₂, ⟨hzR₁, hzf⟩⟩)
              have h2 := SignedSet.apply_of_mem_pos (hD₁_Rp ⟨hzD₁, ⟨hzR₁, hzf⟩⟩)
              omega
          · refine Or.inl ⟨C₂, hC₂, heC₂, hC₂_supp, fun x ⟨hxC₂, hxR⟩ ↦ ?_⟩
            obtain rfl | hxf := eq_or_ne x f
            · exact hxC₂.resolve_right hfC₂n
            · exact hC₂_Rp ⟨hxC₂, ⟨hxR, hxf⟩⟩
        · refine Or.inr ⟨D, hD.1, heD, hDsub.trans (union_subset_union_left W₁ sdiff_subset), ?_⟩
          rintro x ⟨hxD, hxR⟩
          exact hDRp ⟨hxD, ⟨hxR, fun h ↦ disjoint_left.mp hD.2 hxD (mem_singleton_iff.mpr h)⟩⟩
      · refine Or.inr ⟨D₁, hD₁, heD₁, hD₁_supp, fun x ⟨hxD₁, hxR⟩ ↦ ?_⟩
        obtain rfl | hxf := eq_or_ne x f
        · exact hxD₁.resolve_right hfD₁n
        · exact hD₁_Rp ⟨hxD₁, ⟨hxR, hxf⟩⟩

/-- **Minty's Colored Painting Lemma** (for orthogonal dual-signature pairs on a finite matroid):
given `e ∈ M.E` and a partition `M.E = R ∪ G ∪ W` with `e ∈ R`, either there exists `C ∈ 𝒪` with
`e ∈ C.pos`, `C.supp ⊆ R ∪ G`, and `C.supp ∩ R ⊆ C.pos`, or there exists `D ∈ 𝒟` with
`e ∈ D.pos`, `D.supp ⊆ R ∪ W`, and `D.supp ∩ R ⊆ D.pos`. -/
theorem exists_isCircuit_or_isCocircuit_colored_of_orthogonal {M : Matroid α} [M.Finite]
    {𝒪 𝒟 : Set (SignedSet α)} (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) {e : α} {R G W : Set α}
    (hpart : M.E = R ∪ G ∪ W) (heR : e ∈ R) (hRG : Disjoint R G) (hRW : Disjoint R W)
    (hGW : Disjoint G W) :
    (∃ C ∈ 𝒪, e ∈ C.pos ∧ C.supp ⊆ R ∪ G ∧ C.supp ∩ R ⊆ C.pos) ∨
      (∃ D ∈ 𝒟, e ∈ D.pos ∧ D.supp ⊆ R ∪ W ∧ D.supp ∩ R ⊆ D.pos) :=
  colored_painting_aux (R \ {e}).ncard M.ground_finite h𝒪 h𝒟 horth hpart heR hRG hRW hGW rfl

/-- **Orthogonal Converse of Circuit Elimination**: for any finitary matroid `M`, if `𝒪` is a
circuit signature and `𝒟` is a cocircuit signature pairwise orthogonal to `𝒪`, then `𝒪` satisfies
signed circuit elimination. -/
theorem satisfiesCircuitElimination_of_orthogonal {M : Matroid α} [M.Finitary]
    {𝒪 𝒟 : Set (SignedSet α)} (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) : SatisfiesCircuitElimination 𝒪 := by
  intro C₀ C₁ hC₀ hC₁ hne hneg e ⟨he0p, he1n⟩
  have hC₀_circ : M.IsCircuit C₀.supp := h𝒪.supp_mem hC₀
  have hC₁_circ : M.IsCircuit C₁.supp := h𝒪.supp_mem hC₁
  have hsupp_ne : C₀.supp ≠ C₁.supp := fun hsupp ↦
    (h𝒪.eq_or_eq_neg_of_supp_eq hC₀ hC₁ hsupp).elim (fun h ↦ hne h) (fun h ↦ hneg h)
  obtain ⟨f, hfC₀, hfC₁⟩ := not_subset.mp fun hsub ↦
    hsupp_ne (hC₀_circ.eq_of_subset_isCircuit hC₁_circ hsub)
  let R₀ := C₀.supp ∪ C₁.supp
  have hR₀E : R₀ ⊆ M.E := union_subset hC₀_circ.subset_ground hC₁_circ.subset_ground
  let N := M ＼ (M.E \ R₀)
  have hNE : N.E = R₀ := by rw [delete_ground, sdiff_sdiff_cancel_left hR₀E]
  have _ : N.Finite := ⟨by rw [hNE]; exact hC₀_circ.finite.union hC₁_circ.finite⟩
  obtain ⟨hsig_del, hsig_delD, horth_del⟩ :=
    delete_isSignature_and_orthogonal h𝒪 h𝒟 horth (M.E \ R₀)
  let T := C₀.neg ∪ C₁.neg
  let 𝒪' := (fun X : SignedSet α ↦ X.reorient T) '' {C ∈ 𝒪 | Disjoint C.supp (M.E \ R₀)}
  let 𝒟' := (fun X : SignedSet α ↦ X.reorient T) ''
    {D' : SignedSet α | N.IsCocircuit D'.supp ∧ ∃ D ∈ 𝒟, D' = D.sdiff (M.E \ R₀)}
  have horth' : ∀ C ∈ 𝒪', ∀ D ∈ 𝒟', C.Orthogonal D := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩; exact (horth_del C hC D hD).reorient T
  let W : Set α := {e}
  let G : Set α := ((C₀.pos ∩ C₁.neg) ∪ (C₀.neg ∩ C₁.pos)) \ {e}
  let R : Set α := R₀ \ (W ∪ G)
  have hpart : N.E = R ∪ G ∪ W := by
    rw [hNE]; ext x; simp only [R, W, G, mem_union, mem_sdiff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxWG : x ∈ W ∪ G
      · exact hxWG.elim Or.inr (fun h ↦ Or.inl (Or.inr h))
      · exact Or.inl (Or.inl ⟨hx, hxWG⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
      · exact hx
      · exact Or.inl (hx.elim (fun h ↦ C₀.pos_subset_supp h.1) (fun h ↦ C₀.neg_subset_supp h.1))
      · exact Or.inl (C₀.pos_subset_supp he0p)
  have hfW : f ∉ W := fun hf ↦ hfC₁ (C₁.neg_subset_supp (mem_singleton_iff.mp hf ▸ he1n))
  have hfG : f ∉ G := fun ⟨hf, _⟩ ↦
    hf.elim (fun h ↦ hfC₁ (C₁.neg_subset_supp h.2)) (fun h ↦ hfC₁ (C₁.pos_subset_supp h.2))
  have hC₀_del : C₀ ∈ {C ∈ 𝒪 | Disjoint C.supp (M.E \ R₀)} :=
    ⟨hC₀, disjoint_sdiff_right.mono_left subset_union_left⟩
  have hC₁_del : C₁ ∈ {C ∈ 𝒪 | Disjoint C.supp (M.E \ R₀)} :=
    ⟨hC₁, disjoint_sdiff_right.mono_left subset_union_right⟩
  let C₀' := C₀.reorient T
  let C₁' := C₁.reorient T
  have hC₀'_R : ∀ x ∈ C₀'.supp ∩ R, C₀' x = 1 := by
    rintro x ⟨hxC₀, _, hxWG⟩
    rw [SignedSet.reorient_supp] at hxC₀
    rcases hxC₀ with hxp | hxn
    · have hxT : x ∉ T := fun h ↦ h.elim (C₀.notMem_neg_of_mem_pos hxp) fun hx1n ↦
        (eq_or_ne x e).elim (fun hxe ↦ hxWG (Or.inl hxe))
          (fun hxe ↦ hxWG (Or.inr ⟨Or.inl ⟨hxp, hx1n⟩, hxe⟩))
      rw [C₀.reorient_apply_of_notMem hxT, SignedSet.apply_of_mem_pos hxp]
    · rw [C₀.reorient_apply_of_mem (Or.inl hxn), SignedSet.apply_of_mem_neg hxn]; rfl
  have hC₁'_R : ∀ x ∈ C₁'.supp ∩ R, C₁' x = 1 := by
    rintro x ⟨hxC₁, _, hxWG⟩
    rw [SignedSet.reorient_supp] at hxC₁
    rcases hxC₁ with hxp | hxn
    · have hxT : x ∉ T := fun h ↦ h.elim (fun hx0n ↦ (eq_or_ne x e).elim
        (fun hxe ↦ hxWG (Or.inl hxe)) (fun hxe ↦ hxWG (Or.inr ⟨Or.inr ⟨hx0n, hxp⟩, hxe⟩)))
        (C₁.notMem_neg_of_mem_pos hxp)
      rw [C₁.reorient_apply_of_notMem hxT, SignedSet.apply_of_mem_pos hxp]
    · rw [C₁.reorient_apply_of_mem (Or.inr hxn), SignedSet.apply_of_mem_neg hxn]; rfl
  rcases exists_isCircuit_or_isCocircuit_colored_of_orthogonal (hsig_del.reorient T)
      (hsig_delD.reorient T) horth' hpart ⟨Or.inl hfC₀, fun h ↦ h.elim hfW hfG⟩
      (disjoint_sdiff_left.mono_left (sdiff_subset_sdiff_right subset_union_right))
      (disjoint_sdiff_left.mono_left (sdiff_subset_sdiff_right subset_union_left))
      disjoint_sdiff_left with
    ⟨C', hC', _, hC'sub, hC'Rp⟩ | ⟨D', hD', hfD', hD'sub, hD'Rp⟩
  · obtain ⟨C, hC_del, rfl⟩ := hC'
    refine ⟨C, hC_del.1, ?_, ?_⟩
    · intro x hx
      have hxRG := hC'sub ((SignedSet.reorient_supp C T) ▸ C.pos_subset_supp hx)
      have hxe : x ≠ e := fun h ↦ (h ▸ hxRG).elim (fun h0 ↦ h0.2 (Or.inl rfl)) fun h0 ↦ h0.2 rfl
      rcases hxRG with hxR | ⟨⟨h0p, _⟩ | ⟨_, h1p⟩, _⟩
      · have hx'p := hC'Rp ⟨(SignedSet.reorient_supp C T) ▸ C.pos_subset_supp hx, hxR⟩
        have hxT : x ∉ T := fun hxT ↦ by
          have h1 := SignedSet.apply_of_mem_pos hx'p
          rw [SignedSet.reorient_apply_of_mem hxT, SignedSet.apply_of_mem_pos hx] at h1; omega
        exact ⟨hxR.1.elim (fun h ↦ Or.inl (h.resolve_right fun hn ↦ hxT (Or.inl hn)))
          (fun h ↦ Or.inr (h.resolve_right fun hn ↦ hxT (Or.inr hn))), hxe⟩
      · exact ⟨Or.inl h0p, hxe⟩
      · exact ⟨Or.inr h1p, hxe⟩
    · intro x hx
      have hxRG := hC'sub ((SignedSet.reorient_supp C T) ▸ C.neg_subset_supp hx)
      have hxe : x ≠ e := fun h ↦ (h ▸ hxRG).elim (fun h0 ↦ h0.2 (Or.inl rfl)) fun h0 ↦ h0.2 rfl
      rcases hxRG with hxR | ⟨⟨_, h1n⟩ | ⟨h0n, _⟩, _⟩
      · have hx'p := hC'Rp ⟨(SignedSet.reorient_supp C T) ▸ C.neg_subset_supp hx, hxR⟩
        have hxT : x ∈ T := by
          by_contra hxT
          have h1 := SignedSet.apply_of_mem_pos hx'p
          rw [SignedSet.reorient_apply_of_notMem hxT, SignedSet.apply_of_mem_neg hx] at h1; omega
        exact ⟨hxT, hxe⟩
      · exact ⟨Or.inr h1n, hxe⟩
      · exact ⟨Or.inl h0n, hxe⟩
  · exfalso
    have heC₀' : C₀' e = -1 := by
      rw [SignedSet.reorient_apply_of_mem (Or.inr he1n), SignedSet.apply_of_mem_pos he0p]
    have heC₁' : C₁' e = 1 := by
      rw [SignedSet.reorient_apply_of_mem (Or.inr he1n), SignedSet.apply_of_mem_neg he1n]; rfl
    by_cases heD'p : e ∈ D'.pos
    · obtain ⟨_, ⟨z, ⟨hzC₁', hzD'⟩, hzeq⟩⟩ :=
        (SignedSet.orthogonal_iff_exists_same_and_opp.mp (horth' C₁' ⟨C₁, hC₁_del, rfl⟩ D' hD'))
          ⟨e, by simpa [C₁', SignedSet.reorient_supp] using C₁.neg_subset_supp he1n,
            D'.pos_subset_supp heD'p⟩
      rcases hD'sub hzD' with hzR | hzW
      · have h1 := hC₁'_R z ⟨hzC₁', hzR⟩
        have h2 := SignedSet.apply_of_mem_pos (hD'Rp ⟨hzD', hzR⟩)
        omega
      · rw [mem_singleton_iff.mp hzW, heC₁', SignedSet.apply_of_mem_pos heD'p] at hzeq; omega
    · obtain ⟨_, ⟨z, ⟨hzC₀', hzD'⟩, hzeq⟩⟩ :=
        (SignedSet.orthogonal_iff_exists_same_and_opp.mp (horth' C₀' ⟨C₀, hC₀_del, rfl⟩ D' hD'))
          ⟨f, by simpa [C₀', SignedSet.reorient_supp] using hfC₀, D'.pos_subset_supp hfD'⟩
      rcases hD'sub hzD' with hzR | hzW
      · have h1 := hC₀'_R z ⟨hzC₀', hzR⟩
        have h2 := SignedSet.apply_of_mem_pos (hD'Rp ⟨hzD', hzR⟩)
        omega
      · obtain rfl : z = e := mem_singleton_iff.mp hzW
        rw [heC₀', SignedSet.apply_of_mem_neg (hzD'.resolve_left heD'p)] at hzeq; omega

namespace Orientation

/-- **Converse Orientation Constructor**: for any finitary matroid `M`, any pair `(𝒪, 𝒟)` of
signatures of the circuits and cocircuits of `M` that are pairwise orthogonal defines an
orientation `O : M.Orientation` with `O.circuits = 𝒪` and `O.cocircuits = 𝒟`. -/
def ofOrthogonalSignatures {M : Matroid α} [M.Finitary] {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) : M.Orientation where
  circuits := 𝒪
  isSignature_circuits := h𝒪
  circuit_elim := satisfiesCircuitElimination_of_orthogonal h𝒪 h𝒟 horth

@[simp]
theorem ofOrthogonalSignatures_circuits {M : Matroid α} [M.Finitary] {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) :
    (ofOrthogonalSignatures h𝒪 h𝒟 horth).circuits = 𝒪 := rfl

@[simp]
theorem ofOrthogonalSignatures_cocircuits {M : Matroid α} [M.Finitary] {𝒪 𝒟 : Set (SignedSet α)}
    (h𝒪 : SignedSet.IsSignature {C | M.IsCircuit C} 𝒪)
    (h𝒟 : SignedSet.IsSignature {K | M.IsCocircuit K} 𝒟)
    (horth : ∀ C ∈ 𝒪, ∀ D ∈ 𝒟, C.Orthogonal D) :
    (ofOrthogonalSignatures h𝒪 h𝒟 horth).cocircuits = 𝒟 :=
  cocircuits_eq_of_isSignature _ h𝒟 horth

/-- **Dual Orientation**: when both `M` and `M✶` are finitary (in particular for any finite
matroid `M`), the cocircuit signature `O.cocircuits` defines an orientation `O.dual` of `M✶`. -/
def dual {M : Matroid α} [M.Finitary] [M✶.Finitary] (O : M.Orientation) : M✶.Orientation :=
  ofOrthogonalSignatures
    (by simpa only [isCocircuit_def] using O.isSignature_cocircuits)
    (by simpa only [isCocircuit_def, dual_dual] using O.isSignature_circuits)
    (fun D hD C hC ↦ (O.orthogonal_of_mem hC hD).symm)

@[simp]
theorem dual_circuits {M : Matroid α} [M.Finitary] [M✶.Finitary] (O : M.Orientation) :
    O.dual.circuits = O.cocircuits := rfl

@[simp]
theorem dual_cocircuits {M : Matroid α} [M.Finitary] [M✶.Finitary] (O : M.Orientation) :
    O.dual.cocircuits = O.circuits :=
  ofOrthogonalSignatures_cocircuits _ _ _

/-- No element `e` can simultaneously lie in a positive circuit and a positive cocircuit of `O`. -/
theorem not_exists_isPositive_circuit_and_cocircuit {M : Matroid α} (O : M.Orientation) (e : α) :
    ¬ ((∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
        (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp)) := by
  rintro ⟨⟨C, hC, hCp, heC⟩, ⟨D, hD, hDp, heD⟩⟩
  refine not_exists_isCircuit_and_isCocircuit_colored_of_orthogonal (e := e)
    (R := M.E) (G := ∅) (W := ∅) (fun _ hC' _ hD' ↦ O.orthogonal_of_mem hC' hD')
    (disjoint_empty _) ⟨⟨C, hC, ?_, ?_, ?_⟩, ⟨D, hD, ?_, ?_, ?_⟩⟩
  · rwa [SignedSet.isPositive_iff_pos_eq_supp.mp hCp]
  · exact (O.isCircuit_of_mem hC).subset_ground.trans subset_union_left
  · exact fun x hx ↦ (SignedSet.isPositive_iff_pos_eq_supp.mp hCp) ▸ hx.1
  · rwa [SignedSet.isPositive_iff_pos_eq_supp.mp hDp]
  · exact (O.isCocircuit_of_mem hD).subset_ground.trans subset_union_left
  · exact fun x hx ↦ (SignedSet.isPositive_iff_pos_eq_supp.mp hDp) ▸ hx.1

/-- **Finite Oriented-Matroid Farkas Lemma** (negation-equivalence form): in any finite oriented
matroid `(M, O)`, an element `e ∈ M.E` lies in a positive circuit if and only if it does not lie
in any positive cocircuit. -/
theorem exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite {M : Matroid α}
    [M.Finite] (O : M.Orientation) {e : α} (he : e ∈ M.E) :
    (∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ↔
      ¬ (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp) := by
  refine ⟨fun hC hD ↦ O.not_exists_isPositive_circuit_and_cocircuit e ⟨hC, hD⟩, fun hnoD ↦ ?_⟩
  rcases exists_isCircuit_or_isCocircuit_colored_of_orthogonal O.isSignature_circuits
      O.isSignature_cocircuits (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD)
      (R := M.E) (G := ∅) (W := ∅) (by simp) he (disjoint_empty _) (disjoint_empty _)
      (disjoint_empty _) with
    ⟨C, hC, heC, -, hCRp⟩ | ⟨D, hD, heD, -, hDRp⟩
  · refine ⟨C, hC, ?_, C.pos_subset_supp heC⟩
    rw [SignedSet.isPositive_iff_pos_eq_supp]
    exact Subset.antisymm C.pos_subset_supp fun x hx ↦
      hCRp ⟨hx, (O.isCircuit_of_mem hC).subset_ground hx⟩
  · exfalso
    refine hnoD ⟨D, hD, ?_, D.pos_subset_supp heD⟩
    rw [SignedSet.isPositive_iff_pos_eq_supp]
    exact Subset.antisymm D.pos_subset_supp fun x hx ↦
      hDRp ⟨hx, (O.isCocircuit_of_mem hD).subset_ground hx⟩

/-- **Finite Oriented-Matroid Farkas Lemma** (exclusive-or form): in any finite oriented matroid
`(M, O)`, for every `e ∈ M.E`, either there is a positive circuit through `e` (and no positive
cocircuit through `e`) or there is a positive cocircuit through `e` (and no positive circuit
through `e`). -/
theorem exists_isPositive_circuit_xor_cocircuit_of_finite {M : Matroid α} [M.Finite]
    (O : M.Orientation) {e : α} (he : e ∈ M.E) :
    ((∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
        ¬ (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp)) ∨
      (¬ (∃ C ∈ O.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
        (∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp)) := by
  have hiff := O.exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite he
  by_cases hD : ∃ D ∈ O.cocircuits, D.IsPositive ∧ e ∈ D.supp
  · exact Or.inr ⟨fun hC ↦ hiff.mp hC hD, hD⟩
  · exact Or.inl ⟨hiff.mpr hD, hD⟩

/-- **Oriented Deletion**: deleting `F : Set α` from an orientation `O` of a finitary matroid
`M` yields an orientation `O.delete F` of `M ＼ F`. -/
def delete {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) : (M ＼ F).Orientation :=
  ofOrthogonalSignatures
    (delete_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).1
    (delete_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).2.1
    (delete_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).2.2

/-- Exact circuit characterization of oriented deletion:
`(O.delete F).circuits = {C ∈ O.circuits | Disjoint C.supp F}`. -/
theorem delete_circuits {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) :
    (O.delete F).circuits = {C ∈ O.circuits | Disjoint C.supp F} := rfl

@[simp]
theorem mem_delete_circuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α)
    {C : SignedSet α} : C ∈ (O.delete F).circuits ↔ C ∈ O.circuits ∧ Disjoint C.supp F :=
  Iff.rfl

/-- Exact cocircuit characterization of oriented deletion in `sdiff` form. -/
theorem delete_cocircuits {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) :
    (O.delete F).cocircuits =
      {D' : SignedSet α | (M ＼ F).IsCocircuit D'.supp ∧ ∃ D ∈ O.cocircuits, D' = D.sdiff F} :=
  ofOrthogonalSignatures_cocircuits _ _ _

@[simp]
theorem mem_delete_cocircuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α)
    {D' : SignedSet α} :
    D' ∈ (O.delete F).cocircuits ↔
      (M ＼ F).IsCocircuit D'.supp ∧ ∃ D ∈ O.cocircuits, D' = D.sdiff F := by
  rw [delete_cocircuits]; rfl

/-- Exact cocircuit characterization of oriented deletion in restriction form. -/
theorem delete_cocircuits_eq_restrict {M : Matroid α} [M.Finitary] (O : M.Orientation)
    (F : Set α) :
    (O.delete F).cocircuits =
      {D' : SignedSet α | ∃ D ∈ O.cocircuits,
        (M ＼ F).IsCocircuit (D.supp \ F) ∧ D' = D.restrict (M.E \ F)} := by
  ext D'; rw [mem_delete_cocircuits_iff]
  refine ⟨fun ⟨hD's, D, hD, hEq⟩ ↦ ⟨D, hD, ?_, ?_⟩, fun ⟨D, hD, hsupp, hEq⟩ ↦ ⟨?_, D, hD, ?_⟩⟩
  · rwa [hEq, SignedSet.supp_sdiff] at hD's
  · exact hEq.trans (sdiff_eq_restrict_compl_ground (O.isCocircuit_of_mem hD).subset_ground)
  · have h2 := (sdiff_eq_restrict_compl_ground
        (O.isCocircuit_of_mem hD).subset_ground (F := F)).symm
    rwa [hEq, h2, SignedSet.supp_sdiff]
  · exact hEq.trans (sdiff_eq_restrict_compl_ground (O.isCocircuit_of_mem hD).subset_ground).symm

/-- **Oriented Contraction**: contracting `F : Set α` from an orientation `O` of a finitary
matroid `M` yields an orientation `O.contract F` of `M ／ F`. -/
def contract {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) :
    (M ／ F).Orientation :=
  ofOrthogonalSignatures
    (contract_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).1
    (contract_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).2.1
    (contract_isSignature_and_orthogonal O.isSignature_circuits O.isSignature_cocircuits
      (fun _ hC _ hD ↦ O.orthogonal_of_mem hC hD) F).2.2

/-- Exact circuit characterization of oriented contraction in `sdiff` form. -/
theorem contract_circuits {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) :
    (O.contract F).circuits =
      {C' : SignedSet α | (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ O.circuits, C' = C.sdiff F} := rfl

@[simp]
theorem mem_contract_circuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α)
    {C' : SignedSet α} :
    C' ∈ (O.contract F).circuits ↔
      (M ／ F).IsCircuit C'.supp ∧ ∃ C ∈ O.circuits, C' = C.sdiff F := Iff.rfl

/-- Exact circuit characterization of oriented contraction in restriction form. -/
theorem contract_circuits_eq_restrict {M : Matroid α} [M.Finitary] (O : M.Orientation)
    (F : Set α) :
    (O.contract F).circuits =
      {C' : SignedSet α | ∃ C ∈ O.circuits,
        (M ／ F).IsCircuit (C.supp \ F) ∧ C' = C.restrict (M.E \ F)} := by
  ext C'; rw [mem_contract_circuits_iff]
  refine ⟨fun ⟨hC's, C, hC, hEq⟩ ↦ ⟨C, hC, ?_, ?_⟩, fun ⟨C, hC, hsupp, hEq⟩ ↦ ⟨?_, C, hC, ?_⟩⟩
  · rwa [hEq, SignedSet.supp_sdiff] at hC's
  · exact hEq.trans (sdiff_eq_restrict_compl_ground (O.isCircuit_of_mem hC).subset_ground)
  · have h2 := (sdiff_eq_restrict_compl_ground (O.isCircuit_of_mem hC).subset_ground (F := F)).symm
    rwa [hEq, h2, SignedSet.supp_sdiff]
  · exact hEq.trans (sdiff_eq_restrict_compl_ground (O.isCircuit_of_mem hC).subset_ground).symm

/-- Exact cocircuit characterization of oriented contraction:
`(O.contract F).cocircuits = {D ∈ O.cocircuits | Disjoint D.supp F}`. -/
theorem contract_cocircuits {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α) :
    (O.contract F).cocircuits = {D ∈ O.cocircuits | Disjoint D.supp F} :=
  ofOrthogonalSignatures_cocircuits _ _ _

@[simp]
theorem mem_contract_cocircuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) (F : Set α)
    {D : SignedSet α} : D ∈ (O.contract F).cocircuits ↔ D ∈ O.cocircuits ∧ Disjoint D.supp F := by
  rw [contract_cocircuits]; rfl

/-- Restriction reduction of the orthogonal circuit and cocircuit signatures of an orientation `O`
along `R ⊆ M.E`. -/
theorem restrict_isSignature_and_orthogonal {M : Matroid α} [M.Finitary] (O : M.Orientation)
    {R : Set α} (hR : R ⊆ M.E) :
    SignedSet.IsSignature {C | (M ↾ R).IsCircuit C} {C ∈ O.circuits | C.supp ⊆ R} ∧
      SignedSet.IsSignature {K | (M ↾ R).IsCocircuit K}
        {D' : SignedSet α | (M ↾ R).IsCocircuit D'.supp ∧ ∃ D ∈ O.cocircuits, D' = D.restrict R} ∧
      ∀ C ∈ {C ∈ O.circuits | C.supp ⊆ R},
        ∀ D' ∈ {D' : SignedSet α | (M ↾ R).IsCocircuit D'.supp ∧
          ∃ D ∈ O.cocircuits, D' = D.restrict R}, C.Orthogonal D' := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : {C ∈ O.circuits | C.supp ⊆ R} = (O.delete (M.E \ R)).circuits := by
      ext C; simp only [mem_delete_circuits_iff, mem_ofPred_eq, and_congr_right_iff]
      intro hC; have hCE := (O.isCircuit_of_mem hC).subset_ground
      rw [disjoint_left]
      exact ⟨fun h x hx h2 ↦ h2.2 (h hx), fun h x hx ↦ by_contra fun hxR ↦ h hx ⟨hCE hx, hxR⟩⟩
    rw [heq, ← M.delete_compl hR]; exact (O.delete (M.E \ R)).isSignature_circuits
  · have heq : {D' : SignedSet α | (M ↾ R).IsCocircuit D'.supp ∧
        ∃ D ∈ O.cocircuits, D' = D.restrict R} = (O.delete (M.E \ R)).cocircuits := by
      ext D'; rw [← M.delete_compl hR, mem_delete_cocircuits_iff]
      refine and_congr_right fun _ ↦ exists_congr fun D ↦ and_congr_right fun hD ↦ ?_
      rw [restrict_eq_sdiff_compl_ground (O.isCocircuit_of_mem hD).subset_ground]
    rw [heq, ← M.delete_compl hR]; exact (O.delete (M.E \ R)).isSignature_cocircuits
  · rintro C ⟨hC, hCR⟩ D' ⟨_, D, hD, rfl⟩
    rw [restrict_eq_sdiff_compl_ground (O.isCocircuit_of_mem hD).subset_ground]
    exact orthogonal_sdiff_of_disjoint
      (disjoint_left.mpr fun _ hxC hxS ↦ hxS.2 (hCR hxC)) (O.orthogonal_of_mem hC hD)

/-- **Oriented Restriction**: restricting an orientation `O` of a finitary matroid `M` to a
subset `R ⊆ M.E` yields an orientation `O.restrict hR` of `M ↾ R`. -/
def restrict {M : Matroid α} [M.Finitary] (O : M.Orientation) {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).Orientation :=
  ofOrthogonalSignatures
    (restrict_isSignature_and_orthogonal O hR).1
    (restrict_isSignature_and_orthogonal O hR).2.1
    (restrict_isSignature_and_orthogonal O hR).2.2

/-- Exact circuit characterization of oriented restriction:
`(O.restrict hR).circuits = {C ∈ O.circuits | C.supp ⊆ R}`. -/
theorem restrict_circuits {M : Matroid α} [M.Finitary] (O : M.Orientation) {R : Set α}
    (hR : R ⊆ M.E) : (O.restrict hR).circuits = {C ∈ O.circuits | C.supp ⊆ R} := rfl

@[simp]
theorem mem_restrict_circuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) {R : Set α}
    (hR : R ⊆ M.E) {C : SignedSet α} :
    C ∈ (O.restrict hR).circuits ↔ C ∈ O.circuits ∧ C.supp ⊆ R := Iff.rfl

/-- Exact cocircuit characterization of oriented restriction. -/
theorem restrict_cocircuits {M : Matroid α} [M.Finitary] (O : M.Orientation) {R : Set α}
    (hR : R ⊆ M.E) :
    (O.restrict hR).cocircuits =
      {D' : SignedSet α | (M ↾ R).IsCocircuit D'.supp ∧ ∃ D ∈ O.cocircuits, D' = D.restrict R} :=
  ofOrthogonalSignatures_cocircuits _ _ _

@[simp]
theorem mem_restrict_cocircuits_iff {M : Matroid α} [M.Finitary] (O : M.Orientation) {R : Set α}
    (hR : R ⊆ M.E) {D' : SignedSet α} :
    D' ∈ (O.restrict hR).cocircuits ↔
      (M ↾ R).IsCocircuit D'.supp ∧ ∃ D ∈ O.cocircuits, D' = D.restrict R := by
  rw [restrict_cocircuits]; rfl

end Orientation

end MintyAndMinors

/-! ### 4. Concrete Orientation and Farkas Witnesses -/

section Witnesses

variable {α : Type*}

/-- Canonical orientation of any free matroid `freeOn E` (having no circuits). -/
def Orientation.freeOn (E : Set α) : (Matroid.freeOn E).Orientation where
  circuits := ∅
  isSignature_circuits :=
    ⟨fun _ h ↦ h.elim,
      fun _ hC ↦ (hC.not_indep (freeOn_indep hC.subset_ground)).elim,
      fun _ h ↦ h.elim⟩
  circuit_elim := fun _ _ h ↦ h.elim

@[simp]
theorem Orientation.freeOn_circuits (E : Set α) : (Orientation.freeOn E).circuits = ∅ := rfl

private lemma univ_eq_of_encard_eq_three {C : Set (Fin 3)} (hC : C.encard = 3) : C = univ := by
  have hlt : ¬ C ⊂ (univ : Set (Fin 3)) := fun hss ↦ by
    have h := (Set.toFinite C).encard_lt_encard hss
    rw [hC, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
    exact lt_irrefl _ h
  exact (subset_univ C).eq_of_not_ssubset hlt

/-- Explicit orientation of the triangle matroid `unif 2 3` ($U_{2,3}$) with circuits
`{posOf univ, negOf univ}`. -/
def unifTwoThreeOrientation : (unif 2 3).Orientation where
  circuits := {SignedSet.posOf univ, SignedSet.negOf univ}
  isSignature_circuits := by
    refine ⟨?_, ?_, ?_⟩
    · rintro X (rfl | rfl)
      · exact ⟨unif_isCircuit_iff.mpr (by simp; norm_num), Or.inr rfl⟩
      · exact ⟨unif_isCircuit_iff.mpr (by simp; norm_num), Or.inl rfl⟩
    · intro C hC
      have hCu : C = univ := univ_eq_of_encard_eq_three (unif_isCircuit_iff.mp hC)
      exact ⟨hCu ▸ ⟨0, mem_univ 0⟩, SignedSet.posOf univ, Or.inl rfl, by simp [hCu]⟩
    · rintro X (rfl | rfl) Y (rfl | rfl) _
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr (neg_neg _).symm
      · exact Or.inl rfl
  circuit_elim := by
    rintro X Y (rfl | rfl) (rfl | rfl) hne hneg e _
    · exact (hne rfl).elim
    · exact (hneg rfl).elim
    · exact (hneg (neg_neg _).symm).elim
    · exact (hne rfl).elim

@[simp]
theorem unifTwoThreeOrientation_circuits :
    unifTwoThreeOrientation.circuits = {SignedSet.posOf univ, SignedSet.negOf univ} := rfl

/-- Farkas benchmark on `unif 2 3`: every element `e : Fin 3` lies in the positive circuit
`posOf univ` of `unifTwoThreeOrientation`, and no cocircuit is positive. -/
theorem unifTwoThreeOrientation_farkas_witness (e : Fin 3) :
    (∃ C ∈ unifTwoThreeOrientation.circuits, C.IsPositive ∧ e ∈ C.supp) ∧
      ¬ (∃ D ∈ unifTwoThreeOrientation.cocircuits, D.IsPositive ∧ e ∈ D.supp) := by
  have hC : ∃ C ∈ unifTwoThreeOrientation.circuits, C.IsPositive ∧ e ∈ C.supp :=
    ⟨SignedSet.posOf univ, Or.inl rfl, SignedSet.isPositive_posOf univ, by simp⟩
  exact ⟨hC,
    (unifTwoThreeOrientation.exists_isPositive_circuit_iff_not_exists_isPositive_cocircuit_of_finite
      (mem_univ e)).mp hC⟩

end Witnesses

end Matroid
