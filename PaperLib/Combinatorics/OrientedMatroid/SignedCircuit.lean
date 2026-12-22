module

public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Signed-Circuit Oriented Matroids and Anchored Fundamental Circuits

This module develops the signed-circuit axiomatization of finite oriented matroids via
`OrientedMatroid.SignedSet` and `OrientedMatroid.SignedMatroid` (axioms `(C1)`–`(C4)` of
Björner–Las Vergnas–Sturmfels–White–Ziegler, *Oriented Matroids*, 1999), constructs the underlying
unoriented matroid `SignedMatroid.toMatroid : Matroid α`, establishes the unique anchored
fundamental circuit `SignedMatroid.anchoredFundCircuit` together with its positive-support
characterization `SignedMatroid.anchoredFundCircuit_neg_eq_singleton_iff`, proves the
single-element basis exchange symmetric-difference characterization
`OrientedMatroid.symmDiff_ncard_eq_two_iff_exists_exchange`, and gives a concrete rank-`2` witness
on `Fin 3` ($U_{2,3}$).

## Main declarations

- `OrientedMatroid.SignedSet`, `OrientedMatroid.SignedSet.support`,
  `OrientedMatroid.SignedSet.empty`, `OrientedMatroid.SignedSet.instNeg`,
  `OrientedMatroid.SignedSet.instInvolutiveNeg`: signed sets with disjoint positive and negative
  parts, support, empty signed set, and involutive sign reversal.
- `OrientedMatroid.SignedMatroid`, `OrientedMatroid.SignedMatroid.isCircuit_neg_iff`,
  `OrientedMatroid.SignedMatroid.eq_or_eq_neg_of_support_eq`,
  `OrientedMatroid.SignedMatroid.eq_of_support_eq_of_mem_neg`: finite oriented matroids defined by
  signed circuits satisfying nontriviality `(C1)`, symmetry `(C2)`, incomparability `(C3)`, and
  weak circuit elimination `(C4)`.
- `OrientedMatroid.SignedMatroid.Indep`, `OrientedMatroid.SignedMatroid.indep_empty`,
  `OrientedMatroid.SignedMatroid.indep_subset`, `OrientedMatroid.SignedMatroid.indep_aug`,
  `OrientedMatroid.SignedMatroid.toMatroid`, `OrientedMatroid.SignedMatroid.toMatroid_ground`,
  `OrientedMatroid.SignedMatroid.toMatroid_indep_iff`,
  `OrientedMatroid.SignedMatroid.instFiniteToMatroid`,
  `OrientedMatroid.SignedMatroid.instRankFiniteToMatroid`,
  `OrientedMatroid.SignedMatroid.IsCircuit.toMatroid_isCircuit`,
  `OrientedMatroid.SignedMatroid.toMatroid_isCircuit_iff`: underlying unoriented matroid
  constructed via `IndepMatroid.ofFinite` together with its circuit identification.
- `OrientedMatroid.SignedMatroid.existsUnique_anchoredFundCircuit`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit_spec`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit_eq`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit_isCircuit`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit_support`,
  `OrientedMatroid.SignedMatroid.mem_neg_anchoredFundCircuit`,
  `OrientedMatroid.SignedMatroid.anchoredFundCircuit_neg_eq_singleton_iff`: unique signed
  fundamental circuit of `e ∈ M.E \ B` with respect to a basis `B`, anchored with `e` in its
  negative part, and positive-support characterization of `neg = {e}`.
- `OrientedMatroid.symmDiff_ncard_eq_two_iff_exists_exchange`: single-element basis exchange
  characterization of `(symmDiff B₁ B₂).ncard = 2`.
- `OrientedMatroid.uniformTwoThreeCircuit`, `OrientedMatroid.uniformTwoThreeSignedMatroid`,
  `OrientedMatroid.uniformTwoThreeSignedMatroid_toMatroid_eq`,
  `OrientedMatroid.uniformTwoThreeSignedMatroid_rank`,
  `OrientedMatroid.uniformTwoThreeSignedMatroid_anchoredFundCircuit_two`,
  `OrientedMatroid.uniformTwoThreeSignedMatroid_anchoredFundCircuit_one`: concrete rank-`2`
  signed-circuit oriented matroid witness on `Fin 3` ($U_{2,3}$).

## References

* Kristóf Bérczi, Benedek Nádor, *A note on embracing exchange sequences in oriented matroids*,
  arXiv:2511.14526 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrientedMatroid

/-! ### 1. Signed Sets -/

/-- A **signed set** on a type `α` consists of disjoint positive and negative subsets
`pos, neg : Set α`. -/
@[ext]
structure SignedSet (α : Type*) where
  /-- Positive part of the signed set. -/
  pos : Set α
  /-- Negative part of the signed set. -/
  neg : Set α
  /-- Disjointness of positive and negative parts. -/
  disjoint : Disjoint pos neg

namespace SignedSet

variable {α : Type*} {S T : SignedSet α} {x : α}

/-- Underlying support `S.pos ∪ S.neg` of a signed set `S`. -/
def support (S : SignedSet α) : Set α := S.pos ∪ S.neg

/-- Unfolded definition of `SignedSet.support`. -/
theorem support_def (S : SignedSet α) : S.support = S.pos ∪ S.neg := rfl

@[simp, grind =]
theorem mem_support_iff : x ∈ S.support ↔ x ∈ S.pos ∨ x ∈ S.neg := Iff.rfl

/-- The positive part of `S` is contained in its support. -/
theorem pos_subset_support (S : SignedSet α) : S.pos ⊆ S.support := Set.subset_union_left

/-- The negative part of `S` is contained in its support. -/
theorem neg_subset_support (S : SignedSet α) : S.neg ⊆ S.support := Set.subset_union_right

/-- Elements of `S.pos` cannot lie in `S.neg`. -/
theorem notMem_neg_of_mem_pos (hx : x ∈ S.pos) : x ∉ S.neg :=
  Set.disjoint_left.mp S.disjoint hx

/-- Elements of `S.neg` cannot lie in `S.pos`. -/
theorem notMem_pos_of_mem_neg (hx : x ∈ S.neg) : x ∉ S.pos :=
  Set.disjoint_right.mp S.disjoint hx

/-- Removing `S.pos` from `S.support` leaves `S.neg`. -/
@[simp, grind =]
theorem support_sdiff_pos (S : SignedSet α) : S.support \ S.pos = S.neg := by
  ext x
  simp only [Set.mem_sdiff, mem_support_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn, fun h ↦ ⟨Or.inr h, notMem_pos_of_mem_neg h⟩⟩

/-- Removing `S.neg` from `S.support` leaves `S.pos`. -/
@[simp, grind =]
theorem support_sdiff_neg (S : SignedSet α) : S.support \ S.neg = S.pos := by
  ext x
  simp only [Set.mem_sdiff, mem_support_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨Or.inl h, notMem_neg_of_mem_pos h⟩⟩

/-- The empty signed set `(∅, ∅)`. -/
def empty : SignedSet α where
  pos := ∅
  neg := ∅
  disjoint := disjoint_bot_left

/-- Canonical `Inhabited` instance on `SignedSet α` given by `SignedSet.empty`. -/
instance instInhabited : Inhabited (SignedSet α) := ⟨empty⟩

/-- Unfolded definition of `SignedSet.empty`. -/
theorem empty_def : (empty : SignedSet α) = ⟨∅, ∅, disjoint_bot_left⟩ := rfl

@[simp, grind =]
theorem empty_pos : (empty : SignedSet α).pos = ∅ := rfl

@[simp, grind =]
theorem empty_neg : (empty : SignedSet α).neg = ∅ := rfl

@[simp, grind =]
theorem empty_support : (empty : SignedSet α).support = ∅ := by
  simp [support_def]

@[simp, grind =]
theorem support_eq_empty_iff : S.support = ∅ ↔ S = empty := by
  constructor
  · intro h
    ext x <;> simp only [empty_pos, empty_neg, Set.mem_empty_iff_false, iff_false]
    · exact fun hx ↦ Set.notMem_empty x (h ▸ Or.inl hx)
    · exact fun hx ↦ Set.notMem_empty x (h ▸ Or.inr hx)
  · rintro rfl
    exact empty_support

/-- A signed set has nonempty support iff it is not `SignedSet.empty`. -/
theorem support_nonempty_iff : S.support.Nonempty ↔ S ≠ empty := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, support_eq_empty_iff]

/-- Sign reversal `-S = (S.neg, S.pos)` on signed sets. -/
instance instNeg : Neg (SignedSet α) where
  neg S := ⟨S.neg, S.pos, S.disjoint.symm⟩

/-- Unfolded definition of negation on `SignedSet`. -/
theorem neg_def (S : SignedSet α) : -S = ⟨S.neg, S.pos, S.disjoint.symm⟩ := rfl

@[simp, grind =]
theorem neg_pos (S : SignedSet α) : (-S).pos = S.neg := rfl

@[simp, grind =]
theorem neg_neg_eq_pos (S : SignedSet α) : (-S).neg = S.pos := rfl

@[simp, grind =]
theorem support_neg (S : SignedSet α) : (-S).support = S.support := by
  simp only [support_def, neg_pos, neg_neg_eq_pos, Set.union_comm]

/-- Sign reversal on `SignedSet α` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg (SignedSet α) where
  neg_neg S := by ext <;> rfl

@[simp, grind =]
theorem neg_empty : -(empty : SignedSet α) = empty := by
  ext <;> rfl

@[simp]
theorem neg_eq_empty_iff : -S = empty ↔ S = empty := by
  rw [← support_eq_empty_iff, support_neg, support_eq_empty_iff]

/-- If `x` lies in the positive parts of both `S` and `T`, then `S ≠ -T`. -/
theorem ne_neg_of_mem_pos (hxS : x ∈ S.pos) (hxT : x ∈ T.pos) : S ≠ -T := by
  intro h
  rw [h, neg_pos] at hxS
  exact notMem_neg_of_mem_pos hxT hxS

/-- If `x` lies in the negative parts of both `S` and `T`, then `S ≠ -T`. -/
theorem ne_neg_of_mem_neg (hxS : x ∈ S.neg) (hxT : x ∈ T.neg) : S ≠ -T := by
  intro h
  rw [h, neg_neg_eq_pos] at hxS
  exact notMem_pos_of_mem_neg hxT hxS

end SignedSet

/-! ### 2. Signed-Circuit Oriented Matroids -/

/-- A finite **oriented matroid** presented via its collection of signed circuits `IsCircuit`
satisfying nontriviality `(C1)`, symmetry `(C2)`, incomparability `(C3)`, and weak circuit
elimination `(C4)`. -/
@[ext]
structure SignedMatroid (α : Type*) where
  /-- Ground set of the oriented matroid. -/
  E : Set α
  /-- Finiteness of the ground set. -/
  finite_ground : E.Finite
  /-- Signed circuit predicate. -/
  IsCircuit : SignedSet α → Prop
  /-- Every signed circuit has support inside the ground set. -/
  subset_ground : ∀ ⦃C : SignedSet α⦄, IsCircuit C → C.support ⊆ E
  /-- `(C1)` Nontriviality: the empty signed set is not a circuit. -/
  not_isCircuit_empty : ¬ IsCircuit SignedSet.empty
  /-- `(C2)` Symmetry: negation of a signed circuit is a signed circuit. -/
  isCircuit_neg : ∀ ⦃C : SignedSet α⦄, IsCircuit C → IsCircuit (-C)
  /-- `(C3)` Incomparability: nested circuit supports imply equality up to sign. -/
  eq_or_eq_neg_of_subset : ∀ ⦃C₁ C₂ : SignedSet α⦄,
    IsCircuit C₁ → IsCircuit C₂ → C₁.support ⊆ C₂.support → C₁ = C₂ ∨ C₁ = -C₂
  /-- `(C4)` Weak circuit elimination. -/
  circuit_elim : ∀ ⦃C₁ C₂ : SignedSet α⦄ ⦃e : α⦄,
    IsCircuit C₁ → IsCircuit C₂ → C₁ ≠ -C₂ → e ∈ C₁.pos → e ∈ C₂.neg →
    ∃ C₃ : SignedSet α, IsCircuit C₃ ∧
      C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e}

namespace SignedMatroid

section CircuitBasic

variable {α : Type*} {M : SignedMatroid α} {C C₁ C₂ : SignedSet α} {e : α}

/-- Negation invariance for signed circuits: `-C` is a signed circuit iff `C` is. -/
@[simp, grind =]
theorem isCircuit_neg_iff : M.IsCircuit (-C) ↔ M.IsCircuit C :=
  ⟨fun h ↦ by simpa using M.isCircuit_neg h, fun h ↦ M.isCircuit_neg h⟩

/-- Every signed circuit has nonempty support. -/
theorem IsCircuit.support_nonempty (hC : M.IsCircuit C) : C.support.Nonempty :=
  SignedSet.support_nonempty_iff.mpr fun h ↦ M.not_isCircuit_empty (h ▸ hC)

/-- Two signed circuits with equal support agree up to sign. -/
theorem eq_or_eq_neg_of_support_eq (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂)
    (hsupp : C₁.support = C₂.support) : C₁ = C₂ ∨ C₁ = -C₂ :=
  M.eq_or_eq_neg_of_subset h₁ h₂ hsupp.subset

/-- Two signed circuits with equal support that share an element in their negative parts are
equal. -/
theorem eq_of_support_eq_of_mem_neg (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂)
    (hsupp : C₁.support = C₂.support) (he₁ : e ∈ C₁.neg) (he₂ : e ∈ C₂.neg) : C₁ = C₂ :=
  (eq_or_eq_neg_of_support_eq h₁ h₂ hsupp).resolve_right
    (SignedSet.ne_neg_of_mem_neg he₁ he₂)

/-- Two signed circuits with equal support that share an element in their positive parts are
equal. -/
theorem eq_of_support_eq_of_mem_pos (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂)
    (hsupp : C₁.support = C₂.support) (he₁ : e ∈ C₁.pos) (he₂ : e ∈ C₂.pos) : C₁ = C₂ :=
  (eq_or_eq_neg_of_support_eq h₁ h₂ hsupp).resolve_right
    (SignedSet.ne_neg_of_mem_pos he₁ he₂)

end CircuitBasic

/-! ### 3. Underlying Unoriented Matroid -/

section UnderlyingMatroid

variable {α : Type*} {M : SignedMatroid α} {I J : Set α}

/-- Independence predicate of the underlying unoriented matroid of `M`: subsets of `M.E`
containing the support of no signed circuit of `M`. -/
def Indep (M : SignedMatroid α) (I : Set α) : Prop :=
  I ⊆ M.E ∧ ∀ C : SignedSet α, M.IsCircuit C → ¬ C.support ⊆ I

/-- Unfolded definition of `SignedMatroid.Indep`. -/
theorem indep_def (M : SignedMatroid α) (I : Set α) :
    M.Indep I = (I ⊆ M.E ∧ ∀ C : SignedSet α, M.IsCircuit C → ¬ C.support ⊆ I) := rfl

/-- Logical characterization of `SignedMatroid.Indep`. -/
theorem indep_iff :
    M.Indep I ↔ I ⊆ M.E ∧ ∀ C : SignedSet α, M.IsCircuit C → ¬ C.support ⊆ I := Iff.rfl

/-- The empty set is independent in `M`. -/
theorem indep_empty (M : SignedMatroid α) : M.Indep ∅ :=
  ⟨Set.empty_subset M.E, fun _ hC hsub ↦ M.not_isCircuit_empty
    ((SignedSet.support_eq_empty_iff.mp (Set.subset_empty_iff.mp hsub)) ▸ hC)⟩

/-- Subsets of independent sets in `M` are independent. -/
theorem indep_subset (M : SignedMatroid α) (hJ : M.Indep J) (hIJ : I ⊆ J) : M.Indep I :=
  ⟨hIJ.trans hJ.1, fun C hC hCI ↦ hJ.2 C hC (hCI.trans hIJ)⟩

private lemma exists_circuit_of_subset_ground_not_indep {M : SignedMatroid α} {X : Set α}
    (hXE : X ⊆ M.E) (hX : ¬ M.Indep X) :
    ∃ C : SignedSet α, M.IsCircuit C ∧ C.support ⊆ X := by
  classical
  rw [indep_iff] at hX
  push Not at hX
  exact hX hXE

private lemma exists_circuit_pos_of_mem_insert {M : SignedMatroid α} {K : Set α} {e : α}
    (hK : M.Indep K) (heE : e ∈ M.E) (hn : ¬ M.Indep (insert e K)) :
    ∃ C : SignedSet α, M.IsCircuit C ∧ C.support ⊆ insert e K ∧ e ∈ C.pos := by
  obtain ⟨C, hC, hsub⟩ := exists_circuit_of_subset_ground_not_indep (Set.insert_subset heE hK.1) hn
  have heC : e ∈ C.support := by
    by_contra henot
    exact hK.2 C hC ((Set.subset_insert_iff_of_notMem henot).mp hsub)
  rcases heC with hepos | heneg
  · exact ⟨C, hC, hsub, hepos⟩
  · exact ⟨-C, M.isCircuit_neg hC, by simpa using hsub, heneg⟩

/-- Independent-set augmentation property proved directly from `(C1)`–`(C4)` by maximizing
`(K ∩ I).ncard` among independent subsets `K ⊆ I ∪ J` strictly larger than `I`. -/
theorem indep_aug (M : SignedMatroid α) {I J : Set α} (hI : M.Indep I) (hJ : M.Indep J)
    (hcard : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ M.Indep (insert e I) := by
  classical
  have hIJfin : (I ∪ J).Finite := M.finite_ground.subset (Set.union_subset hI.1 hJ.1)
  have hIfin : I.Finite := hIJfin.subset Set.subset_union_left
  let S : Set (Set α) := {K : Set α | M.Indep K ∧ K ⊆ I ∪ J ∧ I.ncard < K.ncard}
  have hSfin : S.Finite := hIJfin.finite_subsets.subset fun _ hK ↦ hK.2.1
  have hSne : hSfin.toFinset.Nonempty :=
    ⟨J, hSfin.mem_toFinset.mpr ⟨hJ, Set.subset_union_right, hcard⟩⟩
  obtain ⟨K, hKS, hKmax⟩ := hSfin.toFinset.exists_max_image (fun K ↦ (K ∩ I).ncard) hSne
  obtain ⟨hK_ind, hK_sub, hK_lt⟩ := hSfin.mem_toFinset.mp hKS
  have hKfin : K.Finite := hIJfin.subset hK_sub
  by_cases hIK : I ⊆ K
  · have hnKI : ¬ K ⊆ I := fun hKI ↦
      hK_lt.not_ge (Set.ncard_le_ncard hKI hIfin)
    obtain ⟨e, heK, heI⟩ := Set.not_subset.mp hnKI
    have heJ : e ∈ J := (hK_sub heK).resolve_left heI
    exact ⟨e, heJ, heI, M.indep_subset hK_ind (Set.insert_subset heK hIK)⟩
  · obtain ⟨e, heI, heK⟩ := Set.not_subset.mp hIK
    have heE : e ∈ M.E := hI.1 heI
    have hn_ins : ¬ M.Indep (insert e K) := by
      intro h_ins
      have h_mem : insert e K ∈ hSfin.toFinset :=
        hSfin.mem_toFinset.mpr ⟨h_ins, Set.insert_subset (Set.subset_union_left heI) hK_sub,
          hK_lt.trans (by rw [Set.ncard_insert_of_notMem heK hKfin]; exact Nat.lt_succ_self _)⟩
      have h_le := hKmax (insert e K) h_mem
      have h_inter : (insert e K) ∩ I = insert e (K ∩ I) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨fun ⟨hx, hxI⟩ ↦ hx.elim Or.inl fun hxK ↦ Or.inr ⟨hxK, hxI⟩, ?_⟩
        rintro (rfl | ⟨hxK, hxI⟩)
        · exact ⟨Or.inl rfl, heI⟩
        · exact ⟨Or.inr hxK, hxI⟩
      have heKI : e ∉ K ∩ I := fun h ↦ heK h.1
      rw [h_inter, Set.ncard_insert_of_notMem heKI (hKfin.inter_of_left I)] at h_le
      omega
    obtain ⟨C₁, hC₁, hC₁_sub, heC₁⟩ := exists_circuit_pos_of_mem_insert hK_ind heE hn_ins
    have hnC₁I : ¬ C₁.support ⊆ I := fun hsub ↦ hI.2 C₁ hC₁ hsub
    obtain ⟨f, hfC₁, hfI⟩ := Set.not_subset.mp hnC₁I
    have hfe : f ≠ e := fun h ↦ hfI (h ▸ heI)
    have hfK : f ∈ K := (Set.mem_insert_iff.mp (hC₁_sub hfC₁)).resolve_left hfe
    let K' : Set α := insert e (K \ {f})
    have hK'_sub : K' ⊆ I ∪ J :=
      Set.insert_subset (Set.subset_union_left heI) (Set.sdiff_subset.trans hK_sub)
    have hK_pos : 0 < K.ncard := Set.ncard_pos hKfin |>.mpr ⟨f, hfK⟩
    have hK'_card : K'.ncard = K.ncard := by
      have heKs : e ∉ K \ {f} := fun h ↦ heK h.1
      rw [Set.ncard_insert_of_notMem heKs hKfin.sdiff, Set.ncard_sdiff_singleton_of_mem hfK]
      omega
    have hnK' : ¬ M.Indep K' := by
      intro hK'_ind
      have h_mem : K' ∈ hSfin.toFinset :=
        hSfin.mem_toFinset.mpr ⟨hK'_ind, hK'_sub, hK'_card.symm ▸ hK_lt⟩
      have h_le := hKmax K' h_mem
      have h_inter : K' ∩ I = insert e (K ∩ I) := by
        ext x
        simp only [K', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hx, hxI⟩ ↦ hx.elim Or.inl fun ⟨hxK, _⟩ ↦ Or.inr ⟨hxK, hxI⟩, ?_⟩
        rintro (rfl | ⟨hxK, hxI⟩)
        · exact ⟨Or.inl rfl, heI⟩
        · exact ⟨Or.inr ⟨hxK, fun hxf ↦ hfI (hxf ▸ hxI)⟩, hxI⟩
      have heKI : e ∉ K ∩ I := fun h ↦ heK h.1
      rw [h_inter, Set.ncard_insert_of_notMem heKI (hKfin.inter_of_left I)] at h_le
      omega
    have hKf_ind : M.Indep (K \ {f}) := M.indep_subset hK_ind Set.sdiff_subset
    obtain ⟨C₂', hC₂', hC₂'_sub, heC₂'⟩ := exists_circuit_pos_of_mem_insert hKf_ind heE hnK'
    let C₂ := -C₂'
    have hC₂ : M.IsCircuit C₂ := M.isCircuit_neg hC₂'
    have hC₂_sub : C₂.support ⊆ K' := by simpa [C₂] using hC₂'_sub
    have heC₂ : e ∈ C₂.neg := by simpa [C₂] using heC₂'
    have hne : C₁ ≠ -C₂ := by
      intro h
      have hfC₂ : f ∈ C₂.support := by
        have hf_neg : f ∈ (-C₂).support := h ▸ hfC₁
        simpa using hf_neg
      have hfK' := hC₂_sub hfC₂
      simp only [K', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        not_true_eq_false, and_false, or_false] at hfK'
      exact hfe hfK'
    obtain ⟨C₃, hC₃, hC₃_pos, hC₃_neg⟩ := M.circuit_elim hC₁ hC₂ hne heC₁ heC₂
    have hC₃_sub : C₃.support ⊆ K := by
      intro x hx
      have hsub_ins : (C₁.support ∪ C₂.support) \ {e} ⊆ K := by
        intro y ⟨hy, hye⟩
        have hy_ins : y ∈ insert e K := hy.elim (fun h ↦ hC₁_sub h)
          (fun h ↦ (Set.insert_subset_insert Set.sdiff_subset) (hC₂_sub h))
        exact (Set.mem_insert_iff.mp hy_ins).resolve_left hye
      refine hsub_ins ⟨?_, ?_⟩
      · rcases hx with hxpos | hxneg
        · have hx12 := (hC₃_pos hxpos).1
          exact hx12.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
        · have hx12 := (hC₃_neg hxneg).1
          exact hx12.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))
      · rcases hx with hxpos | hxneg
        · exact (hC₃_pos hxpos).2
        · exact (hC₃_neg hxneg).2
    exact False.elim (hK_ind.2 C₃ hC₃ hC₃_sub)

/-- Underlying unoriented `Matroid α` of a signed-circuit oriented matroid `M`. -/
def toMatroid (M : SignedMatroid α) : Matroid α :=
  (IndepMatroid.ofFinite M.finite_ground M.Indep M.indep_empty
    (fun _ _ hJ hIJ ↦ M.indep_subset hJ hIJ)
    (fun _ _ hI hJ hcard ↦ M.indep_aug hI hJ hcard) (fun _ hI ↦ hI.1)).matroid

/-- Unfolded definition of `SignedMatroid.toMatroid`. -/
theorem toMatroid_def (M : SignedMatroid α) :
    M.toMatroid = (IndepMatroid.ofFinite M.finite_ground M.Indep M.indep_empty
      (fun _ _ hJ hIJ ↦ M.indep_subset hJ hIJ)
      (fun _ _ hI hJ hcard ↦ M.indep_aug hI hJ hcard) (fun _ hI ↦ hI.1)).matroid := rfl

/-- The ground set of `M.toMatroid` equals `M.E`. -/
@[simp, grind =]
theorem toMatroid_ground (M : SignedMatroid α) : M.toMatroid.E = M.E := rfl

/-- Independence in `M.toMatroid` agrees with `M.Indep`. -/
@[simp, grind =]
theorem toMatroid_indep_iff (M : SignedMatroid α) {I : Set α} :
    M.toMatroid.Indep I ↔ M.Indep I := Iff.rfl

/-- The underlying unoriented matroid `M.toMatroid` is finite. -/
instance instFiniteToMatroid (M : SignedMatroid α) : M.toMatroid.Finite :=
  ⟨M.finite_ground⟩

/-- The underlying unoriented matroid `M.toMatroid` has finite rank. -/
instance instRankFiniteToMatroid (M : SignedMatroid α) : M.toMatroid.RankFinite :=
  inferInstance

/-- The support `C.support` of every signed circuit `C` of `M` is an unoriented circuit of
`M.toMatroid`. -/
theorem IsCircuit.toMatroid_isCircuit {C : SignedSet α} (hC : M.IsCircuit C) :
    M.toMatroid.IsCircuit C.support := by
  rw [Matroid.isCircuit_iff_minimal_not_indep (M.subset_ground hC)]
  refine ⟨fun hI ↦ hI.2 C hC Set.Subset.rfl, fun D hD hDC ↦ ?_⟩
  obtain ⟨C', hC', hC'D⟩ := exists_circuit_of_subset_ground_not_indep
    (hDC.trans (M.subset_ground hC)) hD
  rcases M.eq_or_eq_neg_of_subset hC' hC (hC'D.trans hDC) with rfl | rfl
  · exact hC'D
  · simpa using hC'D

/-- A subset `S : Set α` is an unoriented circuit of `M.toMatroid` iff `S = C.support` for some
signed circuit `C` of `M`. -/
theorem toMatroid_isCircuit_iff {S : Set α} :
    M.toMatroid.IsCircuit S ↔ ∃ C : SignedSet α, M.IsCircuit C ∧ C.support = S := by
  constructor
  · intro hS
    have hnot : ¬ M.Indep S := hS.not_indep
    obtain ⟨C, hC, hCS⟩ := exists_circuit_of_subset_ground_not_indep hS.subset_ground hnot
    exact ⟨C, hC, hS.eq_of_dep_subset hC.toMatroid_isCircuit.dep hCS⟩
  · rintro ⟨C, hC, rfl⟩
    exact hC.toMatroid_isCircuit

end UnderlyingMatroid

/-! ### 4. Anchored Fundamental Circuits -/

section AnchoredFundCircuit

variable {α : Type*} {M : SignedMatroid α} {B : Set α} {e : α}

/-- Given a basis `B` of `M.toMatroid` and `e ∈ M.E \ B`, there exists a unique signed circuit `C`
of `M` whose support lies in `insert e B` and which satisfies `e ∈ C.neg`. -/
theorem existsUnique_anchoredFundCircuit (M : SignedMatroid α) {e : α} {B : Set α}
    (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B) :
    ∃! C : SignedSet α, M.IsCircuit C ∧ C.support ⊆ insert e B ∧ e ∈ C.neg := by
  have hfc : M.toMatroid.IsCircuit (M.toMatroid.fundCircuit e B) :=
    hB.fundCircuit_isCircuit he.1 he.2
  obtain ⟨C₀, hC₀, hC₀supp⟩ := toMatroid_isCircuit_iff.mp hfc
  have heC₀ : e ∈ C₀.support := hC₀supp ▸ M.toMatroid.mem_fundCircuit e B
  have hex : ∃ C : SignedSet α, M.IsCircuit C ∧ C.support ⊆ insert e B ∧ e ∈ C.neg := by
    rcases heC₀ with hepos | heneg
    · refine ⟨-C₀, M.isCircuit_neg hC₀, ?_, hepos⟩
      rw [SignedSet.support_neg, hC₀supp]
      exact M.toMatroid.fundCircuit_subset_insert e B
    · exact ⟨C₀, hC₀, hC₀supp ▸ M.toMatroid.fundCircuit_subset_insert e B, heneg⟩
  obtain ⟨C, hC, hCsub, heC⟩ := hex
  refine ⟨C, ⟨hC, hCsub, heC⟩, fun C' ⟨hC', hC'sub, heC'⟩ ↦ ?_⟩
  have hsupp₁ : C'.support = M.toMatroid.fundCircuit e B :=
    hC'.toMatroid_isCircuit.eq_fundCircuit_of_subset hB.indep hC'sub
  have hsupp₂ : C.support = M.toMatroid.fundCircuit e B :=
    hC.toMatroid_isCircuit.eq_fundCircuit_of_subset hB.indep hCsub
  exact eq_of_support_eq_of_mem_neg hC' hC (hsupp₁.trans hsupp₂.symm) heC' heC

/-- The **anchored fundamental circuit** of `e` with respect to a basis `B` in `M`: when
`M.toMatroid.IsBase B` and `e ∈ M.E \ B`, the unique signed circuit supported in `insert e B`
with `e` in its negative part; otherwise `SignedSet.empty`. -/
noncomputable def anchoredFundCircuit (M : SignedMatroid α) (e : α) (B : Set α) : SignedSet α :=
  @dite _ (M.toMatroid.IsBase B ∧ e ∈ M.E \ B) (Classical.propDecidable _)
    (fun h ↦ (M.existsUnique_anchoredFundCircuit h.1 h.2).choose)
    (fun _ ↦ SignedSet.empty)

/-- Unfolded definition of `SignedMatroid.anchoredFundCircuit`. -/
theorem anchoredFundCircuit_def (M : SignedMatroid α) (e : α) (B : Set α) :
    M.anchoredFundCircuit e B =
      @dite _ (M.toMatroid.IsBase B ∧ e ∈ M.E \ B) (Classical.propDecidable _)
        (fun h ↦ (M.existsUnique_anchoredFundCircuit h.1 h.2).choose)
        (fun _ ↦ SignedSet.empty) := rfl

/-- Defining specification of `M.anchoredFundCircuit e B` when `B` is a basis and `e ∈ M.E \ B`. -/
theorem anchoredFundCircuit_spec (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B) :
    M.IsCircuit (M.anchoredFundCircuit e B) ∧
      (M.anchoredFundCircuit e B).support ⊆ insert e B ∧
      e ∈ (M.anchoredFundCircuit e B).neg := by
  rw [anchoredFundCircuit_def, dite_eq_left ⟨hB, he⟩]
  exact (M.existsUnique_anchoredFundCircuit hB he).choose_spec.1

/-- Uniqueness characterization of `M.anchoredFundCircuit e B` for any signed circuit supported in
`insert e B` containing `e` in its negative part. -/
theorem anchoredFundCircuit_eq {C : SignedSet α} (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B)
    (hC : M.IsCircuit C) (hsub : C.support ⊆ insert e B) (heC : e ∈ C.neg) :
    M.anchoredFundCircuit e B = C := by
  rw [anchoredFundCircuit_def, dite_eq_left ⟨hB, he⟩]
  exact ((M.existsUnique_anchoredFundCircuit hB he).choose_spec.2 C ⟨hC, hsub, heC⟩).symm

/-- When `B` is a basis and `e ∈ M.E \ B`, `M.anchoredFundCircuit e B` is a signed circuit. -/
theorem anchoredFundCircuit_isCircuit (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B) :
    M.IsCircuit (M.anchoredFundCircuit e B) :=
  (M.anchoredFundCircuit_spec hB he).1

/-- When `B` is a basis and `e ∈ M.E \ B`, the support of `M.anchoredFundCircuit e B` equals the
unoriented fundamental circuit `M.toMatroid.fundCircuit e B`. -/
theorem anchoredFundCircuit_support (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B) :
    (M.anchoredFundCircuit e B).support = M.toMatroid.fundCircuit e B :=
  (M.anchoredFundCircuit_isCircuit hB he).toMatroid_isCircuit.eq_fundCircuit_of_subset
    hB.indep (M.anchoredFundCircuit_spec hB he).2.1

/-- When `B` is a basis and `e ∈ M.E \ B`, `e` belongs to `(M.anchoredFundCircuit e B).neg`. -/
theorem mem_neg_anchoredFundCircuit (hB : M.toMatroid.IsBase B) (he : e ∈ M.E \ B) :
    e ∈ (M.anchoredFundCircuit e B).neg :=
  (M.anchoredFundCircuit_spec hB he).2.2

/-- Outside the domain `M.toMatroid.IsBase B ∧ e ∈ M.E \ B`, `M.anchoredFundCircuit e B` equals
`SignedSet.empty`. -/
theorem anchoredFundCircuit_eq_empty_of_not (h : ¬ (M.toMatroid.IsBase B ∧ e ∈ M.E \ B)) :
    M.anchoredFundCircuit e B = SignedSet.empty := by
  rw [anchoredFundCircuit_def, dite_eq_right h]

/-- Positive-support characterization of `(M.anchoredFundCircuit e B).neg = {e}`: the negative part
of `M.anchoredFundCircuit e B` equals `{e}` if and only if `B` is a basis of `M.toMatroid`,
`e ∈ M.E \ B`, and every element of `(M.anchoredFundCircuit e B).support` distinct from `e` belongs
to `(M.anchoredFundCircuit e B).pos`. -/
@[grind =]
theorem anchoredFundCircuit_neg_eq_singleton_iff :
    (M.anchoredFundCircuit e B).neg = {e} ↔
      M.toMatroid.IsBase B ∧ e ∈ M.E \ B ∧
        ∀ x ∈ (M.anchoredFundCircuit e B).support, x ≠ e →
          x ∈ (M.anchoredFundCircuit e B).pos := by
  constructor
  · intro hneg
    have hdom : M.toMatroid.IsBase B ∧ e ∈ M.E \ B := by
      by_contra hnot
      rw [M.anchoredFundCircuit_eq_empty_of_not hnot, SignedSet.empty_neg] at hneg
      exact (Set.singleton_nonempty e).ne_empty hneg.symm
    refine ⟨hdom.1, hdom.2, fun x hx hxe ↦ ?_⟩
    rcases hx with hxpos | hxneg
    · exact hxpos
    · rw [hneg] at hxneg
      exact False.elim (hxe hxneg)
  · intro h
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨M.mem_neg_anchoredFundCircuit h.1 h.2.1, fun x hx ↦ ?_⟩
    by_contra hxe
    exact SignedSet.notMem_neg_of_mem_pos
      (h.2.2 x (SignedSet.neg_subset_support _ hx) hxe) hx

end AnchoredFundCircuit

end SignedMatroid

/-! ### 5. Single-Element Basis Exchanges and Concrete Rank-2 Witness -/

section BasisExchangeSymmDiff

variable {α : Type*}

/-- For any two bases `B₁` and `B₂` of a matroid `N`, `(symmDiff B₁ B₂).ncard = 2` holds iff `B₂`
is obtained from `B₁` by a single-element exchange `B₂ = insert y (B₁ \ {x})` with `x ∈ B₁ \ B₂`
and `y ∈ B₂ \ B₁`. -/
theorem symmDiff_ncard_eq_two_iff_exists_exchange {N : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : N.IsBase B₁) (hB₂ : N.IsBase B₂) :
    (symmDiff B₁ B₂).ncard = 2 ↔
      ∃ x ∈ B₁ \ B₂, ∃ y ∈ B₂ \ B₁, B₂ = insert y (B₁ \ {x}) := by
  classical
  constructor
  · intro h2
    have hfin : (symmDiff B₁ B₂).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hfin₁ : (B₁ \ B₂).Finite := hfin.subset Set.subset_union_left
    have hfin₂ : (B₂ \ B₁).Finite := hfin.subset Set.subset_union_right
    have hunion : (B₁ \ B₂).ncard + (B₂ \ B₁).ncard = (symmDiff B₁ B₂).ncard := by
      rw [Set.symmDiff_def, Set.ncard_union_eq _ hfin₁ hfin₂]
      exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1
    have heq_enc : (B₁ \ B₂).encard = (B₂ \ B₁).encard :=
      N.isBase_exchange.encard_sdiff_eq hB₁ hB₂
    have heq_nc : (B₁ \ B₂).ncard = (B₂ \ B₁).ncard := by
      rw [← Nat.cast_inj (R := ℕ∞), hfin₁.cast_ncard_eq, hfin₂.cast_ncard_eq, heq_enc]
    have h1 : (B₁ \ B₂).ncard = 1 := by omega
    have h2' : (B₂ \ B₁).ncard = 1 := by omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h2'
    refine ⟨x, hx ▸ Set.mem_singleton x, y, hy ▸ Set.mem_singleton y, ?_⟩
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hz₂
      by_cases hz₁ : z ∈ B₁
      · refine Or.inr ⟨hz₁, fun hzx ↦ ?_⟩
        have hz_sdiff : z ∈ B₁ \ B₂ := hzx ▸ (hx ▸ Set.mem_singleton x)
        exact hz_sdiff.2 hz₂
      · refine Or.inl ?_
        have hz_sdiff : z ∈ B₂ \ B₁ := ⟨hz₂, hz₁⟩
        rw [hy] at hz_sdiff
        exact hz_sdiff
    · rintro (rfl | ⟨hz₁, hzx⟩)
      · exact (hy ▸ Set.mem_singleton z).1
      · by_contra hz₂
        have hz_sdiff : z ∈ B₁ \ B₂ := ⟨hz₁, hz₂⟩
        rw [hx] at hz_sdiff
        exact hzx hz_sdiff
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx.1)
    have hsymm : symmDiff B₁ (insert y (B₁ \ {x})) = {x, y} := by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hzx : z = x
      · subst hzx
        simp [hx.1, hxy]
      · by_cases hzy : z = y
        · subst hzy
          simp [hy.2]
        · simp [hzx, hzy]
    rw [hsymm, Set.ncard_pair hxy]

end BasisExchangeSymmDiff

section RankTwoWitness

/-- Canonical signed circuit `({0, 1}, {2})` of the uniform rank-`2` oriented matroid on
`Fin 3`. -/
def uniformTwoThreeCircuit : SignedSet (Fin 3) where
  pos := {0, 1}
  neg := {2}
  disjoint := by
    rw [Set.disjoint_left]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> decide

/-- Unfolded definition of `OrientedMatroid.uniformTwoThreeCircuit`. -/
theorem uniformTwoThreeCircuit_def :
    uniformTwoThreeCircuit =
      ⟨{0, 1}, {2}, by
        rw [Set.disjoint_left]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> decide⟩ := rfl

@[simp, grind =]
theorem uniformTwoThreeCircuit_pos : uniformTwoThreeCircuit.pos = ({0, 1} : Set (Fin 3)) := rfl

@[simp, grind =]
theorem uniformTwoThreeCircuit_neg : uniformTwoThreeCircuit.neg = ({2} : Set (Fin 3)) := rfl

@[simp, grind =]
theorem uniformTwoThreeCircuit_support :
    uniformTwoThreeCircuit.support = (Set.univ : Set (Fin 3)) := by
  ext x
  match x with
  | 0 | 1 | 2 => simp [SignedSet.support_def]

/-- Concrete rank-`2` signed-circuit oriented matroid on `Fin 3` whose underlying unoriented
matroid is $U_{2,3}$ and whose signed circuits are `±({0, 1}, {2})`. -/
def uniformTwoThreeSignedMatroid : SignedMatroid (Fin 3) where
  E := Set.univ
  finite_ground := Set.finite_univ
  IsCircuit C := C = uniformTwoThreeCircuit ∨ C = -uniformTwoThreeCircuit
  subset_ground _ _ := Set.subset_univ _
  not_isCircuit_empty := by
    rintro (h | h)
    · have h0 : (0 : Fin 3) ∈ (SignedSet.empty : SignedSet (Fin 3)).pos := by
        rw [h]; simp
      simp at h0
    · have h2 : (2 : Fin 3) ∈ (SignedSet.empty : SignedSet (Fin 3)).pos := by
        rw [h]; simp
      simp at h2
  isCircuit_neg C hC := by
    rcases hC with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg uniformTwoThreeCircuit)
  eq_or_eq_neg_of_subset C₁ C₂ h₁ h₂ _ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  circuit_elim C₁ C₂ e h₁ h₂ hne he₁ he₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exfalso
      rw [uniformTwoThreeCircuit_pos] at he₁
      rw [uniformTwoThreeCircuit_neg] at he₂
      rcases he₁ with rfl | rfl <;> simp at he₂
    · exfalso
      exact hne (neg_neg uniformTwoThreeCircuit).symm
    · exfalso
      exact hne rfl
    · exfalso
      rw [SignedSet.neg_pos, uniformTwoThreeCircuit_neg] at he₁
      rw [SignedSet.neg_neg_eq_pos, uniformTwoThreeCircuit_pos] at he₂
      rw [Set.mem_singleton_iff.mp he₁] at he₂
      simp at he₂

private lemma finThree_sdiff_singleton_encard (e : Fin 3) :
    (Set.univ \ {e} : Set (Fin 3)).encard = 2 := by
  have hadd := Set.encard_sdiff_singleton_add_one (Set.mem_univ e)
  have huniv : (Set.univ : Set (Fin 3)).encard = 3 := by simp
  rw [huniv] at hadd
  have hfin : ((Set.univ : Set (Fin 3)) \ {e}).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq] at hadd ⊢
  have hn : ((Set.univ : Set (Fin 3)) \ {e}).ncard + 1 = 3 := by exact_mod_cast hadd
  exact_mod_cast (by omega : ((Set.univ : Set (Fin 3)) \ {e}).ncard = 2)

/-- The underlying unoriented matroid of `uniformTwoThreeSignedMatroid` is `Matroid.unif 2 3`. -/
theorem uniformTwoThreeSignedMatroid_toMatroid_eq :
    uniformTwoThreeSignedMatroid.toMatroid = Matroid.unif 2 3 := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [SignedMatroid.toMatroid_indep_iff, SignedMatroid.indep_iff, Matroid.unif_indep_iff]
  have hsub : ∀ C : SignedSet (Fin 3),
      uniformTwoThreeSignedMatroid.IsCircuit C → (C.support ⊆ I ↔ Set.univ ⊆ I) := by
    rintro C (rfl | rfl) <;> simp
  constructor
  · rintro ⟨_, hI⟩
    have hnot : ¬ Set.univ ⊆ I :=
      (hsub uniformTwoThreeCircuit (Or.inl rfl)).not.mp
        (hI uniformTwoThreeCircuit (Or.inl rfl))
    obtain ⟨x, -, hxI⟩ := Set.not_subset.mp hnot
    have hsub_sdiff : I ⊆ (Set.univ : Set (Fin 3)) \ {x} :=
      Set.subset_sdiff_singleton (Set.subset_univ I) hxI
    exact (Set.encard_mono hsub_sdiff).trans_eq (finThree_sdiff_singleton_encard x)
  · intro hcard
    refine ⟨Set.subset_univ I, fun C hC hCI ↦ ?_⟩
    rw [hsub C hC] at hCI
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc
        (3 : ℕ∞) = (Set.univ : Set (Fin 3)).encard := by simp
        _ ≤ I.encard := Set.encard_mono hCI
        _ ≤ 2 := hcard
    have h3' : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := h3
    exact absurd (Nat.cast_le.mp h3') (by decide)

/-- `uniformTwoThreeSignedMatroid` has rank `2`. -/
theorem uniformTwoThreeSignedMatroid_rank :
    uniformTwoThreeSignedMatroid.toMatroid.rank = 2 := by
  rw [uniformTwoThreeSignedMatroid_toMatroid_eq, Matroid.unif_rank_eq]
  decide

/-- In `uniformTwoThreeSignedMatroid`, the anchored fundamental circuit of `2` with respect to
basis `{0, 1}` equals `uniformTwoThreeCircuit`, with negative part `{2}`. -/
theorem uniformTwoThreeSignedMatroid_anchoredFundCircuit_two :
    uniformTwoThreeSignedMatroid.anchoredFundCircuit 2 {0, 1} = uniformTwoThreeCircuit ∧
      (uniformTwoThreeSignedMatroid.anchoredFundCircuit 2 {0, 1}).neg = {2} := by
  have hB : uniformTwoThreeSignedMatroid.toMatroid.IsBase {0, 1} := by
    rw [uniformTwoThreeSignedMatroid_toMatroid_eq, Matroid.unif_isBase_iff (by decide)]
    rw [Set.encard_pair (by decide)]
    rfl
  have he : (2 : Fin 3) ∈ uniformTwoThreeSignedMatroid.E \ {0, 1} := by
    refine ⟨Set.mem_univ _, ?_⟩
    simp
  have heq : uniformTwoThreeSignedMatroid.anchoredFundCircuit 2 {0, 1} =
      uniformTwoThreeCircuit := by
    refine SignedMatroid.anchoredFundCircuit_eq hB he (Or.inl rfl) ?_ ?_
    · rw [uniformTwoThreeCircuit_support]
      intro x _
      match x with
      | 0 | 1 | 2 => simp
    · simp
  exact ⟨heq, heq ▸ uniformTwoThreeCircuit_neg⟩

/-- In `uniformTwoThreeSignedMatroid`, the anchored fundamental circuit of `1` with respect to
basis `{0, 2}` equals `-uniformTwoThreeCircuit`, whose negative part `{0, 1}` is distinct from
`{1}`. -/
theorem uniformTwoThreeSignedMatroid_anchoredFundCircuit_one :
    uniformTwoThreeSignedMatroid.anchoredFundCircuit 1 {0, 2} = -uniformTwoThreeCircuit ∧
      (uniformTwoThreeSignedMatroid.anchoredFundCircuit 1 {0, 2}).neg = {0, 1} ∧
      (uniformTwoThreeSignedMatroid.anchoredFundCircuit 1 {0, 2}).neg ≠ {1} := by
  have hB : uniformTwoThreeSignedMatroid.toMatroid.IsBase {0, 2} := by
    rw [uniformTwoThreeSignedMatroid_toMatroid_eq, Matroid.unif_isBase_iff (by decide)]
    rw [Set.encard_pair (by decide)]
    rfl
  have he : (1 : Fin 3) ∈ uniformTwoThreeSignedMatroid.E \ {0, 2} := by
    refine ⟨Set.mem_univ _, ?_⟩
    simp
  have heq : uniformTwoThreeSignedMatroid.anchoredFundCircuit 1 {0, 2} =
      -uniformTwoThreeCircuit := by
    refine SignedMatroid.anchoredFundCircuit_eq hB he (Or.inr rfl) ?_ ?_
    · rw [SignedSet.support_neg, uniformTwoThreeCircuit_support]
      intro x _
      match x with
      | 0 | 1 | 2 => simp
    · simp
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, SignedSet.neg_neg_eq_pos, uniformTwoThreeCircuit_pos]
  · rw [heq, SignedSet.neg_neg_eq_pos, uniformTwoThreeCircuit_pos]
    intro hset
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hset ▸ Set.mem_insert 0 {1}
    simp at h0

end RankTwoWitness

end OrientedMatroid

