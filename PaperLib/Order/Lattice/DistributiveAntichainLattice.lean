module

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Covers of Greatest Lower Bounds of Meet-Irreducible Antichains

In a finite distributive lattice $L$ with greatest element $\top$, every element $K \in L$ is the
greatest lower bound $K = \inf A$ of a unique antichain $A \subseteq \mathcal{M}(L)$ of
meet-irreducible elements (`existsUnique_antichain_infIrred_inf_eq` in
`PaperLib.Order.Lattice.AntichainBirkhoff`). Replacing any single generator $P \in A$ by its
unique upper cover $c_P$ (`InfIrred.uniqueCover`) defines the associated antichain cover
$O_P(A) = c_P \sqcap \inf(A \setminus \{P\})$ (`InfIrred.antichainCover`).

This module establishes the structural and enumerative properties of $O_P(A)$:
1. Separation by meet-irreducible elements (`antichainCover_le_infIrred_iff`), meet recovery
   $P \sqcap O_P(A) = \inf A$ (`inf_antichainCover_eq_inf`), minimality above $\inf A$ outside
   $\{x \le P\}$ (`antichainCover_le_of_not_le`), and the covering relation
   $\inf A \lessdot O_P(A)$ (`covBy_antichainCover`).
2. Injectivity of $P \mapsto O_P(A)$ on $A$ (`antichainCover_injective`), unique generator
   characterization of arbitrary upper covers $\inf A \lessdot O$
   (`existsUnique_mem_antichain_inf_eq_of_covBy`), the canonical bijection `antichainEquivCovByInf`
   between $A$ and $\{O \in L \mid \inf A \lessdot O\}$, and the cover count formula
   `natCard_covBy_inf_antichain`.

## Main declarations

- `antichainCover_le_infIrred_iff`, `inf_antichainCover_eq_inf`, `not_antichainCover_le_self`,
  `antichainCover_le_of_not_le`, `covBy_antichainCover`: order separation, meet recovery,
  minimality, and covering relation $\inf A \lessdot O_P(A)$ for `InfIrred.antichainCover`.
- `antichainCover_injective`, `existsUnique_mem_antichain_inf_eq_of_covBy`: injectivity of
  $P \mapsto O_P(A)$ and unique generator recovery $P \sqcap O = \inf A$ for any upper cover $O$ of
  $\inf A$.
- `antichainEquivCovByInf`, `natCard_covBy_inf_antichain`: canonical bijection between an antichain
  $A$ of meet-irreducible elements and the upper covers of $\inf A$, together with the cardinality
  identity $|\{O \in L \mid \inf A \lessdot O\}| = |A|$.
-/

@[expose] public section

section CoversOfInfAntichain

variable {L : Type*} [DistribLattice L] [OrderTop L] [Finite L]

/-- Given an antichain $A \subseteq L$ in a finite distributive lattice $L$ with greatest element
$\top$, a meet-irreducible element $P \in A$, and a meet-irreducible element $M \in \mathcal{M}(L)$,
the cover candidate $O_P(A)$ (`InfIrred.antichainCover`) satisfies $O_P(A) \le M$ if and only if
$\inf A \le M$ and $M \neq P$. -/
theorem antichainCover_le_infIrred_iff {A : Finset L}
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) {P : L} (hPA : P ∈ A) (hP : InfIrred P)
    {M : L} (hM : InfIrred M) :
    hP.antichainCover A ≤ M ↔ A.inf id ≤ M ∧ M ≠ P := by
  classical
  rw [hP.antichainCover_eq, hM.infPrime.inf_le, hM.finset_inf_le_iff, hM.finset_inf_le_iff,
    ← hP.lt_iff_uniqueCover_le]
  refine ⟨?_, ?_⟩
  · rintro (hPM | ⟨Q, hQ, hQM⟩)
    · exact ⟨⟨P, hPA, hPM.le⟩, hPM.ne'⟩
    · rcases Finset.mem_erase.mp hQ with ⟨hQP, hQA⟩
      refine ⟨⟨Q, hQA, hQM⟩, fun hMP ↦ hA_anti hQA hPA hQP (hMP ▸ hQM)⟩
  · rintro ⟨⟨Q, hQA, hQM⟩, hMP⟩
    by_cases hQP : Q = P
    · exact Or.inl (lt_of_le_of_ne (hQP ▸ hQM) hMP.symm)
    · exact Or.inr ⟨Q, Finset.mem_erase.mpr ⟨hQP, hQA⟩, hQM⟩

/-- In a finite distributive lattice $L$ with greatest element $\top$, for an antichain
$A \subseteq L$ and a meet-irreducible element $P \in A$, $P \sqcap O_P(A) = \inf A$. -/
theorem inf_antichainCover_eq_inf {A : Finset L} (hA_anti : IsAntichain (· ≤ ·) (A : Set L))
    {P : L} (hPA : P ∈ A) (hP : InfIrred P) :
    P ⊓ hP.antichainCover A = A.inf id := by
  refine le_antisymm ?_ (le_inf (Finset.inf_le (f := id) hPA) ?_)
  · rw [le_iff_forall_infIrred]
    intro M hM hKM
    rw [hM.infPrime.inf_le, antichainCover_le_infIrred_iff hA_anti hPA hP hM]
    by_cases hMP : M = P
    · exact Or.inl hMP.symm.le
    · exact Or.inr ⟨hKM, hMP⟩
  · rw [le_iff_forall_infIrred]
    intro M hM hOPM
    exact ((antichainCover_le_infIrred_iff hA_anti hPA hP hM).mp hOPM).1

/-- In a finite distributive lattice $L$ with greatest element $\top$, for an antichain
$A \subseteq L$, a meet-irreducible element $P \in A$ satisfies $O_P(A) \not\le P$. -/
theorem not_antichainCover_le_self {A : Finset L} (hA_anti : IsAntichain (· ≤ ·) (A : Set L))
    {P : L} (hPA : P ∈ A) (hP : InfIrred P) :
    ¬ hP.antichainCover A ≤ P := by
  rw [antichainCover_le_infIrred_iff hA_anti hPA hP hP]
  exact fun h ↦ h.2 rfl

/-- Minimality of $O_P(A)$ above $\inf A$ outside $\{x \le P\}$ in a finite distributive lattice $L$
with greatest element $\top$: if $\inf A \le R$ and $R \not\le P$, then $O_P(A) \le R$. -/
theorem antichainCover_le_of_not_le {A : Finset L} (hA_anti : IsAntichain (· ≤ ·) (A : Set L))
    {P : L} (hPA : P ∈ A) (hP : InfIrred P) {R : L} (hKR : A.inf id ≤ R) (hRP : ¬ R ≤ P) :
    hP.antichainCover A ≤ R := by
  rw [le_iff_forall_infIrred]
  intro M hM hRM
  rw [antichainCover_le_infIrred_iff hA_anti hPA hP hM]
  exact ⟨hKR.trans hRM, fun hMP ↦ hRP (hMP ▸ hRM)⟩

/-- In a finite distributive lattice $L$ with greatest element $\top$, for every meet-irreducible
element $P$ belonging to an antichain $A \subseteq L$, $O_P(A)$ covers $\inf A$
($\inf A \lessdot O_P(A)$). -/
theorem covBy_antichainCover {A : Finset L} (hA_anti : IsAntichain (· ≤ ·) (A : Set L))
    {P : L} (hPA : P ∈ A) (hP : InfIrred P) :
    A.inf id ⋖ hP.antichainCover A := by
  have hle : A.inf id ≤ hP.antichainCover A :=
    (inf_antichainCover_eq_inf hA_anti hPA hP) ▸ inf_le_right
  have hlt : A.inf id < hP.antichainCover A :=
    lt_of_le_of_ne hle fun h ↦
      not_antichainCover_le_self hA_anti hPA hP (h ▸ Finset.inf_le (f := id) hPA)
  rw [covBy_iff_lt_and_eq_or_eq]
  refine ⟨hlt, fun R hKR hRO ↦ ?_⟩
  by_cases hRP : R ≤ P
  · refine Or.inl (le_antisymm ?_ hKR)
    calc
      R ≤ P ⊓ hP.antichainCover A := le_inf hRP hRO
      _ = A.inf id := inf_antichainCover_eq_inf hA_anti hPA hP
  · exact Or.inr (le_antisymm hRO (antichainCover_le_of_not_le hA_anti hPA hP hKR hRP))

/-- If $\inf A \lessdot O$ and $O \not\le P$ for a meet-irreducible element $P$ in an antichain
$A \subseteq L$, then $O_P(A) = O$. -/
theorem antichainCover_eq_of_covBy_of_not_le {A : Finset L}
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) {P : L} (hPA : P ∈ A) (hP : InfIrred P)
    {O : L} (hKO : A.inf id ⋖ O) (hOP : ¬ O ≤ P) :
    hP.antichainCover A = O :=
  ((covBy_iff_lt_and_eq_or_eq.mp hKO).2 _ (covBy_antichainCover hA_anti hPA hP).le
    (antichainCover_le_of_not_le hA_anti hPA hP hKO.le hOP)).resolve_left
    (covBy_antichainCover hA_anti hPA hP).ne'

/-- In a finite distributive lattice $L$ with greatest element $\top$, on an antichain
$A \subseteq \mathcal{M}(L)$ of meet-irreducible elements, the assignment $P \mapsto O_P(A)$ is
injective. -/
theorem antichainCover_injective {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) {P Q : L} (hPA : P ∈ A) (hQA : Q ∈ A)
    (h : (hA_irr P hPA).antichainCover A = (hA_irr Q hQA).antichainCover A) :
    P = Q := by
  by_contra hPQ
  have hle : (hA_irr P hPA).antichainCover A ≤ Q :=
    (antichainCover_le_infIrred_iff hA_anti hPA (hA_irr P hPA) (hA_irr Q hQA)).mpr
      ⟨Finset.inf_le (f := id) hQA, Ne.symm hPQ⟩
  exact not_antichainCover_le_self hA_anti hQA (hA_irr Q hQA) (h ▸ hle)

/-- In a finite distributive lattice $L$ with greatest element $\top$, every upper cover $O \in L$
satisfying $\inf A \lessdot O$ for an antichain $A \subseteq \mathcal{M}(L)$ of meet-irreducible
elements satisfies $P \sqcap O = \inf A$ for a unique $P \in A$, and for that $P$ one has
$O = O_P(A)$. -/
theorem existsUnique_mem_antichain_inf_eq_of_covBy {A : Finset L}
    (hA_irr : ∀ Q ∈ A, InfIrred Q) (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) {O : L}
    (hKO : A.inf id ⋖ O) :
    ∃! P : L, P ∈ A ∧ P ⊓ O = A.inf id := by
  have hnotle : ¬ O ≤ A.inf id := hKO.lt.not_ge
  rw [Finset.le_inf_iff] at hnotle
  push Not at hnotle
  obtain ⟨P, hPA, hOP⟩ := hnotle
  have hP := hA_irr P hPA
  have hOP_eq : hP.antichainCover A = O :=
    antichainCover_eq_of_covBy_of_not_le hA_anti hPA hP hKO hOP
  refine ⟨P, ⟨hPA, hOP_eq ▸ inf_antichainCover_eq_inf hA_anti hPA hP⟩, ?_⟩
  rintro Q ⟨hQA, hQO⟩
  have hOQ : ¬ O ≤ Q := fun hle ↦ hKO.ne' ((inf_eq_right.mpr hle).symm.trans hQO)
  have hOQ_eq : (hA_irr Q hQA).antichainCover A = O :=
    antichainCover_eq_of_covBy_of_not_le hA_anti hQA (hA_irr Q hQA) hKO hOQ
  exact antichainCover_injective hA_irr hA_anti hQA hPA (hOQ_eq.trans hOP_eq.symm)

/-- Canonical bijection between an antichain $A \subseteq \mathcal{M}(L)$ of meet-irreducible
elements in a finite distributive lattice $L$ with greatest element $\top$ and the upper covers
$\{O \in L \mid \inf A \lessdot O\}$ of $\inf A$, sending $P \mapsto O_P(A)$. -/
noncomputable def antichainEquivCovByInf {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) :
    {P : L // P ∈ A} ≃ {O : L // A.inf id ⋖ O} where
  toFun P := ⟨(hA_irr P.val P.property).antichainCover A, covBy_antichainCover hA_anti P.property
      (hA_irr P.val P.property)⟩
  invFun O :=
    ⟨(existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose,
      (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose_spec.1.1⟩
  left_inv P :=
    Subtype.ext <|
      ((existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti
        (covBy_antichainCover hA_anti P.property (hA_irr P.val P.property))).choose_spec.2 P.val
          ⟨P.property, inf_antichainCover_eq_inf hA_anti P.property (hA_irr P.val P.property)⟩).symm
  right_inv O := by
    apply Subtype.ext
    have hspec := (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti
        O.property).choose_spec.1
    have hOP : ¬ O.val ≤
        (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose :=
      fun hle ↦ O.property.ne' ((inf_eq_right.mpr hle).symm.trans hspec.2)
    exact antichainCover_eq_of_covBy_of_not_le hA_anti hspec.1 (hA_irr _ hspec.1) O.property hOP

/-- Definitional unfolding of `antichainEquivCovByInf`. -/
lemma antichainEquivCovByInf_def {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) :
    (antichainEquivCovByInf hA_irr hA_anti : {P : L // P ∈ A} ≃ {O : L // A.inf id ⋖ O}) =
      { toFun := fun P ↦
          ⟨(hA_irr P.val P.property).antichainCover A, covBy_antichainCover hA_anti P.property
              (hA_irr P.val P.property)⟩
        invFun := fun O ↦
          ⟨(existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose,
            (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose_spec.1.1⟩
        left_inv := fun P ↦
          Subtype.ext <|
            ((existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti
              (covBy_antichainCover hA_anti P.property
                  (hA_irr P.val P.property))).choose_spec.2 P.val
                ⟨P.property, inf_antichainCover_eq_inf hA_anti P.property
                    (hA_irr P.val P.property)⟩).symm
        right_inv := fun O ↦ by
          apply Subtype.ext
          have hspec :=
            (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose_spec.1
          have hOP :
              ¬ O.val ≤ (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti
                  O.property).choose :=
            fun hle ↦ O.property.ne' ((inf_eq_right.mpr hle).symm.trans hspec.2)
          exact antichainCover_eq_of_covBy_of_not_le hA_anti hspec.1
              (hA_irr _ hspec.1) O.property hOP } :=
  rfl

/-- Forward evaluation of `antichainEquivCovByInf` at $P \in A$ in a finite distributive lattice
$L$ with greatest element $\top$. -/
@[simp, grind =]
theorem coe_antichainEquivCovByInf_apply {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) (P : {P : L // P ∈ A}) :
    (antichainEquivCovByInf hA_irr hA_anti P : L) = (hA_irr P.val P.property).antichainCover A :=
  rfl

/-- Inverse characterization of `antichainEquivCovByInf` in a finite distributive lattice $L$ with
greatest element $\top$: for every upper cover $O$ of $\inf A$, the corresponding generator
$P \in A$ satisfies $P \sqcap O = \inf A$. -/
@[simp, grind =]
theorem inf_antichainEquivCovByInf_symm_apply {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) (O : {O : L // A.inf id ⋖ O}) :
    ((antichainEquivCovByInf hA_irr hA_anti).symm O : L) ⊓ O.val = A.inf id :=
  (existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose_spec.1.2

/-- Uniqueness characterization of the inverse of `antichainEquivCovByInf` in a finite distributive
lattice $L$ with greatest element $\top$: for any upper cover $O$ of $\inf A$ and any $Q \in L$,
the inverse sends $O$ to $Q$ if and only if $Q \in A$ and $Q \sqcap O = \inf A$. -/
theorem antichainEquivCovByInf_symm_apply_coe_eq_iff {A : Finset L}
    (hA_irr : ∀ Q ∈ A, InfIrred Q) (hA_anti : IsAntichain (· ≤ ·) (A : Set L))
    (O : {O : L // A.inf id ⋖ O}) {Q : L} :
    ((antichainEquivCovByInf hA_irr hA_anti).symm O : L) = Q ↔ Q ∈ A ∧ Q ⊓ O.val = A.inf id := by
  refine ⟨?_, fun hQ ↦ ?_⟩
  · rintro rfl
    exact ⟨((antichainEquivCovByInf hA_irr hA_anti).symm O).property,
      inf_antichainEquivCovByInf_symm_apply hA_irr hA_anti O⟩
  · exact ((existsUnique_mem_antichain_inf_eq_of_covBy hA_irr hA_anti O.property).choose_spec.2 Q
      hQ).symm

/-- For an antichain $A \subseteq \mathcal{M}(L)$ of meet-irreducible elements in a finite
distributive lattice $L$ with greatest element $\top$, the number of upper covers of $\inf A$
equals $|A|$. -/
theorem natCard_covBy_inf_antichain {A : Finset L} (hA_irr : ∀ Q ∈ A, InfIrred Q)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set L)) :
    Nat.card {O : L // A.inf id ⋖ O} = A.card := by
  rw [Nat.card_congr (antichainEquivCovByInf hA_irr hA_anti).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end CoversOfInfAntichain

section NonVacuityWitnesses

private lemma infIrred_coatomsFinsetFin2 :
    ∀ Q ∈ ({{0}, {1}} : Finset (Finset (Fin 2))), InfIrred Q := by
  intro Q hQ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl
  · exact IsCoatom.infIrred (covBy_top_iff.mp (covBy_iff_lt_and_eq_or_eq.mpr (by decide)))
  · exact IsCoatom.infIrred (covBy_top_iff.mp (covBy_iff_lt_and_eq_or_eq.mpr (by decide)))

private lemma isAntichain_coatomsFinsetFin2 :
    IsAntichain (· ≤ ·)
      (({{0}, {1}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) := by
  intro x hx y hy hne hle
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact absurd (hle (Finset.mem_singleton_self 0)) (by decide)
  · exact absurd (hle (Finset.mem_singleton_self 1)) (by decide)
  · exact hne rfl

/-- Nontrivial witness on `Finset (Fin 2)`: the singleton coatoms `{0}` and `{1}` form a
2-element antichain of meet-irreducible elements whose infimum `∅` has exactly two upper covers. -/
theorem exists_antichain_natCard_covBy_inf_finset_fin2 :
    ∃ A : Finset (Finset (Fin 2)),
      (∀ Q ∈ A, InfIrred Q) ∧
        IsAntichain (· ≤ ·) (A : Set (Finset (Fin 2))) ∧
        A.card = 2 ∧
        A.inf id = ∅ ∧
        Nat.card {O : Finset (Fin 2) // A.inf id ⋖ O} = 2 := by
  refine ⟨{{0}, {1}}, infIrred_coatomsFinsetFin2, isAntichain_coatomsFinsetFin2,
    by decide, by decide, ?_⟩
  rw [natCard_covBy_inf_antichain infIrred_coatomsFinsetFin2 isAntichain_coatomsFinsetFin2]
  decide

end NonVacuityWitnesses
