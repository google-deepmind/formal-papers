module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.BooleanAlgebra.SigmaComplete

/-!
# $\sigma$-Complete Ortholattices and Pairwise-Orthogonal Suprema

This module develops $\sigma$-completeness (`Ortholattice.IsSigmaComplete`) and pairwise-orthogonal
$\sigma$-completeness (`Ortholattice.IsOrthogonalSigmaComplete`,
`Ortholattice.IsNonzeroOrthogonalSigmaComplete`) for ortholattices and orthomodular lattices:

1. **Definitions and nonzero reduction**: Every ortholattice satisfies
   `IsOrthogonalSigmaComplete L ↔ IsNonzeroOrthogonalSigmaComplete L` by dropping `⊥` from any
   pairwise-orthogonal countable subset without changing its upper bounds.
2. **Duality, sequence criteria, and canonical bridges**: Order-reversing orthocomplementation
   transfers countable least upper bounds to countable greatest lower bounds and yields a chosen
   countable join/meet calculus (`Ortholattice.cSup`, `Ortholattice.cInf`), sequence (`ℕ → L`)
   characterizations, finite ortholattice $\sigma$-completeness, compatibility with
   `CompleteLattice`, `BooleanAlgebra.IsSigmaComplete`, `OrderIso`, and binary products `L₁ × L₂`.
3. **Orthomodular orthogonalization equivalence**: In any `ComplOrthomodularLattice L`, cumulative
   joins `Ortholattice.partialSupSeq` and Husimi orthomodular increments
   `Ortholattice.orthDisjointSeq` replace an arbitrary sequence `x : ℕ → L` by a
   pairwise-orthogonal sequence with identical upper bounds, proving
   `IsSigmaComplete L ↔ IsOrthogonalSigmaComplete L ↔ IsNonzeroOrthogonalSigmaComplete L`.
4. **Positive and sharpness witnesses**: `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` gives a
   nontrivial non-distributive $\sigma$-complete orthomodular lattice,
   `BooleanAlgebra.FiniteCofiniteNat` witnesses failure of both `IsSigmaComplete` and
   `IsOrthogonalSigmaComplete`, and the horizontal sum `Ortholattice.SplitLex` of two copies of
   `Bool ×ₗ ℤ` gives a nontrivial non-orthomodular ortholattice satisfying
   `IsOrthogonalSigmaComplete` while failing `IsSigmaComplete`.

## Main declarations

- `Ortholattice.IsSigmaComplete`, `Ortholattice.isSigmaComplete_iff`,
  `Ortholattice.IsOrthogonalSigmaComplete`, `Ortholattice.IsNonzeroOrthogonalSigmaComplete`,
  `Ortholattice.isOrthogonalSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete`:
  $\sigma$-completeness and pairwise-orthogonal $\sigma$-completeness predicates.
- `Ortholattice.isSigmaComplete_iff_forall_seq`, `Ortholattice.isLUB_compl_image_iff`,
  `Ortholattice.isGLB_compl_image_iff`, `Ortholattice.exists_isGLB_of_countable`,
  `Ortholattice.isSigmaComplete_iff_forall_isGLB`,
  `Ortholattice.isSigmaComplete_iff_forall_seq_isGLB`: sequence and De Morgan dual
  characterizations.
- `Ortholattice.cSup`, `Ortholattice.cInf`, `Ortholattice.compl_cSup`,
  `Ortholattice.compl_cInf`: chosen countable supremum and infimum calculus.
- `CompleteLattice.toOrtholatticeIsSigmaComplete`, `BooleanAlgebra.ortholatticeIsSigmaComplete_iff`,
  `BooleanAlgebra.toOrtholatticeIsSigmaComplete`, `OrderIso.ortholatticeIsSigmaComplete`,
  `OrderIso.ortholatticeIsSigmaComplete_iff`, `Prod.instOrtholattice`,
  `Prod.instComplOrthomodularLattice`, `Prod.instOrtholatticeIsSigmaComplete`,
  `Ortholattice.isSigmaComplete_prod_iff`, `Ortholattice.IsSigmaComplete.of_finite`: canonical
  instances and structural transfers.
- `Ortholattice.partialSupSeq`, `Ortholattice.orthDisjointSeq`,
  `Ortholattice.isSigmaComplete_of_isOrthogonalSigmaComplete`,
  `Ortholattice.isSigmaComplete_iff_isOrthogonalSigmaComplete`,
  `Ortholattice.isSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete`,
  `Ortholattice.isSigmaComplete_tfae`: orthomodular orthogonalization and equivalence theorem.
- `ClosedSubmodule.instOrtholatticeIsSigmaComplete`,
  `ClosedSubmodule.isSigmaComplete_euclideanFin2`,
  `Ortholattice.not_isSigmaComplete_finiteCofiniteNat`,
  `Ortholattice.not_isOrthogonalSigmaComplete_finiteCofiniteNat`, `Ortholattice.SplitLex`,
  `Ortholattice.SplitLex.isOrthogonalSigmaComplete`, `Ortholattice.SplitLex.not_isSigmaComplete`:
  Hilbert-subspace positive witness, finite–cofinite negative witness, and non-orthomodular
  sharpness counterexample.

## References

* Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $σ$-Complete
  Embedding*, arXiv:2610.14859 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ortholattice

/-! ### $\sigma$-Completeness and pairwise-orthogonal $\sigma$-completeness -/

/-- An ortholattice `L` is **$\sigma$-complete** (`Ortholattice.IsSigmaComplete L`) if every
countable subset `S : Set L` admits a least upper bound in `L`. -/
class IsSigmaComplete (L : Type*) [Ortholattice L] : Prop where
  /-- Every countable subset of `L` admits a least upper bound. -/
  exists_isLUB_of_countable : ∀ S : Set L, S.Countable → ∃ a : L, IsLUB S a

section Definitions

variable {L : Type*} [Ortholattice L]

/-- Definitional characterization of `Ortholattice.IsSigmaComplete`. -/
@[simp, grind =]
theorem isSigmaComplete_iff :
    IsSigmaComplete L ↔ ∀ S : Set L, S.Countable → ∃ a : L, IsLUB S a :=
  ⟨fun h ↦ h.exists_isLUB_of_countable, fun h ↦ ⟨h⟩⟩

variable (L) in
/-- An ortholattice `L` is **pairwise-orthogonal $\sigma$-complete** if every countable
pairwise-orthogonal subset `D : Set L` (`x ≤ yᶜ` for distinct `x, y ∈ D`) admits a least upper
bound in `L`. -/
def IsOrthogonalSigmaComplete : Prop :=
  ∀ D : Set L, D.Countable → D.Pairwise (fun x y ↦ x ≤ yᶜ) → ∃ d : L, IsLUB D d

/-- Definitional unfolding of `Ortholattice.IsOrthogonalSigmaComplete`. -/
lemma isOrthogonalSigmaComplete_def :
    IsOrthogonalSigmaComplete L =
      ∀ D : Set L, D.Countable → D.Pairwise (fun x y ↦ x ≤ yᶜ) → ∃ d : L, IsLUB D d :=
  rfl

/-- Characterization of `Ortholattice.IsOrthogonalSigmaComplete`. -/
@[simp, grind =]
theorem isOrthogonalSigmaComplete_iff :
    IsOrthogonalSigmaComplete L ↔
      ∀ D : Set L, D.Countable → D.Pairwise (fun x y ↦ x ≤ yᶜ) → ∃ d : L, IsLUB D d :=
  Iff.rfl

variable (L) in
/-- An ortholattice `L` is **nonzero pairwise-orthogonal $\sigma$-complete** if every countable
pairwise-orthogonal subset `D : Set L` of nonzero elements admits a least upper bound in `L`. -/
def IsNonzeroOrthogonalSigmaComplete : Prop :=
  ∀ D : Set L, D.Countable → (∀ x ∈ D, x ≠ ⊥) → D.Pairwise (fun x y ↦ x ≤ yᶜ) →
    ∃ d : L, IsLUB D d

/-- Definitional unfolding of `Ortholattice.IsNonzeroOrthogonalSigmaComplete`. -/
lemma isNonzeroOrthogonalSigmaComplete_def :
    IsNonzeroOrthogonalSigmaComplete L =
      ∀ D : Set L, D.Countable → (∀ x ∈ D, x ≠ ⊥) → D.Pairwise (fun x y ↦ x ≤ yᶜ) →
        ∃ d : L, IsLUB D d :=
  rfl

/-- Characterization of `Ortholattice.IsNonzeroOrthogonalSigmaComplete`. -/
@[simp, grind =]
theorem isNonzeroOrthogonalSigmaComplete_iff :
    IsNonzeroOrthogonalSigmaComplete L ↔
      ∀ D : Set L, D.Countable → (∀ x ∈ D, x ≠ ⊥) → D.Pairwise (fun x y ↦ x ≤ yᶜ) →
        ∃ d : L, IsLUB D d :=
  Iff.rfl

/-- On any ortholattice `L`, pairwise-orthogonal $\sigma$-completeness is equivalent to nonzero
pairwise-orthogonal $\sigma$-completeness, since deleting `⊥` preserves countability,
pairwise orthogonality, and all upper bounds. -/
theorem isOrthogonalSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete :
    IsOrthogonalSigmaComplete L ↔ IsNonzeroOrthogonalSigmaComplete L := by
  refine ⟨fun h D hD _ hpw ↦ h D hD hpw, fun h D hD hpw ↦ ?_⟩
  obtain ⟨d, hd⟩ := h (D \ {⊥}) (hD.mono Set.sdiff_subset) (fun _ hx ↦ hx.2)
    (hpw.mono Set.sdiff_subset)
  refine ⟨d, fun x hx ↦ ?_, fun u hu ↦ hd.2 fun x hx ↦ hu hx.1⟩
  by_cases hx0 : x = ⊥
  · exact hx0 ▸ bot_le
  · exact hd.1 ⟨hx, hx0⟩

end Definitions

/-! ### Duality, sequence criteria, and chosen countable operations -/

section Duality

variable {L : Type*} [Ortholattice L]

/-- Sequential characterization of $\sigma$-completeness: `L` is $\sigma$-complete if and only if
every sequence `f : ℕ → L` admits a least upper bound in `L`. -/
theorem isSigmaComplete_iff_forall_seq :
    IsSigmaComplete L ↔ ∀ f : ℕ → L, ∃ a : L, IsLUB (Set.range f) a := by
  rw [isSigmaComplete_iff]
  refine ⟨fun h f ↦ h (Set.range f) (Set.countable_range f), fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, isLUB_empty_iff.mpr isBot_bot⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    exact h f

/-- De Morgan duality for least upper bounds: `a` is the least upper bound of `Compl.compl '' S`
if and only if `aᶜ` is the greatest lower bound of `S`. -/
theorem isLUB_compl_image_iff {S : Set L} {a : L} :
    IsLUB (Compl.compl '' S) a ↔ IsGLB S aᶜ := by
  refine ⟨fun ⟨hub, hleast⟩ ↦ ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · exact compl_le_iff_compl_le.mp (hub (Set.mem_image_of_mem Compl.compl hx))
  · refine le_compl_iff_le_compl.mpr (hleast ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact compl_anti (hb hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact compl_le_iff_compl_le.mpr (hlb hx)
  · refine compl_le_compl_iff.mp (hgreat fun x hx ↦ ?_)
    exact compl_le_compl_iff.mp
      (by simpa only [compl_compl] using hb (Set.mem_image_of_mem Compl.compl hx))

/-- Dual De Morgan correspondence: `a` is the greatest lower bound of `Compl.compl '' S` if and
only if `aᶜ` is the least upper bound of `S`. -/
theorem isGLB_compl_image_iff {S : Set L} {a : L} :
    IsGLB (Compl.compl '' S) a ↔ IsLUB S aᶜ := by
  rw [← compl_compl a, ← isLUB_compl_image_iff, compl_compl, Set.image_image]
  simp only [compl_compl, Set.image_id']

/-- In a $\sigma$-complete ortholattice `L`, every countable subset admits a greatest lower
bound. -/
theorem exists_isGLB_of_countable [IsSigmaComplete L] {S : Set L} (hS : S.Countable) :
    ∃ a : L, IsGLB S a := by
  obtain ⟨b, hb⟩ := IsSigmaComplete.exists_isLUB_of_countable (Compl.compl '' S) (hS.image _)
  exact ⟨bᶜ, isLUB_compl_image_iff.mp hb⟩

/-- Dual characterization of $\sigma$-completeness via countable greatest lower bounds. -/
theorem isSigmaComplete_iff_forall_isGLB :
    IsSigmaComplete L ↔ ∀ S : Set L, S.Countable → ∃ a : L, IsGLB S a := by
  refine ⟨fun _ _ hS ↦ exists_isGLB_of_countable hS, fun h ↦ ⟨fun S hS ↦ ?_⟩⟩
  obtain ⟨b, hb⟩ := h (Compl.compl '' S) (hS.image _)
  exact ⟨bᶜ, isGLB_compl_image_iff.mp hb⟩

/-- Dual sequential characterization of $\sigma$-completeness via sequence greatest lower bounds. -/
theorem isSigmaComplete_iff_forall_seq_isGLB :
    IsSigmaComplete L ↔ ∀ f : ℕ → L, ∃ a : L, IsGLB (Set.range f) a := by
  rw [isSigmaComplete_iff_forall_isGLB]
  refine ⟨fun h f ↦ h (Set.range f) (Set.countable_range f), fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊤, isGLB_empty_iff.mpr isTop_top⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    exact h f

/-- Every $\sigma$-complete ortholattice is pairwise-orthogonal $\sigma$-complete. -/
theorem IsSigmaComplete.isOrthogonalSigmaComplete [IsSigmaComplete L] :
    IsOrthogonalSigmaComplete L :=
  fun D hD _ ↦ IsSigmaComplete.exists_isLUB_of_countable D hD

end Duality

section CountableOperations

variable {L : Type*} [Ortholattice L] [IsSigmaComplete L]

/-- Chosen countable supremum `Ortholattice.cSup f` of a sequence `f : ℕ → L` in a
$\sigma$-complete ortholattice `L`. -/
noncomputable def cSup (f : ℕ → L) : L :=
  Classical.choose
    (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f))

/-- Definitional unfolding of `Ortholattice.cSup`. -/
theorem cSup_def (f : ℕ → L) :
    cSup f = Classical.choose
      (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f)) :=
  rfl

/-- `Ortholattice.cSup f` is the least upper bound of `Set.range f`. -/
theorem isLUB_range_cSup (f : ℕ → L) : IsLUB (Set.range f) (cSup f) :=
  Classical.choose_spec
    (IsSigmaComplete.exists_isLUB_of_countable (Set.range f) (Set.countable_range f))

/-- Every term `f n` lies below `Ortholattice.cSup f`. -/
theorem le_cSup (f : ℕ → L) (n : ℕ) : f n ≤ cSup f :=
  (isLUB_range_cSup f).1 (Set.mem_range_self n)

/-- If `b` bounds every `f n` above, then `Ortholattice.cSup f ≤ b`. -/
theorem cSup_le {f : ℕ → L} {b : L} (h : ∀ n, f n ≤ b) : cSup f ≤ b :=
  (isLUB_range_cSup f).2 (Set.forall_mem_range.mpr h)

/-- Characterization of upper bounds of `Ortholattice.cSup f`. -/
@[simp, grind =]
theorem cSup_le_iff {f : ℕ → L} {b : L} : cSup f ≤ b ↔ ∀ n, f n ≤ b :=
  ⟨fun h n ↦ (le_cSup f n).trans h, cSup_le⟩

/-- Any least upper bound of `Set.range f` equals `Ortholattice.cSup f`. -/
theorem IsLUB.cSup_eq {f : ℕ → L} {a : L} (ha : IsLUB (Set.range f) a) : cSup f = a :=
  (isLUB_range_cSup f).unique ha

/-- Monotonicity of `Ortholattice.cSup`. -/
theorem cSup_mono {f g : ℕ → L} (h : ∀ n, f n ≤ g n) : cSup f ≤ cSup g :=
  cSup_le fun n ↦ (h n).trans (le_cSup g n)

/-- `Ortholattice.cSup` of a constant sequence equals that constant. -/
@[simp]
theorem cSup_const (a : L) : cSup (fun _ : ℕ ↦ a) = a :=
  le_antisymm (cSup_le fun _ ↦ le_rfl) (le_cSup (fun _ : ℕ ↦ a) 0)

/-- Chosen countable infimum `Ortholattice.cInf f` of a sequence `f : ℕ → L` in a
$\sigma$-complete ortholattice `L`, defined by De Morgan duality as `(cSup fun n ↦ (f n)ᶜ)ᶜ`. -/
noncomputable def cInf (f : ℕ → L) : L :=
  (cSup (fun n ↦ (f n)ᶜ))ᶜ

/-- Definitional unfolding of `Ortholattice.cInf`. -/
theorem cInf_def (f : ℕ → L) : cInf f = (cSup (fun n ↦ (f n)ᶜ))ᶜ :=
  rfl

/-- `Ortholattice.cInf f` is the greatest lower bound of `Set.range f`. -/
theorem isGLB_range_cInf (f : ℕ → L) : IsGLB (Set.range f) (cInf f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact compl_le_iff_compl_le.mp (le_cSup (fun m ↦ (f m)ᶜ) n)
  · intro b hb
    refine le_compl_iff_le_compl.mpr (cSup_le fun n ↦ ?_)
    exact compl_anti (hb (Set.mem_range_self n))

/-- `Ortholattice.cInf f` lies below every term `f n`. -/
theorem cInf_le (f : ℕ → L) (n : ℕ) : cInf f ≤ f n :=
  (isGLB_range_cInf f).1 (Set.mem_range_self n)

/-- If `b` bounds every `f n` below, then `b ≤ Ortholattice.cInf f`. -/
theorem le_cInf {f : ℕ → L} {b : L} (h : ∀ n, b ≤ f n) : b ≤ cInf f :=
  (isGLB_range_cInf f).2 (Set.forall_mem_range.mpr h)

/-- Characterization of lower bounds of `Ortholattice.cInf f`. -/
@[simp, grind =]
theorem le_cInf_iff {f : ℕ → L} {b : L} : b ≤ cInf f ↔ ∀ n, b ≤ f n :=
  ⟨fun h n ↦ h.trans (cInf_le f n), le_cInf⟩

/-- Any greatest lower bound of `Set.range f` equals `Ortholattice.cInf f`. -/
theorem IsGLB.cInf_eq {f : ℕ → L} {a : L} (ha : IsGLB (Set.range f) a) : cInf f = a :=
  (isGLB_range_cInf f).unique ha

/-- Monotonicity of `Ortholattice.cInf`. -/
theorem cInf_mono {f g : ℕ → L} (h : ∀ n, f n ≤ g n) : cInf f ≤ cInf g :=
  le_cInf fun n ↦ (cInf_le f n).trans (h n)

/-- `Ortholattice.cInf` of a constant sequence equals that constant. -/
@[simp]
theorem cInf_const (a : L) : cInf (fun _ : ℕ ↦ a) = a :=
  le_antisymm (cInf_le (fun _ : ℕ ↦ a) 0) (le_cInf fun _ ↦ le_rfl)

/-- De Morgan law for `Ortholattice.cSup`: `(cSup f)ᶜ = cInf (fun n ↦ (f n)ᶜ)`. -/
theorem compl_cSup (f : ℕ → L) : (cSup f)ᶜ = cInf (fun n ↦ (f n)ᶜ) := by
  simp only [cInf_def, compl_compl]

/-- De Morgan law for `Ortholattice.cInf`: `(cInf f)ᶜ = cSup (fun n ↦ (f n)ᶜ)`. -/
theorem compl_cInf (f : ℕ → L) : (cInf f)ᶜ = cSup (fun n ↦ (f n)ᶜ) := by
  simp only [cInf_def, compl_compl]

end CountableOperations

/-- Every finite ortholattice is $\sigma$-complete. -/
theorem IsSigmaComplete.of_finite {L : Type*} [Ortholattice L] [Finite L] :
    IsSigmaComplete L where
  exists_isLUB_of_countable S _ := by
    classical
    have hfin : S.Finite := Set.toFinite S
    refine ⟨hfin.toFinset.sup id, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hx)
    · exact Finset.sup_le fun x hx ↦ hb (hfin.mem_toFinset.mp hx)

end Ortholattice

/-! ### Canonical instances, products, and order-isomorphism transfers -/

section InstancesAndTransfers

/-- Every complete lattice equipped with an ortholattice structure on the same partial order is
$\sigma$-complete. -/
theorem Ortholattice.IsSigmaComplete.of_completeLattice {L : Type*} [hOL : Ortholattice L]
    (hCL : CompleteLattice L) (hle : hCL.toPartialOrder = hOL.toPartialOrder) :
    Ortholattice.IsSigmaComplete L where
  exists_isLUB_of_countable S _ := by
    refine ⟨@sSup L hCL.toSupSet S, ?_⟩
    have hcongr : ∀ {P₁ P₂ : PartialOrder L}, P₁ = P₂ →
        @IsLUB L P₁.toLE S (@sSup L hCL.toSupSet S) →
        @IsLUB L P₂.toLE S (@sSup L hCL.toSupSet S) := by
      rintro P₁ P₂ rfl h
      exact h
    exact hcongr hle (@isLUB_sSup L hCL.toCompleteSemilatticeSup S)

/-- Every complete lattice equipped with an ortholattice structure sharing the same `PartialOrder`
is $\sigma$-complete. -/
theorem CompleteLattice.toOrtholatticeIsSigmaComplete {L : Type*} [hOL : Ortholattice L]
    (hCL : CompleteLattice L) (hle : hCL.toPartialOrder = hOL.toPartialOrder) :
    Ortholattice.IsSigmaComplete L :=
  Ortholattice.IsSigmaComplete.of_completeLattice hCL hle

/-- Every ortholattice in which every subset admits a least upper bound (for instance, any
`CompleteLattice` extending the same order) is $\sigma$-complete. -/
theorem Ortholattice.IsSigmaComplete.of_forall_exists_isLUB {L : Type*} [Ortholattice L]
    (h : ∀ S : Set L, ∃ a : L, IsLUB S a) : Ortholattice.IsSigmaComplete L where
  exists_isLUB_of_countable S _ := h S

/-- On any Boolean algebra `B`, `Ortholattice.IsSigmaComplete B` coincides with
`BooleanAlgebra.IsSigmaComplete B`. -/
theorem BooleanAlgebra.ortholatticeIsSigmaComplete_iff {B : Type*} [BooleanAlgebra B] :
    Ortholattice.IsSigmaComplete B ↔ BooleanAlgebra.IsSigmaComplete B := by
  rw [Ortholattice.isSigmaComplete_iff, BooleanAlgebra.isSigmaComplete_iff]

/-- Every $\sigma$-complete Boolean algebra is $\sigma$-complete as an ortholattice. -/
instance (priority := 100) BooleanAlgebra.toOrtholatticeIsSigmaComplete
    {B : Type*} [BooleanAlgebra B] [BooleanAlgebra.IsSigmaComplete B] :
    Ortholattice.IsSigmaComplete B :=
  BooleanAlgebra.ortholatticeIsSigmaComplete_iff.mpr inferInstance

private lemma isLUB_orderIso_image {L M : Type*} [Preorder L] [Preorder M] (e : L ≃o M)
    {S : Set L} {a : L} (h : IsLUB S a) : IsLUB (e '' S) (e a) :=
  ⟨fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ e.monotone (h.1 hx),
    fun _ hb ↦ e.le_symm_apply.mp (h.2 fun _ hx ↦
      e.le_symm_apply.mpr (hb (Set.mem_image_of_mem e hx)))⟩

/-- Order isomorphisms preserve $\sigma$-completeness of ortholattices. -/
theorem OrderIso.ortholatticeIsSigmaComplete {L M : Type*} [Ortholattice L] [Ortholattice M]
    [Ortholattice.IsSigmaComplete L] (e : L ≃o M) : Ortholattice.IsSigmaComplete M where
  exists_isLUB_of_countable S hS := by
    obtain ⟨a, ha⟩ := Ortholattice.IsSigmaComplete.exists_isLUB_of_countable
      (e.symm '' S) (hS.image _)
    have himg : e '' (e.symm '' S) = S := by
      rw [← Set.image_comp, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Set.image_id]
    exact ⟨e a, himg ▸ isLUB_orderIso_image e ha⟩

/-- Order isomorphisms preserve and reflect $\sigma$-completeness of ortholattices. -/
theorem OrderIso.ortholatticeIsSigmaComplete_iff {L M : Type*} [Ortholattice L] [Ortholattice M]
    (e : L ≃o M) : Ortholattice.IsSigmaComplete L ↔ Ortholattice.IsSigmaComplete M :=
  ⟨fun _ ↦ e.ortholatticeIsSigmaComplete, fun _ ↦ e.symm.ortholatticeIsSigmaComplete⟩

namespace Prod

/-- Coordinatewise ortholattice structure on the binary product `L₁ × L₂` of ortholattices. -/
instance instOrtholattice {L₁ L₂ : Type*} [Ortholattice L₁] [Ortholattice L₂] :
    Ortholattice (L₁ × L₂) where
  compl_compl p := Prod.ext (Ortholattice.compl_compl p.1) (Ortholattice.compl_compl p.2)
  compl_anti h := ⟨Ortholattice.compl_anti h.1, Ortholattice.compl_anti h.2⟩
  inf_compl_eq_bot p :=
    Prod.ext (Ortholattice.inf_compl_eq_bot p.1) (Ortholattice.inf_compl_eq_bot p.2)
  sup_compl_eq_top p :=
    Prod.ext (Ortholattice.sup_compl_eq_top p.1) (Ortholattice.sup_compl_eq_top p.2)

/-- Coordinatewise orthomodular lattice structure on the binary product `L₁ × L₂` of orthomodular
lattices. -/
instance instComplOrthomodularLattice {L₁ L₂ : Type*}
    [ComplOrthomodularLattice L₁] [ComplOrthomodularLattice L₂] :
    ComplOrthomodularLattice (L₁ × L₂) where
  orthomodular h :=
    Prod.ext (ComplOrthomodularLattice.orthomodular h.1)
      (ComplOrthomodularLattice.orthomodular h.2)

/-- Binary products of $\sigma$-complete ortholattices are $\sigma$-complete. -/
instance instOrtholatticeIsSigmaComplete {L₁ L₂ : Type*} [Ortholattice L₁] [Ortholattice L₂]
    [Ortholattice.IsSigmaComplete L₁] [Ortholattice.IsSigmaComplete L₂] :
    Ortholattice.IsSigmaComplete (L₁ × L₂) where
  exists_isLUB_of_countable S hS := by
    obtain ⟨a, ha⟩ := Ortholattice.IsSigmaComplete.exists_isLUB_of_countable
      (Prod.fst '' S) (hS.image _)
    obtain ⟨b, hb⟩ := Ortholattice.IsSigmaComplete.exists_isLUB_of_countable
      (Prod.snd '' S) (hS.image _)
    exact ⟨(a, b), isLUB_prod.mpr ⟨ha, hb⟩⟩

end Prod

namespace Ortholattice

/-- A binary product `L₁ × L₂` of ortholattices is $\sigma$-complete if and only if both factors
are $\sigma$-complete. -/
theorem isSigmaComplete_prod_iff {L₁ L₂ : Type*} [Ortholattice L₁] [Ortholattice L₂] :
    Ortholattice.IsSigmaComplete (L₁ × L₂) ↔
      Ortholattice.IsSigmaComplete L₁ ∧ Ortholattice.IsSigmaComplete L₂ := by
  refine ⟨fun _ ↦ ⟨⟨fun S hS ↦ ?_⟩, ⟨fun S hS ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨p, hp⟩ := Ortholattice.IsSigmaComplete.exists_isLUB_of_countable
      ((fun x : L₁ ↦ (x, (⊥ : L₂))) '' S) (hS.image _)
    have hp1 := (isLUB_prod.mp hp).1
    rw [Set.image_image] at hp1
    exact ⟨p.1, by simpa only [Set.image_id'] using hp1⟩
  · obtain ⟨p, hp⟩ := Ortholattice.IsSigmaComplete.exists_isLUB_of_countable
      ((fun y : L₂ ↦ ((⊥ : L₁), y)) '' S) (hS.image _)
    have hp2 := (isLUB_prod.mp hp).2
    rw [Set.image_image] at hp2
    exact ⟨p.2, by simpa only [Set.image_id'] using hp2⟩

end Ortholattice

end InstancesAndTransfers

/-! ### Equivalence of pairwise-orthogonal and unrestricted $\sigma$-completeness in OMLs -/

namespace Ortholattice

section Orthogonalization

variable {L : Type*} [Ortholattice L]

/-- Cumulative finite join sequence `partialSupSeq x n = x 0 ⊔ ⋯ ⊔ x n` of a sequence
`x : ℕ → L`. -/
def partialSupSeq (x : ℕ → L) : ℕ → L
  | 0 => x 0
  | n + 1 => partialSupSeq x n ⊔ x (n + 1)

/-- Base evaluation `partialSupSeq x 0 = x 0`. -/
@[simp, grind =]
lemma partialSupSeq_zero (x : ℕ → L) : partialSupSeq x 0 = x 0 := rfl

/-- Step evaluation `partialSupSeq x (n + 1) = partialSupSeq x n ⊔ x (n + 1)`. -/
@[simp, grind =]
lemma partialSupSeq_succ (x : ℕ → L) (n : ℕ) :
    partialSupSeq x (n + 1) = partialSupSeq x n ⊔ x (n + 1) :=
  rfl

/-- Orthogonalized increment sequence associated with `x : ℕ → L`:
`orthDisjointSeq x 0 = x 0` and
`orthDisjointSeq x (n + 1) = partialSupSeq x (n + 1) ⊓ (partialSupSeq x n)ᶜ`. -/
def orthDisjointSeq (x : ℕ → L) : ℕ → L
  | 0 => x 0
  | n + 1 => partialSupSeq x (n + 1) ⊓ (partialSupSeq x n)ᶜ

/-- Base evaluation `orthDisjointSeq x 0 = x 0`. -/
@[simp, grind =]
lemma orthDisjointSeq_zero (x : ℕ → L) : orthDisjointSeq x 0 = x 0 := rfl

/-- Step evaluation `orthDisjointSeq x (n + 1) = partialSupSeq x (n + 1) ⊓ (partialSupSeq x n)ᶜ`. -/
@[simp, grind =]
lemma orthDisjointSeq_succ (x : ℕ → L) (n : ℕ) :
    orthDisjointSeq x (n + 1) = partialSupSeq x (n + 1) ⊓ (partialSupSeq x n)ᶜ :=
  rfl

/-- The cumulative finite join sequence `partialSupSeq x` is monotone. -/
theorem partialSupSeq_mono (x : ℕ → L) : Monotone (partialSupSeq x) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- Each term `x n` lies below `partialSupSeq x n`. -/
theorem le_partialSupSeq (x : ℕ → L) (n : ℕ) : x n ≤ partialSupSeq x n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact le_sup_right

/-- Each orthogonalized increment `orthDisjointSeq x n` lies below `partialSupSeq x n`. -/
theorem orthDisjointSeq_le_partialSupSeq (x : ℕ → L) (n : ℕ) :
    orthDisjointSeq x n ≤ partialSupSeq x n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

end Orthogonalization

section OrthomodularSigmaEquiv

variable {L : Type*} [ComplOrthomodularLattice L]

/-- By Husimi's orthomodular law applied to `partialSupSeq x n ≤ partialSupSeq x (n + 1)`, each
step of `partialSupSeq x` decomposes as `partialSupSeq x n ⊔ orthDisjointSeq x (n + 1)`. -/
theorem partialSupSeq_succ_eq_sup_orthDisjointSeq (x : ℕ → L) (n : ℕ) :
    partialSupSeq x (n + 1) = partialSupSeq x n ⊔ orthDisjointSeq x (n + 1) := by
  rw [orthDisjointSeq_succ]
  exact ComplOrthomodularLattice.orthomodular
    (le_sup_left : partialSupSeq x n ≤ partialSupSeq x (n + 1))

/-- Every cumulative join `partialSupSeq x n` equals the finite join of the orthogonalized
increments `orthDisjointSeq x k` for `k ≤ n`. -/
theorem partialSupSeq_eq_finset_sup (x : ℕ → L) (n : ℕ) :
    partialSupSeq x n = (Finset.range (n + 1)).sup (orthDisjointSeq x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.sup_insert, sup_comm, ← ih]
    exact partialSupSeq_succ_eq_sup_orthDisjointSeq x k

private lemma orthDisjointSeq_orthogonal_of_lt {x : ℕ → L} {m n : ℕ} (hmn : m < n) :
    orthDisjointSeq x m ≤ (orthDisjointSeq x n)ᶜ := by
  cases n with
  | zero => exact (Nat.not_lt_zero m hmn).elim
  | succ k =>
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
    have hm_le : orthDisjointSeq x m ≤ partialSupSeq x k :=
      (orthDisjointSeq_le_partialSupSeq x m).trans (partialSupSeq_mono x hmk)
    have hk_le : partialSupSeq x k ≤ (orthDisjointSeq x (k + 1))ᶜ :=
      le_compl_iff_le_compl.mpr (by rw [orthDisjointSeq_succ]; exact inf_le_right)
    exact hm_le.trans hk_le

/-- Distinct terms of `orthDisjointSeq x` are mutually orthogonal (`orthDisjointSeq x m ≤
(orthDisjointSeq x n)ᶜ` for `m ≠ n`). -/
theorem orthDisjointSeq_orthogonal {x : ℕ → L} {m n : ℕ} (hmn : m ≠ n) :
    orthDisjointSeq x m ≤ (orthDisjointSeq x n)ᶜ := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact orthDisjointSeq_orthogonal_of_lt hlt
  · exact le_compl_iff_le_compl.mpr (orthDisjointSeq_orthogonal_of_lt hgt)

/-- The range of `orthDisjointSeq x` is pairwise orthogonal in `L`. -/
theorem pairwise_orthogonal_range_orthDisjointSeq (x : ℕ → L) :
    (Set.range (orthDisjointSeq x)).Pairwise (fun a b ↦ a ≤ bᶜ) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  exact orthDisjointSeq_orthogonal (fun h ↦ hne (congrArg (orthDisjointSeq x) h))

/-- In an orthomodular lattice, `orthDisjointSeq x` and `x` share the exact same upper bounds. -/
theorem upperBounds_range_orthDisjointSeq_eq (x : ℕ → L) :
    upperBounds (Set.range (orthDisjointSeq x)) = upperBounds (Set.range x) := by
  ext u
  constructor
  · rintro hu _ ⟨n, rfl⟩
    have hps : partialSupSeq x n ≤ u := by
      rw [partialSupSeq_eq_finset_sup]
      exact Finset.sup_le fun k _ ↦ hu (Set.mem_range_self k)
    exact (le_partialSupSeq x n).trans hps
  · rintro hu _ ⟨n, rfl⟩
    have hps : ∀ k : ℕ, partialSupSeq x k ≤ u := by
      intro k
      induction k with
      | zero => exact hu (Set.mem_range_self 0)
      | succ m ih => exact sup_le ih (hu (Set.mem_range_self (m + 1)))
    exact (orthDisjointSeq_le_partialSupSeq x n).trans (hps n)

/-- In an orthomodular lattice, `d` is the least upper bound of `Set.range (orthDisjointSeq x)` if
and only if `d` is the least upper bound of `Set.range x`. -/
theorem isLUB_range_orthDisjointSeq_iff (x : ℕ → L) (d : L) :
    IsLUB (Set.range (orthDisjointSeq x)) d ↔ IsLUB (Set.range x) d := by
  simp only [IsLUB, IsLeast, upperBounds_range_orthDisjointSeq_eq]

/-- In any orthomodular lattice, pairwise-orthogonal $\sigma$-completeness implies full
$\sigma$-completeness. -/
theorem isSigmaComplete_of_isOrthogonalSigmaComplete (h : IsOrthogonalSigmaComplete L) :
    IsSigmaComplete L := by
  rw [isSigmaComplete_iff_forall_seq]
  intro x
  obtain ⟨d, hd⟩ := h (Set.range (orthDisjointSeq x)) (Set.countable_range _)
    (pairwise_orthogonal_range_orthDisjointSeq x)
  exact ⟨d, (isLUB_range_orthDisjointSeq_iff x d).mp hd⟩

/-- On any orthomodular lattice `L`, $\sigma$-completeness is equivalent to pairwise-orthogonal
$\sigma$-completeness. -/
theorem isSigmaComplete_iff_isOrthogonalSigmaComplete :
    IsSigmaComplete L ↔ IsOrthogonalSigmaComplete L :=
  ⟨fun _ ↦ IsSigmaComplete.isOrthogonalSigmaComplete, isSigmaComplete_of_isOrthogonalSigmaComplete⟩

/-- On any orthomodular lattice `L`, $\sigma$-completeness is equivalent to nonzero
pairwise-orthogonal $\sigma$-completeness. -/
theorem isSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete :
    IsSigmaComplete L ↔ IsNonzeroOrthogonalSigmaComplete L :=
  isSigmaComplete_iff_isOrthogonalSigmaComplete.trans
    isOrthogonalSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete

variable (L) in
/-- Six-way `List.TFAE` equivalence on an orthomodular lattice `L` uniting `IsSigmaComplete L`,
`IsOrthogonalSigmaComplete L`, `IsNonzeroOrthogonalSigmaComplete L`, sequence least upper bounds,
countable greatest lower bounds, and sequence greatest lower bounds. -/
theorem isSigmaComplete_tfae :
    List.TFAE
      [IsSigmaComplete L,
       IsOrthogonalSigmaComplete L,
       IsNonzeroOrthogonalSigmaComplete L,
       ∀ f : ℕ → L, ∃ a : L, IsLUB (Set.range f) a,
       ∀ S : Set L, S.Countable → ∃ a : L, IsGLB S a,
       ∀ f : ℕ → L, ∃ a : L, IsGLB (Set.range f) a] := by
  refine List.tfae_of_forall (b := IsSigmaComplete L) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSigmaComplete_iff_isOrthogonalSigmaComplete.symm
  · exact isSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete.symm
  · exact isSigmaComplete_iff_forall_seq.symm
  · exact isSigmaComplete_iff_forall_isGLB.symm
  · exact isSigmaComplete_iff_forall_seq_isGLB.symm

end OrthomodularSigmaEquiv

end Ortholattice

/-! ### Hilbert-subspace positive witness, Boolean negative witness, and sharpness -/

namespace ClosedSubmodule

/-- The orthomodular lattice `ClosedSubmodule 𝕜 E` of closed subspaces of a Hilbert space `E` is
$\sigma$-complete. -/
instance instOrtholatticeIsSigmaComplete {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Ortholattice.IsSigmaComplete (ClosedSubmodule 𝕜 E) where
  exists_isLUB_of_countable S _ := ⟨sSup S, isLUB_sSup S⟩

/-- The closed subspaces of the real Hilbert plane `EuclideanSpace ℝ (Fin 2)` form a
$\sigma$-complete orthomodular lattice. -/
theorem isSigmaComplete_euclideanFin2 :
    Ortholattice.IsSigmaComplete (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  inferInstance

/-- `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_euclideanFin2 :
    Nontrivial (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hmem :
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        (⊤ : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
    trivial
  rw [← h, mem_bot] at hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
  simp at h0

end ClosedSubmodule

namespace Ortholattice

/-- Positive non-Boolean witness: `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` is a nontrivial,
non-distributive, $\sigma$-complete orthomodular lattice. -/
theorem exists_nontrivial_non_distrib_complOrthomodular_isSigmaComplete :
    ∃ (L : Type) (_ : ComplOrthomodularLattice L),
      Nontrivial L ∧ IsSigmaComplete L ∧ ∃ X Y Z : L, X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) :=
  ⟨ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)), inferInstance,
    ClosedSubmodule.nontrivial_euclideanFin2, ClosedSubmodule.isSigmaComplete_euclideanFin2,
    ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2⟩

/-- Boolean negative witness: `BooleanAlgebra.FiniteCofiniteNat` is not $\sigma$-complete as an
ortholattice. -/
theorem not_isSigmaComplete_finiteCofiniteNat :
    ¬ IsSigmaComplete BooleanAlgebra.FiniteCofiniteNat := by
  rw [BooleanAlgebra.ortholatticeIsSigmaComplete_iff]
  exact BooleanAlgebra.not_isSigmaComplete_finiteCofiniteNat

/-- Because `BooleanAlgebra.FiniteCofiniteNat` is orthomodular, it also fails pairwise-orthogonal
$\sigma$-completeness. -/
theorem not_isOrthogonalSigmaComplete_finiteCofiniteNat :
    ¬ IsOrthogonalSigmaComplete BooleanAlgebra.FiniteCofiniteNat :=
  mt isSigmaComplete_of_isOrthogonalSigmaComplete not_isSigmaComplete_finiteCofiniteNat

/-- Horizontal sum of two copies of the lexicographic chain `Bool ×ₗ ℤ` bounded by `bot` and
`top`, with orthocomplementation swapping `left (b, z) ↔ right (!b, -z)`. This provides a
non-orthomodular ortholattice that is pairwise-orthogonal $\sigma$-complete yet not
$\sigma$-complete. -/
inductive SplitLex : Type
  /-- Global bottom element `⊥`. -/
  | bot : SplitLex
  /-- Left chain copy indexed by `Bool ×ₗ ℤ`. -/
  | left : Bool ×ₗ ℤ → SplitLex
  /-- Right chain copy indexed by `Bool ×ₗ ℤ`. -/
  | right : Bool ×ₗ ℤ → SplitLex
  /-- Global top element `⊤`. -/
  | top : SplitLex
  deriving DecidableEq

namespace SplitLex

/-- Bottom element of `SplitLex`. -/
instance instBot : Bot SplitLex := ⟨bot⟩

/-- Top element of `SplitLex`. -/
instance instTop : Top SplitLex := ⟨top⟩

/-- `SplitLex` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial SplitLex :=
  ⟨⟨bot, top, fun h ↦ nomatch h⟩⟩

/-- Order relation on `SplitLex`: two copies of `Bool ×ₗ ℤ` parallel between `⊥` and
`⊤`. -/
def Le : SplitLex → SplitLex → Prop
  | bot, _ => True
  | _, top => True
  | left u, left v => u ≤ v
  | right u, right v => u ≤ v
  | _, _ => False

/-- Reflexivity of `SplitLex.Le`. -/
lemma le_refl (x : SplitLex) : Le x x := by
  rcases x with _ | u | u | _ <;> first | exact trivial | exact _root_.le_rfl

/-- Transitivity of `SplitLex.Le`. -/
lemma le_trans {x y z : SplitLex} (hxy : Le x y) (hyz : Le y z) : Le x z := by
  rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _ <;>
    rcases z with _ | w | w | _
  all_goals first
    | exact trivial
    | exact False.elim hxy
    | exact False.elim hyz
    | exact _root_.le_trans hxy hyz

/-- Antisymmetry of `SplitLex.Le`. -/
lemma le_antisymm {x y : SplitLex} (hxy : Le x y) (hyx : Le y x) : x = y := by
  rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _
  all_goals first
    | rfl
    | exact False.elim hxy
    | exact False.elim hyx
    | exact congrArg left (_root_.le_antisymm hxy hyx)
    | exact congrArg right (_root_.le_antisymm hxy hyx)

/-- Partial order on `SplitLex`. -/
instance instPartialOrder : PartialOrder SplitLex where
  le := Le
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm

/-- Bounded order on `SplitLex`. -/
instance instBoundedOrder : BoundedOrder SplitLex where
  bot := bot
  bot_le x := by cases x <;> exact trivial
  top := top
  le_top x := by cases x <;> exact trivial

/-- Join operation on `SplitLex`. -/
def sup : SplitLex → SplitLex → SplitLex
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | left u, left v => left (max u v)
  | right u, right v => right (max u v)
  | left _, right _ => top
  | right _, left _ => top

/-- Meet operation on `SplitLex`. -/
def inf : SplitLex → SplitLex → SplitLex
  | bot, _ => bot
  | _, bot => bot
  | top, y => y
  | x, top => x
  | left u, left v => left (min u v)
  | right u, right v => right (min u v)
  | left _, right _ => bot
  | right _, left _ => bot

/-- Lattice structure on `SplitLex`. -/
instance instLattice : Lattice SplitLex where
  sup := sup
  le_sup_left x y := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _
    all_goals first
      | exact trivial
      | exact _root_.le_rfl
      | exact _root_.le_max_left (α := Bool ×ₗ ℤ) _ _
  le_sup_right x y := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _
    all_goals first
      | exact trivial
      | exact _root_.le_rfl
      | exact _root_.le_max_right (α := Bool ×ₗ ℤ) _ _
  sup_le x y z hx hy := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _ <;>
      rcases z with _ | w | w | _
    all_goals first
      | exact trivial
      | exact hx
      | exact hy
      | exact _root_.max_le (α := Bool ×ₗ ℤ) hx hy
  inf := inf
  inf_le_left x y := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _ <;>
      first
        | exact trivial
        | exact _root_.le_rfl
        | exact _root_.min_le_left (α := Bool ×ₗ ℤ) _ _
  inf_le_right x y := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _ <;>
      first
        | exact trivial
        | exact _root_.le_rfl
        | exact _root_.min_le_right (α := Bool ×ₗ ℤ) _ _
  le_inf x y z hx hy := by
    rcases x with _ | u | u | _ <;> rcases y with _ | v | v | _ <;>
      rcases z with _ | w | w | _
    all_goals first
      | exact trivial
      | exact hx
      | exact hy
      | exact _root_.le_min (α := Bool ×ₗ ℤ) hx hy

/-- Order-reversing involution on `Bool ×ₗ ℤ` sending `(b, z)` to `(!b, -z)`. -/
def negLex (p : Bool ×ₗ ℤ) : Bool ×ₗ ℤ :=
  toLex (!(ofLex p).1, -(ofLex p).2)

@[simp]
lemma negLex_negLex (p : Bool ×ₗ ℤ) : negLex (negLex p) = p := by
  cases p with | _ p =>
  rcases p with ⟨b, z⟩
  simp [negLex]

private lemma negLex_anti {p q : Bool ×ₗ ℤ} (h : p ≤ q) : negLex q ≤ negLex p := by
  cases p with | _ p =>
  cases q with | _ q =>
  rcases p with ⟨b₁, z₁⟩
  rcases q with ⟨b₂, z₂⟩
  simp only [negLex, Prod.Lex.toLex_le_toLex] at h ⊢
  rcases h with hlt | ⟨rfl, hz⟩
  · cases b₁ <;> cases b₂ <;> simp_all
  · exact Or.inr ⟨rfl, neg_le_neg hz⟩

/-- Orthocomplementation on `SplitLex`, swapping `bot ↔ top` and
`left p ↔ right (negLex p)`. -/
def compl : SplitLex → SplitLex
  | bot => top
  | left p => right (negLex p)
  | right p => left (negLex p)
  | top => bot

/-- `Compl` instance on `SplitLex`. -/
instance instCompl : Compl SplitLex := ⟨compl⟩

/-- Ortholattice instance on `SplitLex`. -/
instance instOrtholattice : Ortholattice SplitLex where
  compl_compl x := by
    rcases x with _ | p | p | _ <;> simp [Compl.compl, compl]
  compl_anti {x y} h := by
    rcases x with _ | p | p | _ <;> rcases y with _ | q | q | _
    all_goals first
      | exact trivial
      | exact False.elim h
      | exact negLex_anti h
  inf_compl_eq_bot x := by
    rcases x with _ | p | p | _ <;> rfl
  sup_compl_eq_top x := by
    rcases x with _ | p | p | _ <;> rfl

/-- Definitional identification of `⊥` with `SplitLex.bot`. -/
lemma bot_eq_bot : bot = (⊥ : SplitLex) := rfl

/-- Definitional identification of `⊤` with `SplitLex.top`. -/
lemma top_eq_top : top = (⊤ : SplitLex) := rfl

/-- Definitional characterization of `≤` on `SplitLex`. -/
lemma le_def {x y : SplitLex} : x ≤ y ↔ Le x y := Iff.rfl

/-- Left-chain elements satisfy `left u ≤ left v ↔ u ≤ v`. -/
@[simp, grind =]
lemma left_le_left_iff {u v : Bool ×ₗ ℤ} : left u ≤ left v ↔ u ≤ v := Iff.rfl

/-- Right-chain elements satisfy `right u ≤ right v ↔ u ≤ v`. -/
@[simp, grind =]
lemma right_le_right_iff {u v : Bool ×ₗ ℤ} : right u ≤ right v ↔ u ≤ v := Iff.rfl

/-- No left-chain element lies below a right-chain element. -/
@[simp]
lemma not_left_le_right (u v : Bool ×ₗ ℤ) : ¬ left u ≤ right v := id

/-- No right-chain element lies below a left-chain element. -/
@[simp]
lemma not_right_le_left (u v : Bool ×ₗ ℤ) : ¬ right u ≤ left v := id

/-- Evaluation of `(left p)ᶜ` in `SplitLex`. -/
@[simp, grind =]
lemma compl_left (p : Bool ×ₗ ℤ) : (left p)ᶜ = right (negLex p) := rfl

/-- Evaluation of `(right p)ᶜ` in `SplitLex`. -/
@[simp, grind =]
lemma compl_right (p : Bool ×ₗ ℤ) : (right p)ᶜ = left (negLex p) := rfl

/-- `SplitLex` violates Husimi's orthomodular law. -/
theorem not_orthomodular :
    ¬ ∀ ⦃x y : SplitLex⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  intro hom
  have hle : left (toLex (false, (0 : ℤ))) ≤ left (toLex (false, (1 : ℤ))) := by
    rw [left_le_left_iff, Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨rfl, by omega⟩
  have heq := hom hle
  have hinf : left (toLex (false, (1 : ℤ))) ⊓ (left (toLex (false, (0 : ℤ))))ᶜ = ⊥ := by
    rw [compl_left]
    rfl
  rw [hinf, sup_bot_eq] at heq
  have h01 : (toLex (false, (1 : ℤ)) : Bool ×ₗ ℤ) = toLex (false, (0 : ℤ)) :=
    left.inj heq
  have h10 : (1 : ℤ) = 0 := congrArg (fun p : Bool ×ₗ ℤ ↦ (ofLex p).2) h01
  omega

private lemma isLUB_finset_sup_id (s : Finset SplitLex) :
    IsLUB (s : Set SplitLex) (s.sup id) :=
  Finset.isLUB_sup_id

/-- Every countable pairwise-orthogonal set of nonzero elements in `SplitLex` has at
most two elements (at most `⊤`, or at most one left element and one right element), hence is finite
and admits a least upper bound. -/
theorem isNonzeroOrthogonalSigmaComplete :
    Ortholattice.IsNonzeroOrthogonalSigmaComplete SplitLex := by
  intro D _ hne hpw
  have htop_mem : (⊤ : SplitLex) ∈ D → D = {⊤} := by
    intro htop
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ htop⟩
    by_contra hxtop
    have hle : (⊤ : SplitLex) ≤ xᶜ := hpw htop hx (Ne.symm hxtop)
    have hxc : xᶜ = ⊤ := top_le_iff.mp hle
    exact hne x hx (Ortholattice.compl_eq_top.mp hxc)
  by_cases htop : (⊤ : SplitLex) ∈ D
  · rw [htop_mem htop]
    exact ⟨⊤, isLUB_singleton⟩
  · have hleft_uniq : ∀ u v : Bool ×ₗ ℤ, left u ∈ D → left v ∈ D → u = v := by
      intro u v hu hv
      by_contra huv
      have hle : left u ≤ (left v)ᶜ := hpw hu hv (fun h ↦ huv (left.inj h))
      rw [compl_left] at hle
      exact not_left_le_right u (negLex v) hle
    have hright_uniq : ∀ u v : Bool ×ₗ ℤ, right u ∈ D → right v ∈ D → u = v := by
      intro u v hu hv
      by_contra huv
      have hle : right u ≤ (right v)ᶜ := hpw hu hv (fun h ↦ huv (right.inj h))
      rw [compl_right] at hle
      exact not_right_le_left u (negLex v) hle
    have hfin : D.Finite := by
      by_cases hl : ∃ u : Bool ×ₗ ℤ, left u ∈ D
      · rcases hl with ⟨u₀, hu₀⟩
        by_cases hr : ∃ v : Bool ×ₗ ℤ, right v ∈ D
        · rcases hr with ⟨v₀, hv₀⟩
          refine (Set.Finite.insert (left u₀) (Set.finite_singleton (right v₀))).subset ?_
          intro x hx
          rcases x with _ | u | v | _
          · exact (hne ⊥ hx rfl).elim
          · exact Or.inl (congrArg left (hleft_uniq u u₀ hx hu₀))
          · exact Or.inr (congrArg right (hright_uniq v v₀ hx hv₀))
          · exact (htop hx).elim
        · refine (Set.finite_singleton (left u₀)).subset ?_
          intro x hx
          rcases x with _ | u | v | _
          · exact (hne ⊥ hx rfl).elim
          · exact congrArg left (hleft_uniq u u₀ hx hu₀)
          · exact (hr ⟨v, hx⟩).elim
          · exact (htop hx).elim
      · by_cases hr : ∃ v : Bool ×ₗ ℤ, right v ∈ D
        · rcases hr with ⟨v₀, hv₀⟩
          refine (Set.finite_singleton (right v₀)).subset ?_
          intro x hx
          rcases x with _ | u | v | _
          · exact (hne ⊥ hx rfl).elim
          · exact (hl ⟨u, hx⟩).elim
          · exact congrArg right (hright_uniq v v₀ hx hv₀)
          · exact (htop hx).elim
        · have hempty : D = ∅ := by
            ext x
            refine ⟨fun hx ↦ ?_, False.elim⟩
            rcases x with _ | u | v | _
            · exact hne ⊥ hx rfl
            · exact hl ⟨u, hx⟩
            · exact hr ⟨v, hx⟩
            · exact htop hx
          rw [hempty]
          exact Set.finite_empty
    exact ⟨hfin.toFinset.sup id, by
      simpa only [Set.Finite.coe_toFinset] using isLUB_finset_sup_id hfin.toFinset⟩

/-- `SplitLex` is pairwise-orthogonal $\sigma$-complete. -/
theorem isOrthogonalSigmaComplete :
    Ortholattice.IsOrthogonalSigmaComplete SplitLex :=
  Ortholattice.isOrthogonalSigmaComplete_iff_isNonzeroOrthogonalSigmaComplete.mpr
    isNonzeroOrthogonalSigmaComplete

/-- `SplitLex` is not $\sigma$-complete: the countable set
`{left (toLex (false, (n : ℤ))) | n : ℕ}` has no least upper bound. -/
theorem not_isSigmaComplete : ¬ Ortholattice.IsSigmaComplete SplitLex := by
  intro hsc
  let S : Set SplitLex :=
    Set.range (fun n : ℕ ↦ left (toLex (false, (n : ℤ))))
  obtain ⟨d, hd⟩ := hsc.exists_isLUB_of_countable S (Set.countable_range _)
  have hub_true : ∀ m : ℤ, left (toLex (true, m)) ∈ upperBounds S := by
    rintro m _ ⟨n, rfl⟩
    rw [left_le_left_iff, Prod.Lex.toLex_le_toLex]
    exact Or.inl Bool.false_lt_true
  rcases d with _ | p | p | _
  · have hbot : left (toLex (false, (0 : ℤ))) ≤ ⊥ := hd.1 ⟨0, rfl⟩
    exact hbot
  · cases p with | _ p =>
    rcases p with ⟨b, z⟩
    cases b with
    | false =>
      let n : ℕ := Int.toNat (max 0 z) + 1
      have hle : left (toLex (false, (n : ℤ))) ≤ left (toLex (false, z)) := hd.1 ⟨n, rfl⟩
      rw [left_le_left_iff, Prod.Lex.toLex_le_toLex] at hle
      rcases hle with hlt | ⟨_, hz⟩
      · exact (lt_irrefl false hlt).elim
      · have hn_gt : z < (n : ℤ) := by
          dsimp only [n]
          omega
        exact (not_le_of_gt hn_gt hz).elim
    | true =>
      have hle : left (toLex (true, z)) ≤ left (toLex (true, z - 1)) :=
        hd.2 (hub_true (z - 1))
      rw [left_le_left_iff, Prod.Lex.toLex_le_toLex] at hle
      rcases hle with hlt | ⟨_, hz⟩
      · exact (lt_irrefl true hlt).elim
      · omega
  · have hlr : left (toLex (false, (0 : ℤ))) ≤ right p := hd.1 ⟨0, rfl⟩
    exact not_left_le_right _ _ hlr
  · have htop : (⊤ : SplitLex) ≤ left (toLex (true, (0 : ℤ))) :=
      hd.2 (hub_true 0)
    exact htop

end SplitLex

/-- Sharpness witness for `isSigmaComplete_of_isOrthogonalSigmaComplete`: there exists a
nontrivial ortholattice that is pairwise-orthogonal $\sigma$-complete yet not $\sigma$-complete. -/
theorem exists_nontrivial_isOrthogonalSigmaComplete_not_isSigmaComplete :
    ∃ (L : Type) (_ : Ortholattice L),
      Nontrivial L ∧ IsOrthogonalSigmaComplete L ∧ ¬ IsSigmaComplete L :=
  ⟨SplitLex, inferInstance, inferInstance,
    SplitLex.isOrthogonalSigmaComplete, SplitLex.not_isSigmaComplete⟩

end Ortholattice

