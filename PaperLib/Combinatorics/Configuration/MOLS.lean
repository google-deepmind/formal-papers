module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.LatinSquare.Orthogonality

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Projective Completion–Deletion Equivalences and Mutually Orthogonal Latin Squares

Canonical completion–deletion isomorphisms for arbitrary (finite or infinite) affine and projective
planes, the two-way constructive bridge between finite affine planes of order `n ≥ 2` and complete
sets of `n - 1` mutually orthogonal Latin squares (`LatinSquare.AreMutuallyOrthogonal`), the
three-way `List.TFAE` existence equivalence, prime-power constructions via finite fields, and
`[Nontrivial]` positive, negative, and sharpness witnesses.

## Main declarations

- `LatinSquare.congr`, `LatinSquare.ExistsCompleteMOLS`,
  `LatinSquare.existsCompleteMOLS_of_card_eq`, `LatinSquare.existsCompleteMOLS_of_card_field`,
  `LatinSquare.existsCompleteMOLS_of_prime`, `LatinSquare.existsCompleteMOLS_of_prime_pow`:
  equivalence transport and complete-MOLS existence predicate and finite-field constructions.
- `Configuration.Iso.directionEquiv`, `Configuration.Iso.completionIso`,
  `Configuration.Iso.residualIso`, `Configuration.residualDirectionEquivPointsOn`,
  `Configuration.completionResidualIso`, `Configuration.residualCompletionIso`,
  `Configuration.isoOfResidualIso`, `Configuration.nonempty_iso_of_residual_iso`: canonical
  projective completion and affine deletion isomorphisms on arbitrary planes.
- `Configuration.MOLSLine`, `Configuration.instAffinePlaneMOLS`, `Configuration.affineOrder_mols`,
  `Configuration.AffinePlane.exists_completeMOLS`, `Configuration.AffinePlane.completeMOLS`,
  `Configuration.AffinePlane.areMutuallyOrthogonal_completeMOLS`: two-way constructive bridge
  between finite affine planes of order `n ≥ 2` and complete sets of `n - 1` MOLS.
- `Configuration.ExistsFiniteAffinePlane`, `Configuration.ExistsFiniteProjectivePlane`,
  `Configuration.existsFiniteAffinePlane_iff_existsFiniteProjectivePlane`,
  `Configuration.existsFiniteAffinePlane_iff_existsCompleteMOLS`,
  `Configuration.tfae_exists_finiteAffinePlane_finiteProjectivePlane_completeMOLS`,
  `Configuration.existsFiniteAffinePlane_of_card_field`,
  `Configuration.existsFiniteProjectivePlane_of_card_field`,
  `Configuration.existsFiniteAffinePlane_of_prime`,
  `Configuration.existsFiniteProjectivePlane_of_prime`,
  `Configuration.existsFiniteAffinePlane_of_prime_pow`,
  `Configuration.existsFiniteProjectivePlane_of_prime_pow`: order-`n` existence predicates,
  three-way `List.TFAE`, prime-power constructions, and `[Nontrivial]` witnesses.
-/

@[expose] public section

/-! ### Latin square equivalence transport and complete MOLS existence -/

namespace LatinSquare

section TransportAndCompleteMOLS

variable {α β ι ι' : Type*}
/-- Transport a bundled Latin square `L` along a bijection `e : α ≃ β` by conjugating rows,
columns, and symbols simultaneously. -/
def congr (L : LatinSquare α) (e : α ≃ β) : LatinSquare β where
  toFun x y := e (L (e.symm x) (e.symm y))
  row_bijective x := e.bijective.comp ((L.row_bijective (e.symm x)).comp e.symm.bijective)
  col_bijective y := e.bijective.comp ((L.col_bijective (e.symm y)).comp e.symm.bijective)

/-- Definitional unfolding of `LatinSquare.congr`. -/
lemma congr_def (L : LatinSquare α) (e : α ≃ β) :
    L.congr e =
      ⟨fun x y ↦ e (L (e.symm x) (e.symm y)),
        fun x ↦ e.bijective.comp ((L.row_bijective (e.symm x)).comp e.symm.bijective),
        fun y ↦ e.bijective.comp ((L.col_bijective (e.symm y)).comp e.symm.bijective)⟩ := rfl

@[simp, grind =] lemma congr_apply (L : LatinSquare α) (e : α ≃ β) (x y : β) :
    L.congr e x y = e (L (e.symm x) (e.symm y)) := rfl

/-- Transporting two orthogonal Latin squares along a common bijection preserves orthogonality. -/
theorem Orthogonal.congr {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (e : α ≃ β) :
    (L₁.congr e).Orthogonal (L₂.congr e) := by
  have hcomp :
      (fun p : β × β ↦ (L₁.congr e p.1 p.2, L₂.congr e p.1 p.2)) =
        (e.prodCongr e) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘
          (e.symm.prodCongr e.symm) := by
    ext ⟨x, y⟩ <;> rfl
  rw [orthogonal_iff, hcomp]
  exact (e.prodCongr e).bijective.comp (h.comp (e.symm.prodCongr e.symm).bijective)

/-- Reindexing and transporting a mutually orthogonal family along bijections preserves mutual
orthogonality. -/
theorem AreMutuallyOrthogonal.congr {F : ι → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (eι : ι' ≃ ι) (eα : α ≃ β) :
    AreMutuallyOrthogonal (fun k ↦ (F (eι k)).congr eα) :=
  fun _ _ hne ↦ (hF (eι.injective.ne hne)).congr eα

/-- Existence of a complete set of `n - 1` mutually orthogonal Latin squares of order `n` on
`Fin n`. -/
def ExistsCompleteMOLS (n : ℕ) : Prop :=
  ∃ F : Fin (n - 1) → LatinSquare (Fin n), AreMutuallyOrthogonal F

/-- Definitional unfolding of `LatinSquare.ExistsCompleteMOLS`. -/
lemma existsCompleteMOLS_def (n : ℕ) :
    ExistsCompleteMOLS n =
      (∃ F : Fin (n - 1) → LatinSquare (Fin n), AreMutuallyOrthogonal F) := rfl

@[simp, grind =] lemma existsCompleteMOLS_iff {n : ℕ} :
    ExistsCompleteMOLS n ↔
      ∃ F : Fin (n - 1) → LatinSquare (Fin n), AreMutuallyOrthogonal F := Iff.rfl

/-- Any finite mutually orthogonal family of `|α| - 1` Latin squares on a finite carrier `α` yields
`LatinSquare.ExistsCompleteMOLS (Fintype.card α)`. -/
theorem existsCompleteMOLS_of_card_eq [Fintype α] [Fintype ι] {F : ι → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (hcard : Fintype.card ι + 1 = Fintype.card α) :
    ExistsCompleteMOLS (Fintype.card α) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eι : Fin (Fintype.card α - 1) ≃ ι :=
    (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = Fintype.card α - 1)).symm
  exact ⟨fun k ↦ (F (eι k)).congr eα, hF.congr eι eα⟩

/-- Every finite field `K` of cardinality `n` yields a complete set of `n - 1` mutually orthogonal
Latin squares of order `n`. -/
theorem existsCompleteMOLS_of_card_field {n : ℕ} (K : Type*) [Field K] [Finite K]
    (hcard : Nat.card K = n) : ExistsCompleteMOLS n := by
  classical
  cases nonempty_fintype K
  have hfn : Fintype.card K = n := Nat.card_eq_fintype_card.symm.trans hcard
  rw [← hfn]
  exact existsCompleteMOLS_of_card_eq (areMutuallyOrthogonal_linearField K)
    (Fintype.card_eq_card_units_add_one K).symm

/-- Every prime order `p` admits a complete set of `p - 1` mutually orthogonal Latin squares. -/
theorem existsCompleteMOLS_of_prime {p : ℕ} (hp : p.Prime) : ExistsCompleteMOLS p := by
  have : Fact p.Prime := ⟨hp⟩
  exact existsCompleteMOLS_of_card_field (ZMod p) (Nat.card_zmod p)

/-- Every nontrivial prime-power order `p ^ k` (`k ≠ 0`) admits a complete set of `p ^ k - 1`
mutually orthogonal Latin squares. -/
theorem existsCompleteMOLS_of_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ExistsCompleteMOLS (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  exact existsCompleteMOLS_of_card_field (GaloisField p k) (GaloisField.card p k hk)

/-- For `n ≤ 1`, `Fin (n - 1)` is empty, so `LatinSquare.ExistsCompleteMOLS n` holds vacuously
(explaining why `2 ≤ n` is sharp in the equivalence with finite affine and projective planes). -/
theorem existsCompleteMOLS_of_le_one {n : ℕ} (hn : n ≤ 1) : ExistsCompleteMOLS n :=
  ⟨fun k ↦ False.elim (by have := k.isLt; omega),
    fun i _ _ ↦ False.elim (by have := i.isLt; omega)⟩

end TransportAndCompleteMOLS

end LatinSquare

/-! ### Canonical projective completion and residual deletion isomorphisms -/

namespace Configuration

section CompletionResidualIso

section Functoriality

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

section CompletionIso

variable [AffinePlane P₁ L₁] [AffinePlane P₂ L₂]
/-- Incidence isomorphism `e` between affine planes induces a bijection on parallel classes
(`Configuration.Direction`). -/
def Iso.directionEquiv (e : Iso P₁ L₁ P₂ L₂) : Direction P₁ L₁ ≃ Direction P₂ L₂ where
  toFun := Quotient.map' e.lineEquiv (fun _ _ h ↦ e.parallel_iff.mpr h)
  invFun := Quotient.map' e.lineEquiv.symm (fun _ _ h ↦ e.symm.parallel_iff.mpr h)
  left_inv d := by
    obtain ⟨l, rfl⟩ := directionOf_surjective (P := P₁) d
    change directionOf P₁ (e.lineEquiv.symm (e.lineEquiv l)) = directionOf P₁ l
    rw [e.lineEquiv.symm_apply_apply]
  right_inv d := by
    obtain ⟨l, rfl⟩ := directionOf_surjective (P := P₂) d
    change directionOf P₂ (e.lineEquiv (e.lineEquiv.symm l)) = directionOf P₂ l
    rw [e.lineEquiv.apply_symm_apply]

@[simp, grind =] lemma Iso.directionEquiv_directionOf (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    e.directionEquiv (directionOf P₁ l) = directionOf P₂ (e.lineEquiv l) := rfl

@[simp, grind =] lemma Iso.directionEquiv_symm_directionOf (e : Iso P₁ L₁ P₂ L₂) (l : L₂) :
    e.directionEquiv.symm (directionOf P₂ l) = directionOf P₁ (e.lineEquiv.symm l) := rfl

@[simp, grind =] lemma Iso.directionEquiv_symm (e : Iso P₁ L₁ P₂ L₂) :
    e.directionEquiv.symm = e.symm.directionEquiv := rfl

/-- An incidence isomorphism `e` between affine planes induces a canonical incidence isomorphism
between their projective completions. -/
def Iso.completionIso (e : Iso P₁ L₁ P₂ L₂) :
    Iso (CompletionPoint P₁ L₁) (CompletionLine L₁)
      (CompletionPoint P₂ L₂) (CompletionLine L₂) where
  pointEquiv := e.pointEquiv.sumCongr e.directionEquiv
  lineEquiv := Equiv.optionCongr e.lineEquiv
  mem_iff' {p l} := by
    rcases p with p | d <;> rcases l with _ | l
    · exact Iff.rfl
    · exact e.mem_iff
    · exact Iff.rfl
    · change directionOf P₂ (e.lineEquiv l) = e.directionEquiv d ↔ directionOf P₁ l = d
      rw [← e.directionEquiv_directionOf l, e.directionEquiv.injective.eq_iff]

/-- Definitional unfolding of `Configuration.Iso.completionIso`. -/
lemma Iso.completionIso_def (e : Iso P₁ L₁ P₂ L₂) :
    e.completionIso =
      ⟨e.pointEquiv.sumCongr e.directionEquiv, Equiv.optionCongr e.lineEquiv,
        e.completionIso.mem_iff'⟩ := rfl

@[simp, grind =] lemma Iso.completionIso_pointEquiv_inl (e : Iso P₁ L₁ P₂ L₂) (p : P₁) :
    e.completionIso.pointEquiv (Sum.inl p) = Sum.inl (e.pointEquiv p) := rfl

@[simp, grind =] lemma Iso.completionIso_pointEquiv_inr (e : Iso P₁ L₁ P₂ L₂)
    (d : Direction P₁ L₁) :
    e.completionIso.pointEquiv (Sum.inr d) = Sum.inr (e.directionEquiv d) := rfl

@[simp, grind =] lemma Iso.completionIso_pointEquiv_symm_inl (e : Iso P₁ L₁ P₂ L₂) (p : P₂) :
    e.completionIso.pointEquiv.symm (Sum.inl p) = Sum.inl (e.pointEquiv.symm p) := rfl

@[simp, grind =] lemma Iso.completionIso_pointEquiv_symm_inr (e : Iso P₁ L₁ P₂ L₂)
    (d : Direction P₂ L₂) :
    e.completionIso.pointEquiv.symm (Sum.inr d) = Sum.inr (e.directionEquiv.symm d) := rfl

@[simp, grind =] lemma Iso.completionIso_lineEquiv_some (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    e.completionIso.lineEquiv (some l) = some (e.lineEquiv l) := rfl

@[simp, grind =] lemma Iso.completionIso_lineEquiv_none (e : Iso P₁ L₁ P₂ L₂) :
    e.completionIso.lineEquiv none = none := rfl

@[simp, grind =] lemma Iso.completionIso_lineEquiv_symm_some (e : Iso P₁ L₁ P₂ L₂) (l : L₂) :
    e.completionIso.lineEquiv.symm (some l) = some (e.lineEquiv.symm l) := rfl

@[simp, grind =] lemma Iso.completionIso_lineEquiv_symm_none (e : Iso P₁ L₁ P₂ L₂) :
    e.completionIso.lineEquiv.symm none = none := rfl

end CompletionIso

/-- Any incidence isomorphism `e` restricts to an incidence isomorphism between the residual
configurations obtained by deleting `l₀` and `e.lineEquiv l₀`. -/
def Iso.residualIso (e : Iso P₁ L₁ P₂ L₂) (l₀ : L₁) :
    Iso (ResidualPoint P₁ l₀) (ResidualLine L₁ l₀)
      (ResidualPoint P₂ (e.lineEquiv l₀)) (ResidualLine L₂ (e.lineEquiv l₀)) where
  pointEquiv :=
    { toFun := fun p ↦ ⟨e.pointEquiv p.val, mt e.mem_iff.mp p.property⟩
      invFun := fun p ↦ ⟨e.pointEquiv.symm p.val, mt e.mem_lineEquiv_iff.mpr p.property⟩
      left_inv := fun p ↦ Subtype.ext (e.pointEquiv.symm_apply_apply p.val)
      right_inv := fun p ↦ Subtype.ext (e.pointEquiv.apply_symm_apply p.val) }
  lineEquiv :=
    { toFun := fun l ↦ ⟨e.lineEquiv l.val, e.lineEquiv.injective.ne l.property⟩
      invFun := fun l ↦ ⟨e.lineEquiv.symm l.val, fun h ↦ l.property
          (e.lineEquiv.symm_apply_eq.mp h)⟩
      left_inv := fun l ↦ Subtype.ext (e.lineEquiv.symm_apply_apply l.val)
      right_inv := fun l ↦ Subtype.ext (e.lineEquiv.apply_symm_apply l.val) }
  mem_iff' := e.mem_iff

@[simp, grind =] lemma Iso.coe_residualIso_pointEquiv (e : Iso P₁ L₁ P₂ L₂) (l₀ : L₁)
    (p : ResidualPoint P₁ l₀) :
    ((e.residualIso l₀).pointEquiv p : P₂) = e.pointEquiv p.val := rfl

@[simp, grind =] lemma Iso.coe_residualIso_pointEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (l₀ : L₁)
    (p : ResidualPoint P₂ (e.lineEquiv l₀)) :
    ((e.residualIso l₀).pointEquiv.symm p : P₁) = e.pointEquiv.symm p.val := rfl

@[simp, grind =] lemma Iso.coe_residualIso_lineEquiv (e : Iso P₁ L₁ P₂ L₂) (l₀ : L₁)
    (l : ResidualLine L₁ l₀) :
    ((e.residualIso l₀).lineEquiv l : L₂) = e.lineEquiv l.val := rfl

@[simp, grind =] lemma Iso.coe_residualIso_lineEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (l₀ : L₁)
    (l : ResidualLine L₂ (e.lineEquiv l₀)) :
    ((e.residualIso l₀).lineEquiv.symm l : L₁) = e.lineEquiv.symm l.val := rfl

end Functoriality

section InverseIsos

variable {P L : Type*} [Membership P L]

section CompletionResidual

variable [ProjectivePlane P L]
/-- Parallel residual lines outside `l₀` meet `l₀` in the same projective point. -/
theorem mkPoint_eq_of_parallel_residual {l₀ : L} {l₁ l₂ : ResidualLine L l₀}
    (hpar : Parallel (ResidualPoint P l₀) l₁ l₂) :
    HasPoints.mkPoint (P := P) l₁.property = HasPoints.mkPoint (P := P) l₂.property := by
  rcases eq_or_ne l₁ l₂ with rfl | hne
  · rfl
  · have hq₀ : HasPoints.mkPoint (P := P) (Subtype.coe_ne_coe.mpr hne) ∈ l₀ :=
      (parallel_residual_iff_mkPoint_mem hne).mp hpar
    have hq := HasPoints.mkPoint_ax (P := P) (Subtype.coe_ne_coe.mpr hne)
    have h₁ := HasPoints.mkPoint_ax (P := P) l₁.property
    have h₂ := HasPoints.mkPoint_ax (P := P) l₂.property
    exact (PartialLinear.eq_of_ne_line l₁.property h₁.1 hq.1 h₁.2 hq₀).trans
      (PartialLinear.eq_of_ne_line l₂.property h₂.1 hq.2 h₂.2 hq₀).symm

/-- Canonical bijection between the parallel classes of the residual affine plane outside `l₀` and
the points lying on `l₀`, sending `[l]` to the projective intersection of `l` with `l₀`. -/
noncomputable def residualDirectionEquivPointsOn (l₀ : L) :
    Direction (ResidualPoint P l₀) (ResidualLine L l₀) ≃ {p : P // p ∈ l₀} where
  toFun := Quotient.lift
    (fun l : ResidualLine L l₀ ↦ ⟨HasPoints.mkPoint (P :=
        P) l.property, (HasPoints.mkPoint_ax l.property).2⟩)
    (fun _ _ hpar ↦ Subtype.ext (mkPoint_eq_of_parallel_residual hpar))
  invFun q :=
    let p₀ := (Nondegenerate.exists_point (P := P) l₀).choose
    have hp₀ : p₀ ∉ l₀ := (Nondegenerate.exists_point (P := P) l₀).choose_spec
    have hne : p₀ ≠ q.val := fun e ↦ hp₀ (e ▸ q.property)
    directionOf (ResidualPoint P l₀)
      ⟨HasLines.mkLine hne, fun e ↦ hp₀ (Eq.mp (congrArg (p₀ ∈ ·) e) (HasLines.mkLine_ax hne).1)⟩
  left_inv d := by
    obtain ⟨l, rfl⟩ := directionOf_surjective (P := ResidualPoint P l₀) d
    dsimp only
    set p₀ := (Nondegenerate.exists_point (P := P) l₀).choose
    have hp₀ : p₀ ∉ l₀ := (Nondegenerate.exists_point (P := P) l₀).choose_spec
    have hq : HasPoints.mkPoint (P := P) l.property ∈ l.val ∧ HasPoints.mkPoint (P :=
        P) l.property ∈ l₀ :=
      HasPoints.mkPoint_ax l.property
    have hne : p₀ ≠ HasPoints.mkPoint (P := P) l.property := fun e ↦ hp₀ (e ▸ hq.2)
    let m : ResidualLine L l₀ :=
      ⟨HasLines.mkLine hne, fun e ↦ hp₀ (Eq.mp (congrArg (p₀ ∈ ·) e) (HasLines.mkLine_ax hne).1)⟩
    change directionOf (ResidualPoint P l₀) m = directionOf (ResidualPoint P l₀) l
    rw [directionOf_eq_iff]
    by_cases hml : m = l
    · rw [hml]
    · rw [parallel_residual_iff_mkPoint_mem hml]
      have hml' : m.val ≠ l.val := Subtype.coe_ne_coe.mpr hml
      have hmk := HasPoints.mkPoint_ax (P := P) hml'
      have heq : HasPoints.mkPoint (P := P) hml' = HasPoints.mkPoint (P := P) l.property :=
        PartialLinear.eq_of_ne_line hml' hmk.1 (HasLines.mkLine_ax hne).2 hmk.2 hq.1
      exact heq ▸ hq.2
  right_inv q := by
    ext1
    dsimp only
    set p₀ := (Nondegenerate.exists_point (P := P) l₀).choose
    have hp₀ : p₀ ∉ l₀ := (Nondegenerate.exists_point (P := P) l₀).choose_spec
    have hne : p₀ ≠ q.val := fun e ↦ hp₀ (e ▸ q.property)
    have hml₀ : HasLines.mkLine (L := L) hne ≠ l₀ :=
      fun e ↦ hp₀ (Eq.mp (congrArg (p₀ ∈ ·) e) (HasLines.mkLine_ax hne).1)
    have hmk := HasPoints.mkPoint_ax (P := P) hml₀
    exact PartialLinear.eq_of_ne_line hml₀ hmk.1 (HasLines.mkLine_ax hne).2 hmk.2 q.property

@[simp, grind =] lemma coe_residualDirectionEquivPointsOn_directionOf (l₀ : L)
    (l : ResidualLine L l₀) :
    (residualDirectionEquivPointsOn l₀ (directionOf (ResidualPoint P l₀) l) : P) =
      HasPoints.mkPoint (P := P) l.property := rfl

/-- A point at infinity corresponding to direction `d` lies on a residual line `l` iff `l` has
direction `d`. -/
lemma mem_iff_eq_residualDirectionEquivPointsOn (l₀ : L)
    (d : Direction (ResidualPoint P l₀) (ResidualLine L l₀)) (l : ResidualLine L l₀) :
    (residualDirectionEquivPointsOn l₀ d : P) ∈ l.val ↔
      directionOf (ResidualPoint P l₀) l = d := by
  obtain ⟨m, rfl⟩ := directionOf_surjective (P := ResidualPoint P l₀) d
  rw [coe_residualDirectionEquivPointsOn_directionOf, directionOf_eq_iff]
  have hm := HasPoints.mkPoint_ax (P := P) m.property
  refine ⟨fun hmem ↦ ?_, fun hpar ↦ ?_⟩
  · rcases eq_or_ne l m with rfl | hne
    · exact Parallel.refl l
    · rw [parallel_residual_iff_mkPoint_mem hne]
      have hne' : l.val ≠ m.val := Subtype.coe_ne_coe.mpr hne
      have hmk := HasPoints.mkPoint_ax (P := P) hne'
      have heq : HasPoints.mkPoint (P := P) hne' = HasPoints.mkPoint (P := P) m.property :=
        PartialLinear.eq_of_ne_line hne' hmk.1 hmem hmk.2 hm.1
      exact heq ▸ hm.2
  · rw [← mkPoint_eq_of_parallel_residual hpar]
    exact (HasPoints.mkPoint_ax (P := P) l.property).1

/-- Canonical incidence isomorphism between the projective completion of the residual affine plane
at `l₀` and the original projective plane `(P, L)`, valid for arbitrary (finite or infinite)
projective planes. -/
noncomputable def completionResidualIso (l₀ : L) :
    Iso (CompletionPoint (ResidualPoint P l₀) (ResidualLine L l₀))
      (CompletionLine (ResidualLine L l₀)) P L where
  pointEquiv := by
    classical
    exact ((Equiv.refl (ResidualPoint P l₀)).sumCongr (residualDirectionEquivPointsOn l₀)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ l₀)))
  lineEquiv := by
    classical
    exact Equiv.optionSubtypeNe l₀
  mem_iff' {p l} := by
    classical
    rcases p with p | d <;> rcases l with _ | l
    · exact iff_false_intro p.property
    · exact Iff.rfl
    · exact iff_true_intro (residualDirectionEquivPointsOn l₀ d).property
    · exact mem_iff_eq_residualDirectionEquivPointsOn l₀ d l

@[simp, grind =] lemma completionResidualIso_pointEquiv_inl (l₀ : L) (p : ResidualPoint P l₀) :
    (completionResidualIso l₀).pointEquiv (Sum.inl p) = p.val := rfl

@[simp, grind =] lemma completionResidualIso_pointEquiv_inr (l₀ : L)
    (d : Direction (ResidualPoint P l₀) (ResidualLine L l₀)) :
    (completionResidualIso l₀).pointEquiv (Sum.inr d) =
      (residualDirectionEquivPointsOn l₀ d : P) := rfl

@[simp, grind =] lemma completionResidualIso_lineEquiv_some (l₀ : L) (l : ResidualLine L l₀) :
    (completionResidualIso l₀).lineEquiv (some l) = l.val := rfl

@[simp, grind =] lemma completionResidualIso_lineEquiv_none (l₀ : L) :
    (completionResidualIso l₀).lineEquiv none = l₀ := rfl

@[simp, grind =] lemma completionResidualIso_lineEquiv_symm_self (l₀ : L) :
    (completionResidualIso l₀).lineEquiv.symm l₀ = none :=
  (completionResidualIso l₀).lineEquiv.symm_apply_eq.mpr rfl

end CompletionResidual

section ResidualCompletion

variable [AffinePlane P L]
/-- Canonical incidence isomorphism between the residual affine plane of the projective completion
at the line at infinity `none` and the original affine plane `(P, L)`, valid for arbitrary
(finite or infinite) affine planes. -/
def residualCompletionIso :
    Iso (ResidualPoint (CompletionPoint P L) (none : CompletionLine L))
      (ResidualLine (CompletionLine L) none) P L where
  pointEquiv :=
    { toFun := fun | ⟨Sum.inl p, _⟩ => p | ⟨Sum.inr _, h⟩ => False.elim (h trivial)
      invFun := fun p ↦ ⟨Sum.inl p, fun h ↦ h⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, h⟩ => False.elim (h trivial)
      right_inv := fun _ ↦ rfl }
  lineEquiv :=
    { toFun := fun | ⟨some l, _⟩ => l | ⟨none, h⟩ => False.elim (h rfl)
      invFun := fun l ↦ ⟨some l, Option.some_ne_none l⟩
      left_inv := fun | ⟨some _, _⟩ => rfl | ⟨none, h⟩ => False.elim (h rfl)
      right_inv := fun _ ↦ rfl }
  mem_iff' {p l} := by
    rcases p with ⟨p | _, hp⟩
    · rcases l with ⟨_ | l, hl⟩
      · exact False.elim (hl rfl)
      · exact Iff.rfl
    · exact False.elim (hp trivial)

@[simp, grind =] lemma residualCompletionIso_pointEquiv_inl (p : P)
    (hp : (Sum.inl p : CompletionPoint P L) ∉ (none : CompletionLine L)) :
    (residualCompletionIso (P := P) (L := L)).pointEquiv ⟨Sum.inl p, hp⟩ = p := rfl

@[simp, grind =] lemma residualCompletionIso_pointEquiv_symm (p : P) :
    ((residualCompletionIso (P := P) (L := L)).pointEquiv.symm p : CompletionPoint P L) =
      Sum.inl p := rfl

@[simp, grind =] lemma residualCompletionIso_lineEquiv_some (l : L)
    (hl : (some l : CompletionLine L) ≠ none) :
    (residualCompletionIso (P := P) (L := L)).lineEquiv ⟨some l, hl⟩ = l := rfl

@[simp, grind =] lemma residualCompletionIso_lineEquiv_symm (l : L) :
    ((residualCompletionIso (P := P) (L := L)).lineEquiv.symm l : CompletionLine L) =
      some l := rfl

end ResidualCompletion

end InverseIsos

section ExtensionCorollary

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
  [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
/-- Extending an isomorphism between two residual affine planes of projective planes to an
isomorphism between the ambient projective planes sending `l₁` to `l₂`. -/
noncomputable def isoOfResidualIso (l₁ : L₁) (l₂ : L₂)
    (e : Iso (ResidualPoint P₁ l₁) (ResidualLine L₁ l₁)
      (ResidualPoint P₂ l₂) (ResidualLine L₂ l₂)) : Iso P₁ L₁ P₂ L₂ :=
  (completionResidualIso l₁).symm.trans (e.completionIso.trans (completionResidualIso l₂))

/-- Definitional unfolding of `Configuration.isoOfResidualIso`. -/
lemma isoOfResidualIso_def (l₁ : L₁) (l₂ : L₂)
    (e : Iso (ResidualPoint P₁ l₁) (ResidualLine L₁ l₁)
      (ResidualPoint P₂ l₂) (ResidualLine L₂ l₂)) :
    isoOfResidualIso l₁ l₂ e =
      (completionResidualIso l₁).symm.trans (e.completionIso.trans (completionResidualIso l₂)) :=
  rfl

@[simp, grind =] lemma isoOfResidualIso_lineEquiv_self (l₁ : L₁) (l₂ : L₂)
    (e : Iso (ResidualPoint P₁ l₁) (ResidualLine L₁ l₁)
      (ResidualPoint P₂ l₂) (ResidualLine L₂ l₂)) :
    (isoOfResidualIso l₁ l₂ e).lineEquiv l₁ = l₂ := by
  change (completionResidualIso l₂).lineEquiv
    (e.completionIso.lineEquiv ((completionResidualIso l₁).lineEquiv.symm l₁)) = l₂
  rw [completionResidualIso_lineEquiv_symm_self, Iso.completionIso_lineEquiv_none,
    completionResidualIso_lineEquiv_none]

/-- If two projective planes have isomorphic residual affine planes, then the projective planes
themselves are isomorphic. -/
theorem nonempty_iso_of_residual_iso (l₁ : L₁) (l₂ : L₂)
    (h : Nonempty (Iso (ResidualPoint P₁ l₁) (ResidualLine L₁ l₁)
      (ResidualPoint P₂ l₂) (ResidualLine L₂ l₂))) :
    Nonempty (Iso P₁ L₁ P₂ L₂) :=
  h.map (isoOfResidualIso l₁ l₂)

end ExtensionCorollary

end CompletionResidualIso

/-! ### Two-way constructive bridge between finite affine planes and complete MOLS -/

section MOLSToAffinePlane

/-- Line carrier of the net / affine plane built on `α × α` from an indexed family
`F : ι → LatinSquare α`, consisting of vertical lines, horizontal lines, and Latin-square symbol
level sets. -/
inductive MOLSLine {α ι : Type*} (F : ι → LatinSquare α) : Type _
  | vertical (x : α)
  | horizontal (y : α)
  | symbol (k : ι) (c : α)

/-- Explicit bijection identifying `Configuration.MOLSLine F` with `(α ⊕ α) ⊕ (ι × α)`. -/
def MOLSLine.equivSumProd {α ι : Type*} (F : ι → LatinSquare α) :
    MOLSLine F ≃ (α ⊕ α) ⊕ (ι × α) where
  toFun
    | .vertical x => Sum.inl (Sum.inl x)
    | .horizontal y => Sum.inl (Sum.inr y)
    | .symbol k c => Sum.inr (k, c)
  invFun
    | Sum.inl (Sum.inl x) => .vertical x
    | Sum.inl (Sum.inr y) => .horizontal y
    | Sum.inr (k, c) => .symbol k c
  left_inv | .vertical _ => rfl | .horizontal _ => rfl | .symbol _ _ => rfl
  right_inv | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl | Sum.inr (_, _) => rfl

@[simp, grind =] lemma MOLSLine.equivSumProd_vertical {α ι : Type*} (F : ι → LatinSquare α)
    (x : α) : MOLSLine.equivSumProd F (.vertical x) = Sum.inl (Sum.inl x) := rfl

@[simp, grind =] lemma MOLSLine.equivSumProd_horizontal {α ι : Type*} (F : ι → LatinSquare α)
    (y : α) : MOLSLine.equivSumProd F (.horizontal y) = Sum.inl (Sum.inr y) := rfl

@[simp, grind =] lemma MOLSLine.equivSumProd_symbol {α ι : Type*} (F : ι → LatinSquare α)
    (k : ι) (c : α) : MOLSLine.equivSumProd F (.symbol k c) = Sum.inr (k, c) := rfl

/-- `Configuration.MOLSLine F` is finite whenever `α` and `ι` are finite. -/
instance instFiniteMOLSLine {α ι : Type*} (F : ι → LatinSquare α) [Finite α] [Finite ι] :
    Finite (MOLSLine F) :=
  Finite.of_equiv _ (MOLSLine.equivSumProd F).symm

/-- Point-line incidence on `(α × α, Configuration.MOLSLine F)`. -/
def molsMem {α ι : Type*} {F : ι → LatinSquare α} : MOLSLine F → α × α → Prop
  | .vertical x, p => p.1 = x
  | .horizontal y, p => p.2 = y
  | .symbol k c, p => F k p.1 p.2 = c

/-- Canonical `Membership` instance on `(α × α, Configuration.MOLSLine F)`. -/
instance instMembershipMOLSLine {α ι : Type*} (F : ι → LatinSquare α) :
    Membership (α × α) (MOLSLine F) := ⟨molsMem⟩

@[simp, grind =] lemma mem_molsLine_vertical_iff {α ι : Type*} {F : ι → LatinSquare α}
    {p : α × α} {x : α} : p ∈ (MOLSLine.vertical x : MOLSLine F) ↔ p.1 = x := Iff.rfl

@[simp, grind =] lemma mem_molsLine_horizontal_iff {α ι : Type*} {F : ι → LatinSquare α}
    {p : α × α} {y : α} : p ∈ (MOLSLine.horizontal y : MOLSLine F) ↔ p.2 = y := Iff.rfl

@[simp, grind =] lemma mem_molsLine_symbol_iff {α ι : Type*} {F : ι → LatinSquare α}
    {p : α × α} {k : ι} {c : α} :
    p ∈ (MOLSLine.symbol k c : MOLSLine F) ↔ F k p.1 p.2 = c := Iff.rfl

private def molsLineClass {α ι : Type*} {F : ι → LatinSquare α} : MOLSLine F → Bool ⊕ ι
  | .vertical _ => Sum.inl false
  | .horizontal _ => Sum.inl true
  | .symbol k _ => Sum.inr k

private lemma molsLine_disjoint_of_same_class {α ι : Type*} {F : ι → LatinSquare α}
    {l₁ l₂ : MOLSLine F} (hcls : molsLineClass l₁ = molsLineClass l₂) (hne : l₁ ≠ l₂) :
    ∀ p : α × α, ¬ (p ∈ l₁ ∧ p ∈ l₂) := by
  match l₁, l₂, hcls with
  | .vertical _, .vertical _, _ =>
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg MOLSLine.vertical (h₁.symm.trans h₂))
  | .horizontal _, .horizontal _, _ =>
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg MOLSLine.horizontal (h₁.symm.trans h₂))
  | .symbol k₁ _, .symbol k₂ _, hcls =>
    cases Sum.inr.inj hcls
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg (MOLSLine.symbol k₁) (h₁.symm.trans h₂))

private lemma molsLine_existsUnique_inter_of_ne_class {α ι : Type*} {F : ι → LatinSquare α}
    (hF : LatinSquare.AreMutuallyOrthogonal F) {l₁ l₂ : MOLSLine F}
    (hcls : molsLineClass l₁ ≠ molsLineClass l₂) :
    ∃! p : α × α, p ∈ l₁ ∧ p ∈ l₂ := by
  cases l₁ with
  | vertical x =>
    cases l₂ with
    | vertical _ => exact False.elim (hcls rfl)
    | horizontal y => exact ⟨(x, y), ⟨rfl, rfl⟩, fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩
    | symbol k c =>
      exact ⟨(x, (F k).ldiv x c), ⟨rfl, (F k).apply_ldiv x c⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ (((F k).ldiv_eq_iff.mpr (h₁ ▸ h₂)).symm)⟩
  | horizontal y =>
    cases l₂ with
    | vertical x => exact ⟨(x, y), ⟨rfl, rfl⟩, fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₂ h₁⟩
    | horizontal _ => exact False.elim (hcls rfl)
    | symbol k c =>
      exact ⟨((F k).rdiv c y, y), ⟨rfl, (F k).apply_rdiv c y⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext (((F k).rdiv_eq_iff.mpr (h₁ ▸ h₂)).symm) h₁⟩
  | symbol k₁ c₁ =>
    cases l₂ with
    | vertical x =>
      exact ⟨(x, (F k₁).ldiv x c₁), ⟨(F k₁).apply_ldiv x c₁, rfl⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₂ (((F k₁).ldiv_eq_iff.mpr (h₂ ▸ h₁)).symm)⟩
    | horizontal y =>
      exact ⟨((F k₁).rdiv c₁ y, y), ⟨(F k₁).apply_rdiv c₁ y, rfl⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext (((F k₁).rdiv_eq_iff.mpr (h₂ ▸ h₁)).symm) h₂⟩
    | symbol k₂ c₂ =>
      have hk : k₁ ≠ k₂ := fun e ↦ hcls (congrArg Sum.inr e)
      obtain ⟨p, hp, huniq⟩ := (hF hk).existsUnique (c₁, c₂)
      exact ⟨p, Prod.mk.inj hp, fun q ⟨h₁, h₂⟩ ↦ huniq q (Prod.ext h₁ h₂)⟩

private lemma molsLine_eq_of_two_points {α ι : Type*} {F : ι → LatinSquare α}
    (hF : LatinSquare.AreMutuallyOrthogonal F) {p₁ p₂ : α × α} (hp : p₁ ≠ p₂)
    {l₁ l₂ : MOLSLine F} (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₁₂ : p₁ ∈ l₂) (h₂₂ : p₂ ∈ l₂) :
    l₁ = l₂ := by
  by_contra hne
  by_cases hcls : molsLineClass l₁ = molsLineClass l₂
  · exact molsLine_disjoint_of_same_class hcls hne p₁ ⟨h₁₁, h₁₂⟩
  · obtain ⟨_, -, huniq⟩ := molsLine_existsUnique_inter_of_ne_class hF hcls
    exact hp ((huniq p₁ ⟨h₁₁, h₁₂⟩).trans (huniq p₂ ⟨h₂₁, h₂₂⟩).symm)

private lemma molsLine_exists_symbol_join {α ι : Type*} [Fintype α] [Fintype ι]
    {F : ι → LatinSquare α} (hcard : Fintype.card ι + 1 = Fintype.card α)
    (hF : LatinSquare.AreMutuallyOrthogonal F) {x₁ y₁ x₂ y₂ : α}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ k : ι, F k x₁ y₁ = F k x₂ y₂ := by
  classical
  let g : ι → {y : α // y ≠ y₁} := fun k ↦
    ⟨(F k).ldiv x₂ (F k x₁ y₁), fun heq ↦
      hx ((F k).col_injective y₁ ((F k).ldiv_eq_iff.mp heq).symm)⟩
  have hginj : Function.Injective g := by
    intro k₁ k₂ hk
    by_contra hne
    have hval : (F k₁).ldiv x₂ (F k₁ x₁ y₁) = (F k₂).ldiv x₂ (F k₂ x₁ y₁) :=
      congrArg Subtype.val hk
    set y := (F k₁).ldiv x₂ (F k₁ x₁ y₁)
    have h₁ : F k₁ x₂ y = F k₁ x₁ y₁ := (F k₁).apply_ldiv x₂ (F k₁ x₁ y₁)
    have h₂ : F k₂ x₂ y = F k₂ x₁ y₁ := by rw [hval]; exact (F k₂).apply_ldiv x₂ (F k₂ x₁ y₁)
    exact hx (Prod.mk.inj ((hF hne).injective (Prod.ext h₁ h₂))).1.symm
  have hcard_eq : Fintype.card ι = Fintype.card {y : α // y ≠ y₁} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩).2
    ⟨y₂, hy.symm⟩
  have hval : (F k).ldiv x₂ (F k x₁ y₁) = y₂ := congrArg Subtype.val hk
  exact ⟨k, ((F k).ldiv_eq_iff.mp hval).symm⟩

/-- A complete family `F : ι → LatinSquare α` of `|α| - 1` mutually orthogonal Latin squares on a
finite carrier `α` with `2 ≤ |α|` determines a combinatorial affine plane on
`(α × α, Configuration.MOLSLine F)`. -/
theorem instAffinePlaneMOLS {α ι : Type*} [Fintype α] [Fintype ι] {F : ι → LatinSquare α}
    (hα : 2 ≤ Fintype.card α) (hcard : Fintype.card ι + 1 = Fintype.card α)
    (hF : LatinSquare.AreMutuallyOrthogonal F) :
    AffinePlane (α × α) (MOLSLine F) := by
  have hjoin : ∀ {p₁ p₂ : α × α}, p₁ ≠ p₂ → ∃! l : MOLSLine F, p₁ ∈ l ∧ p₂ ∈ l := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    have hex : ∃ l : MOLSLine F, (x₁, y₁) ∈ l ∧ (x₂, y₂) ∈ l := by
      by_cases hx : x₁ = x₂
      · exact ⟨.vertical x₁, rfl, hx.symm⟩
      · by_cases hy : y₁ = y₂
        · exact ⟨.horizontal y₁, rfl, hy.symm⟩
        · obtain ⟨k, hk⟩ := molsLine_exists_symbol_join hcard hF hx hy
          exact ⟨.symbol k (F k x₁ y₁), rfl, hk.symm⟩
    obtain ⟨l, hl⟩ := hex
    exact ⟨l, hl, fun l' hl' ↦ molsLine_eq_of_two_points hF hne hl'.1 hl'.2 hl.1 hl.2⟩
  have hpar : ∀ (l : MOLSLine F) (p : α × α), p ∉ l →
      ∃! m : MOLSLine F, p ∈ m ∧ ∀ q : α × α, ¬ (q ∈ m ∧ q ∈ l) := by
    intro l ⟨x, y⟩ hp
    let m : MOLSLine F := match l with
      | .vertical _ => .vertical x
      | .horizontal _ => .horizontal y
      | .symbol k _ => .symbol k (F k x y)
    have hm_mem : (x, y) ∈ m := by cases l <;> rfl
    have hm_cls : molsLineClass m = molsLineClass l := by cases l <;> rfl
    have hm_ne : m ≠ l := fun e ↦ hp (e ▸ hm_mem)
    refine ⟨m, ⟨hm_mem, molsLine_disjoint_of_same_class hm_cls hm_ne⟩, fun m' ⟨hpm', hdisj'⟩ ↦ ?_⟩
    have hcls' : molsLineClass m' = molsLineClass l := by
      by_contra hne_cls
      obtain ⟨q, hq, -⟩ := molsLine_existsUnique_inter_of_ne_class hF hne_cls
      exact hdisj' q hq
    by_contra hm'm
    exact molsLine_disjoint_of_same_class (hcls'.trans hm_cls.symm) hm'm (x, y) ⟨hpm', hm_mem⟩
  have hnc : ∃ p₁ p₂ p₃ : α × α, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ¬ ∃ l : MOLSLine F, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    refine ⟨(a, a), (a, b), (b, a), fun h ↦ hab (Prod.mk.inj h).2,
      fun h ↦ hab (Prod.mk.inj h).1, fun h ↦ hab (Prod.mk.inj h).1, ?_⟩
    rintro ⟨l, h₁, h₂, h₃⟩
    cases l with
    | vertical _ => exact hab (h₁.trans h₃.symm)
    | horizontal _ => exact hab (h₁.trans h₂.symm)
    | symbol k _ => exact hab ((F k).row_injective a (h₁.trans h₂.symm))
  exact AffinePlane.of_playfair hjoin hpar hnc

/-- The affine plane `(α × α, Configuration.MOLSLine F)` built from a complete MOLS family on `α`
has order `Fintype.card α`. -/
theorem affineOrder_mols {α ι : Type*} [Fintype α] {F : ι → LatinSquare α}
    [AffinePlane (α × α) (MOLSLine F)] :
    AffinePlane.order (α × α) (MOLSLine F) = Fintype.card α := by
  have : Finite (MOLSLine F) := AffinePlane.finite_lines_of_finite_points (P := α × α)
  obtain ⟨⟨a, _⟩, -⟩ := AffinePlane.exists_noncollinear (P := α × α) (L := MOLSLine F)
  rw [AffinePlane.order_eq_pointCount (MOLSLine.vertical a : MOLSLine F), pointCount]
  let e : {p : α × α // p ∈ (MOLSLine.vertical a : MOLSLine F)} ≃ α :=
    ⟨fun p ↦ p.val.2, fun y ↦ ⟨(a, y), rfl⟩,
      fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl), fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

end MOLSToAffinePlane

section AffinePlaneToMOLS

variable {P L : Type*} [Membership P L] [AffinePlane P L]
private lemma parallelProjMap_eq_iff_parallelThrough_eq {l : L} {d : Direction P L}
    (hd : d ≠ directionOf P l) {p q : P} :
    parallelProjMap hd p = parallelProjMap hd q ↔
      parallelThrough p d = parallelThrough q d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (parallelProjMap hd p : P) ∈ parallelThrough q d :=
      h ▸ mem_parallelThrough_parallelProjMap hd q
    exact (eq_parallelThrough_iff.mpr
      ⟨mem_parallelThrough_parallelProjMap hd p, directionOf_parallelThrough p d⟩).trans
      (eq_parallelThrough_iff.mpr ⟨hmem, directionOf_parallelThrough q d⟩).symm
  · exact (eq_parallelProjMap_iff hd (p := q)).mpr
      (h ▸ mem_parallelThrough_parallelProjMap hd p)

private lemma eq_of_parallelThrough_eq_of_ne_direction {d d' : Direction P L}
    (hd : d ≠ d') {p q : P}
    (h₁ : parallelThrough p d = parallelThrough q d)
    (h₂ : parallelThrough p d' = parallelThrough q d') : p = q := by
  have hne : parallelThrough p d ≠ parallelThrough p d' := fun e ↦
    hd (by simpa only [directionOf_parallelThrough] using congrArg (directionOf P) e)
  exact PartialLinear.eq_of_ne_line hne (mem_parallelThrough p d)
    (h₁ ▸ mem_parallelThrough q d) (mem_parallelThrough p d')
    (h₂ ▸ mem_parallelThrough q d')

private noncomputable def latinSquareOfDirection {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) (e₁ : {p : P // p ∈ l₁} ≃ Fin (AffinePlane.order P L))
    (e₂ : {p : P // p ∈ l₂} ≃ Fin (AffinePlane.order P L))
    {d : Direction P L} (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) :
    LatinSquare (Fin (AffinePlane.order P L)) where
  toFun i j :=
    e₁ (parallelProjMap hd₁
      (((e₁.symm.prodCongr e₂.symm).trans (AffinePlane.pointEquivProd hnp).symm) (i, j)))
  row_bijective i := Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦ by
    let φ : Fin (AffinePlane.order P L) × Fin (AffinePlane.order P L) ≃ P :=
      (e₁.symm.prodCongr e₂.symm).trans (AffinePlane.pointEquivProd hnp).symm
    have hrow : ∀ j, parallelThrough (φ (i, j)) (directionOf P l₂) =
        parallelThrough (e₁.symm i).val (directionOf P l₂) := fun j ↦ by
      have hnp' := not_parallel_parallelThrough_parallelThrough
        (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) (e₁.symm i).val (e₂.symm j).val
      exact (eq_parallelThrough_iff.mpr
        ⟨AffinePlane.interPoint_mem_left hnp', directionOf_parallelThrough _ _⟩).symm
    have hproj : parallelThrough (φ (i, j₁)) d = parallelThrough (φ (i, j₂)) d :=
      (parallelProjMap_eq_iff_parallelThrough_eq hd₁).mp (e₁.injective hj)
    have hp : φ (i, j₁) = φ (i, j₂) := eq_of_parallelThrough_eq_of_ne_direction hd₂ hproj
      ((hrow j₁).trans (hrow j₂).symm)
    exact (Prod.mk.inj (φ.injective hp)).2
  col_bijective j := Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦ by
    let φ : Fin (AffinePlane.order P L) × Fin (AffinePlane.order P L) ≃ P :=
      (e₁.symm.prodCongr e₂.symm).trans (AffinePlane.pointEquivProd hnp).symm
    have hcol : ∀ i, parallelThrough (φ (i, j)) (directionOf P l₁) =
        parallelThrough (e₂.symm j).val (directionOf P l₁) := fun i ↦ by
      have hnp' := not_parallel_parallelThrough_parallelThrough
        (fun h ↦ hnp (directionOf_eq_iff.mp h).symm) (e₁.symm i).val (e₂.symm j).val
      exact (eq_parallelThrough_iff.mpr
        ⟨AffinePlane.interPoint_mem_right hnp', directionOf_parallelThrough _ _⟩).symm
    have hproj : parallelThrough (φ (i₁, j)) d = parallelThrough (φ (i₂, j)) d :=
      (parallelProjMap_eq_iff_parallelThrough_eq hd₁).mp (e₁.injective hi)
    have hp : φ (i₁, j) = φ (i₂, j) := eq_of_parallelThrough_eq_of_ne_direction hd₁ hproj
      ((hcol i₁).trans (hcol i₂).symm)
    exact (Prod.mk.inj (φ.injective hp)).1

private lemma orthogonal_latinSquareOfDirection {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) (e₁ : {p : P // p ∈ l₁} ≃ Fin (AffinePlane.order P L))
    (e₂ : {p : P // p ∈ l₂} ≃ Fin (AffinePlane.order P L))
    {d d' : Direction P L} (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hd₁' : d' ≠ directionOf P l₁) (hd₂' : d' ≠ directionOf P l₂) (hdd' : d ≠ d') :
    (latinSquareOfDirection hnp e₁ e₂ hd₁ hd₂).Orthogonal
      (latinSquareOfDirection hnp e₁ e₂ hd₁' hd₂') := by
  rw [LatinSquare.orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  let φ : Fin (AffinePlane.order P L) × Fin (AffinePlane.order P L) ≃ P :=
    (e₁.symm.prodCongr e₂.symm).trans (AffinePlane.pointEquivProd hnp).symm
  have hd : parallelThrough (φ (i₁, j₁)) d = parallelThrough (φ (i₂, j₂)) d :=
    (parallelProjMap_eq_iff_parallelThrough_eq hd₁).mp (e₁.injective h₁)
  have hd' : parallelThrough (φ (i₁, j₁)) d' = parallelThrough (φ (i₂, j₂)) d' :=
    (parallelProjMap_eq_iff_parallelThrough_eq hd₁').mp (e₁.injective h₂)
  exact φ.injective (eq_of_parallelThrough_eq_of_ne_direction hdd' hd hd')

variable (P L) in
/-- Every finite combinatorial affine plane of order `n` yields a complete set of `n - 1` mutually
orthogonal Latin squares of order `n`. -/
theorem AffinePlane.exists_completeMOLS [Finite P] [Finite L] :
    LatinSquare.ExistsCompleteMOLS (AffinePlane.order P L) := by
  classical
  obtain ⟨l₁, l₂, hnp⟩ := AffinePlane.exists_two_nonparallel_lines (P := P) (L := L)
  have hd₁₂ : directionOf P l₁ ≠ directionOf P l₂ := mt directionOf_eq_iff.mp hnp
  cases nonempty_fintype {p : P // p ∈ l₁}
  cases nonempty_fintype {p : P // p ∈ l₂}
  cases nonempty_fintype (Direction P L)
  have hcard₁ : Fintype.card {p : P // p ∈ l₁} = AffinePlane.order P L := by
    rw [← Nat.card_eq_fintype_card]; exact AffinePlane.pointCount_eq l₁
  have hcard₂ : Fintype.card {p : P // p ∈ l₂} = AffinePlane.order P L := by
    rw [← Nat.card_eq_fintype_card]; exact AffinePlane.pointCount_eq l₂
  let e₁ : {p : P // p ∈ l₁} ≃ Fin (AffinePlane.order P L) := Fintype.equivFinOfCardEq hcard₁
  let e₂ : {p : P // p ∈ l₂} ≃ Fin (AffinePlane.order P L) := Fintype.equivFinOfCardEq hcard₂
  let D := {d : Direction P L // d ≠ directionOf P l₁ ∧ d ≠ directionOf P l₂}
  have hcardD : Fintype.card D = AffinePlane.order P L - 1 := by
    have hdir : Fintype.card (Direction P L) = AffinePlane.order P L + 1 := by
      rw [← Nat.card_eq_fintype_card]; exact AffinePlane.card_direction_eq
    have hpair : Fintype.card {d : Direction P L // d = directionOf P l₁ ∨ d = directionOf P l₂} =
        2 := by
      let s : Finset (Direction P L) := {directionOf P l₁, directionOf P l₂}
      have hcard_s : s.card = 2 := Finset.card_pair hd₁₂
      rw [← hcard_s, Fintype.card_subtype]
      congr 1; ext d; simp [s]
    have heq : Fintype.card D =
        Fintype.card {d : Direction P L // ¬ (d = directionOf P l₁ ∨ d = directionOf P l₂)} :=
      Fintype.card_congr
        ⟨fun ⟨d, h⟩ ↦ ⟨d, not_or.mpr h⟩, fun ⟨d, h⟩ ↦ ⟨d, not_or.mp h⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Fintype.card_subtype_compl, hdir, hpair]; omega
  let eD : Fin (AffinePlane.order P L - 1) ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  refine ⟨fun k ↦ latinSquareOfDirection hnp e₁ e₂ (eD k).property.1
      (eD k).property.2, fun j k hjk ↦ ?_⟩
  exact orthogonal_latinSquareOfDirection hnp e₁ e₂ (eD j).property.1 (eD j).property.2
      (eD k).property.1 (eD k).property.2
    (Subtype.coe_ne_coe.mpr (eD.injective.ne hjk))

variable (P L) in
/-- Construct a complete family of `n - 1` mutually orthogonal Latin squares of order
`n = AffinePlane.order P L` from any finite combinatorial affine plane `(P, L)`. -/
noncomputable def AffinePlane.completeMOLS [Finite P] [Finite L] :
    Fin (AffinePlane.order P L - 1) → LatinSquare (Fin (AffinePlane.order P L)) :=
  (AffinePlane.exists_completeMOLS P L).choose

variable (P L) in
/-- The family `Configuration.AffinePlane.completeMOLS P L` consists of mutually orthogonal Latin
squares. -/
theorem AffinePlane.areMutuallyOrthogonal_completeMOLS [Finite P] [Finite L] :
    LatinSquare.AreMutuallyOrthogonal (AffinePlane.completeMOLS P L) :=
  (AffinePlane.exists_completeMOLS P L).choose_spec

end AffinePlaneToMOLS

/-! ### Existence predicates, three-way `List.TFAE`, prime-power constructions, and witnesses -/

section ExistenceAndTFAE

/-- Existence of a finite combinatorial affine plane of order `n`. -/
def ExistsFiniteAffinePlane (n : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : AffinePlane P L),
    AffinePlane.order P L = n

/-- Definitional unfolding of `Configuration.ExistsFiniteAffinePlane`. -/
lemma existsFiniteAffinePlane_def (n : ℕ) :
    ExistsFiniteAffinePlane n =
      (∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : AffinePlane P L),
        AffinePlane.order P L = n) := rfl

@[simp, grind =] lemma existsFiniteAffinePlane_iff {n : ℕ} :
    ExistsFiniteAffinePlane n ↔
      ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : AffinePlane P L),
        AffinePlane.order P L = n := Iff.rfl

/-- Existence of a finite combinatorial projective plane of order `n`. -/
def ExistsFiniteProjectivePlane (n : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : ProjectivePlane P L),
    ProjectivePlane.order P L = n

/-- Definitional unfolding of `Configuration.ExistsFiniteProjectivePlane`. -/
lemma existsFiniteProjectivePlane_def (n : ℕ) :
    ExistsFiniteProjectivePlane n =
      (∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (_ : ProjectivePlane P L), ProjectivePlane.order P L = n) := rfl

@[simp, grind =] lemma existsFiniteProjectivePlane_iff {n : ℕ} :
    ExistsFiniteProjectivePlane n ↔
      ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (_ : ProjectivePlane P L), ProjectivePlane.order P L = n := Iff.rfl

private lemma exists_fin_iso {P L : Type*} [Membership P L] [Finite P] [Finite L] :
    ∃ (m k : ℕ) (inst : Membership (Fin m) (Fin k)),
      Nonempty (@Iso P L (Fin m) (Fin k) _ inst) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let inst : Membership (Fin (Fintype.card P)) (Fin (Fintype.card L)) :=
    ⟨fun l p ↦ eP.symm p ∈ eL.symm l⟩
  exact ⟨Fintype.card P, Fintype.card L, inst,
    ⟨⟨eP, eL, fun {p l} ↦ by change eP.symm (eP p) ∈ eL.symm (eL l) ↔ p ∈ l; simp⟩⟩⟩

/-- Any finite affine plane in arbitrary universes witnesses
`Configuration.ExistsFiniteAffinePlane (AffinePlane.order P L)`. -/
theorem existsFiniteAffinePlane_of_affinePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [AffinePlane P L] :
    ExistsFiniteAffinePlane (AffinePlane.order P L) := by
  obtain ⟨m, k, inst, ⟨iso⟩⟩ := exists_fin_iso (P := P) (L := L)
  have hAff : AffinePlane (Fin m) (Fin k) := iso.affinePlane
  exact ⟨Fin m, Fin k, inst, inferInstance, inferInstance, hAff, iso.affineOrder_eq⟩

/-- Any finite projective plane in arbitrary universes witnesses
`Configuration.ExistsFiniteProjectivePlane (ProjectivePlane.order P L)`. -/
theorem existsFiniteProjectivePlane_of_projectivePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [ProjectivePlane P L] :
    ExistsFiniteProjectivePlane (ProjectivePlane.order P L) := by
  obtain ⟨m, k, inst, ⟨iso⟩⟩ := exists_fin_iso (P := P) (L := L)
  let instPP : ProjectivePlane (Fin m) (Fin k) := iso.projectivePlane
  exact ⟨Fin m, Fin k, inst, inferInstance, inferInstance, instPP, iso.order_eq⟩

/-- No finite affine plane has order less than `2`. -/
theorem not_existsFiniteAffinePlane_of_lt_two {n : ℕ} (hn : n < 2) :
    ¬ ExistsFiniteAffinePlane n := by
  rintro ⟨P, L, _, _, _, _, rfl⟩
  exact absurd (AffinePlane.two_le_order (P := P) (L := L)) (not_le_of_gt hn)

/-- No finite projective plane has order less than `2`. -/
theorem not_existsFiniteProjectivePlane_of_lt_two {n : ℕ} (hn : n < 2) :
    ¬ ExistsFiniteProjectivePlane n := by
  rintro ⟨P, L, _, _, _, _, rfl⟩
  have h1 : 1 < ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  omega

/-- Unconditional equivalence between existence of a finite affine plane of order `n` and
existence of a finite projective plane of order `n`, valid for all `n : ℕ`. -/
theorem existsFiniteAffinePlane_iff_existsFiniteProjectivePlane (n : ℕ) :
    ExistsFiniteAffinePlane n ↔ ExistsFiniteProjectivePlane n := by
  constructor
  · rintro ⟨P, L, _, _, _, _, rfl⟩
    exact projectiveOrder_completion_eq (P := P) (L := L) ▸
      existsFiniteProjectivePlane_of_projectivePlane
        (P := CompletionPoint P L) (L := CompletionLine L)
  · rintro ⟨P, L, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, l₀, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
    exact affineOrder_residual_eq (P := P) l₀ ▸
      existsFiniteAffinePlane_of_affinePlane
        (P := ResidualPoint P l₀) (L := ResidualLine L l₀)

/-- For every `n ≥ 2`, a finite affine plane of order `n` exists if and only if a complete set of
`n - 1` mutually orthogonal Latin squares of order `n` exists. -/
theorem existsFiniteAffinePlane_iff_existsCompleteMOLS {n : ℕ} (hn : 2 ≤ n) :
    ExistsFiniteAffinePlane n ↔ LatinSquare.ExistsCompleteMOLS n := by
  constructor
  · rintro ⟨P, L, _, _, _, _, rfl⟩
    exact ⟨AffinePlane.completeMOLS P L, AffinePlane.areMutuallyOrthogonal_completeMOLS P L⟩
  · rintro ⟨F, hF⟩
    have hcard : Fintype.card (Fin (n - 1)) + 1 = Fintype.card (Fin n) := by simp; omega
    have hα : 2 ≤ Fintype.card (Fin n) := by simpa using hn
    have hAff : AffinePlane (Fin n × Fin n) (MOLSLine F) := instAffinePlaneMOLS hα hcard hF
    have hord : AffinePlane.order (Fin n × Fin n) (MOLSLine F) = n :=
      (affineOrder_mols (F := F)).trans (Fintype.card_fin n)
    exact hord ▸ existsFiniteAffinePlane_of_affinePlane (P := Fin n × Fin n) (L := MOLSLine F)

/-- Three-way equivalence for every order `n ≥ 2`: existence of a finite affine plane of order `n`,
existence of a finite projective plane of order `n`, and existence of a complete set of `n - 1`
mutually orthogonal Latin squares of order `n`. -/
theorem tfae_exists_finiteAffinePlane_finiteProjectivePlane_completeMOLS {n : ℕ} (hn : 2 ≤ n) :
    [ExistsFiniteAffinePlane n, ExistsFiniteProjectivePlane n,
      LatinSquare.ExistsCompleteMOLS n].TFAE := by
  tfae_have 1 ↔ 2 := existsFiniteAffinePlane_iff_existsFiniteProjectivePlane n
  tfae_have 1 ↔ 3 := existsFiniteAffinePlane_iff_existsCompleteMOLS hn
  tfae_finish

/-- Every finite field `K` of cardinality `n` yields a finite affine plane of order `n`. -/
theorem existsFiniteAffinePlane_of_card_field {n : ℕ} (K : Type*) [Field K] [Finite K]
    (hcard : Nat.card K = n) : ExistsFiniteAffinePlane n := by
  have : Finite (AffinePlaneLine K) := AffinePlane.finite_lines_of_finite_points (P := K × K)
  have hord : AffinePlane.order (K × K) (AffinePlaneLine K) = n :=
    (affineOrder_coord_eq_card K).trans hcard
  exact hord ▸ existsFiniteAffinePlane_of_affinePlane (P := K × K) (L := AffinePlaneLine K)

/-- Every finite field `K` of cardinality `n` yields a finite projective plane of order `n`. -/
theorem existsFiniteProjectivePlane_of_card_field {n : ℕ} (K : Type*) [Field K] [Finite K]
    (hcard : Nat.card K = n) : ExistsFiniteProjectivePlane n :=
  (existsFiniteAffinePlane_iff_existsFiniteProjectivePlane n).mp
    (existsFiniteAffinePlane_of_card_field K hcard)

/-- Every prime order `p` admits a finite affine plane of order `p`. -/
theorem existsFiniteAffinePlane_of_prime {p : ℕ} (hp : p.Prime) : ExistsFiniteAffinePlane p := by
  have : Fact p.Prime := ⟨hp⟩
  exact existsFiniteAffinePlane_of_card_field (ZMod p) (Nat.card_zmod p)

/-- Every prime order `p` admits a finite projective plane of order `p`. -/
theorem existsFiniteProjectivePlane_of_prime {p : ℕ} (hp : p.Prime) :
    ExistsFiniteProjectivePlane p :=
  (existsFiniteAffinePlane_iff_existsFiniteProjectivePlane p).mp
    (existsFiniteAffinePlane_of_prime hp)

/-- Every nontrivial prime-power order `p ^ k` (`k ≠ 0`) admits a finite affine plane. -/
theorem existsFiniteAffinePlane_of_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ExistsFiniteAffinePlane (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  exact existsFiniteAffinePlane_of_card_field (GaloisField p k) (GaloisField.card p k hk)

/-- Every nontrivial prime-power order `p ^ k` (`k ≠ 0`) admits a finite projective plane. -/
theorem existsFiniteProjectivePlane_of_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ExistsFiniteProjectivePlane (p ^ k) :=
  (existsFiniteAffinePlane_iff_existsFiniteProjectivePlane (p ^ k)).mp
    (existsFiniteAffinePlane_of_prime_pow hp hk)

end ExistenceAndTFAE

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness: there exists a finite projective plane of order `2` (the Fano plane). -/
theorem existsFiniteProjectivePlane_two : ExistsFiniteProjectivePlane 2 :=
  existsFiniteProjectivePlane_of_prime Nat.prime_two

/-- Positive witness: there exists a finite projective plane of order `3`. -/
theorem existsFiniteProjectivePlane_three : ExistsFiniteProjectivePlane 3 :=
  existsFiniteProjectivePlane_of_prime Nat.prime_three

/-- Negative witness: there is no finite projective plane of order `1`. -/
theorem not_existsFiniteProjectivePlane_one : ¬ ExistsFiniteProjectivePlane 1 :=
  not_existsFiniteProjectivePlane_of_lt_two (by decide)

/-- Positive witness: there exists a finite affine plane of order `2`. -/
theorem existsFiniteAffinePlane_two : ExistsFiniteAffinePlane 2 :=
  existsFiniteAffinePlane_of_prime Nat.prime_two

/-- Positive witness: there exists a finite affine plane of order `3`. -/
theorem existsFiniteAffinePlane_three : ExistsFiniteAffinePlane 3 :=
  existsFiniteAffinePlane_of_prime Nat.prime_three

/-- Negative witness: there is no finite affine plane of order `1`. -/
theorem not_existsFiniteAffinePlane_one : ¬ ExistsFiniteAffinePlane 1 :=
  not_existsFiniteAffinePlane_of_lt_two (by decide)

end Witnesses

end Configuration

namespace LatinSquare

section Witnesses

/-- Positive witness: there exists a complete set of `1` MOLS of order `2`. -/
theorem existsCompleteMOLS_two : ExistsCompleteMOLS 2 :=
  existsCompleteMOLS_of_prime Nat.prime_two

/-- Positive witness: there exists a complete set of `2` MOLS of order `3`. -/
theorem existsCompleteMOLS_three : ExistsCompleteMOLS 3 :=
  existsCompleteMOLS_of_prime Nat.prime_three

/-- Sharpness witness for `2 ≤ n`: `ExistsCompleteMOLS 1` holds vacuously while neither a finite
affine plane nor a finite projective plane of order `1` exists. -/
theorem existsCompleteMOLS_one_and_not_plane :
    ExistsCompleteMOLS 1 ∧ ¬ Configuration.ExistsFiniteAffinePlane 1 ∧
      ¬ Configuration.ExistsFiniteProjectivePlane 1 :=
  ⟨existsCompleteMOLS_of_le_one (le_refl 1),
    Configuration.not_existsFiniteAffinePlane_one,
    Configuration.not_existsFiniteProjectivePlane_one⟩

end Witnesses

end LatinSquare

end
