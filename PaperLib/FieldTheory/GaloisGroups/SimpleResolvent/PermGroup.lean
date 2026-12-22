module

public import TauCeti.FieldTheory.GaloisGroups.CycleTypes.Label
public import TauCeti.FieldTheory.GaloisGroups.Resolvent.Root

/-!
# Degree-`n` Permutation Galois Group Realization

For a separable polynomial `f` of degree `n` over a field `K` and a subgroup
`H ≤ Equiv.Perm (Fin n)`, `Polynomial.HasPermGaloisGroup f H` asserts that some root
numbering `e : f.rootSet f.SplittingField ≃ Fin n` identifies the image of
`Gal.galActionHom f f.SplittingField` with `H`.

## Main declarations

- `Polynomial.HasPermGaloisGroup`, `Polynomial.hasPermGaloisGroup_def`,
  `Polynomial.HasPermGaloisGroup.mk`, `Polynomial.HasPermGaloisGroup.separable`,
  `Polynomial.HasPermGaloisGroup.natDegree_eq`.
- `Polynomial.HasPermGaloisGroup.exists_map_conj_eq_of_equiv`,
  `Polynomial.hasPermGaloisGroup_iff_forall`, `Polynomial.hasPermGaloisGroup_map_conj_iff`,
  `Polynomial.HasPermGaloisGroup.exists_map_conj_eq`.
- `Polynomial.HasPermGaloisGroup.natCard_gal`,
  `Polynomial.HasPermGaloisGroup.range_le_alternatingGroup_iff`,
  `Polynomial.HasPermGaloisGroup.isSquare_discr_iff`,
  `Polynomial.HasPermGaloisGroup.irreducible_iff`, `Polynomial.HasPermGaloisGroup.irreducible`,
  `Polynomial.HasPermGaloisGroup.isSolvable_iff`,
  `Polynomial.HasPermGaloisGroup.isPreprimitive_iff`,
  `Polynomial.HasPermGaloisGroup.cycleTypes_eq`.
- `Polynomial.hasPermGaloisGroup_iff_splittingExtension`,
  `Polynomial.hasPermGaloisGroup_referenceSubgroup_iff`.

## References

* Malcolm Hoong Wai Chen, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*,
  arXiv:2410.00870 (2026) (source licensed under CC BY 4.0).
-/

public section

open Equiv MulAction

namespace Polynomial

section PermGaloisGroup

variable {F : Type*} [Field F]

/-- Local `Splits` fact for `f.SplittingField`, kept local so that `Polynomial.Gal.galAction` does
not compete globally with `Polynomial.Gal.galActionAux`. -/
local instance factSplitsSplittingField (f : F[X]) :
    Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

/-- A polynomial `f : F[X]` realizes `H ≤ Equiv.Perm (Fin n)` as its degree-`n` permutation Galois
group if `f` is separable of degree `n` and some numbering of its roots in `f.SplittingField`
identifies the Galois permutation image with `H`. -/
def HasPermGaloisGroup (f : F[X]) {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  f.Separable ∧ f.natDegree = n ∧
    ∃ e : f.rootSet f.SplittingField ≃ Fin n,
      (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom = H

variable {f : F[X]} {n : ℕ} {H H₁ H₂ : Subgroup (Equiv.Perm (Fin n))}

/-- Unfolding characterization of `Polynomial.HasPermGaloisGroup`. -/
theorem hasPermGaloisGroup_def (f : F[X]) (H : Subgroup (Equiv.Perm (Fin n))) :
    f.HasPermGaloisGroup H ↔
      f.Separable ∧ f.natDegree = n ∧
        ∃ e : f.rootSet f.SplittingField ≃ Fin n,
          (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom = H :=
  Iff.rfl

/-- Construct `f.HasPermGaloisGroup H` from separability and a single root numbering in
`f.SplittingField`, deducing `f.natDegree = n` from the cardinality of `f.rootSet`. -/
theorem HasPermGaloisGroup.mk (hsep : f.Separable) (e : f.rootSet f.SplittingField ≃ Fin n)
    (he : (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom = H) :
    f.HasPermGaloisGroup H :=
  ⟨hsep, by
    rw [← card_rootSet_eq_natDegree hsep (SplittingField.splits f), Fintype.card_congr e,
      Fintype.card_fin], e, he⟩

/-- A polynomial realizing a permutation Galois group is separable. -/
theorem HasPermGaloisGroup.separable (h : f.HasPermGaloisGroup H) : f.Separable :=
  h.1

/-- A polynomial realizing a degree-`n` permutation Galois group has `natDegree` equal to `n`. -/
theorem HasPermGaloisGroup.natDegree_eq (h : f.HasPermGaloisGroup H) : f.natDegree = n :=
  h.2.1

private theorem permCongrHom_trans {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (e₁.trans e₂).permCongrHom.toMonoidHom =
      e₂.permCongrHom.toMonoidHom.comp e₁.permCongrHom.toMonoidHom :=
  rfl

/-- Any root numbering in `f.SplittingField` carries the Galois image to a subgroup conjugate in
`Equiv.Perm (Fin n)` to `H`. -/
theorem HasPermGaloisGroup.exists_map_conj_eq_of_equiv (h : f.HasPermGaloisGroup H)
    (e : f.rootSet f.SplittingField ≃ Fin n) :
    ∃ τ : Equiv.Perm (Fin n),
      ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom).map
        (MulAut.conj τ).toMonoidHom = H := by
  obtain ⟨-, -, e₀, rfl⟩ := h
  refine ⟨e.symm.trans e₀, ?_⟩
  simpa only [MulEquiv.toMonoidHom_eq_coe] using
    (Equiv.map_permCongrHom_eq_map_conj e e₀ (Gal.galActionHom f f.SplittingField).range).symm

/-- `f.HasPermGaloisGroup H` holds if and only if `f` is separable of degree `n` and *every*
numbering of its roots in `f.SplittingField` maps the Galois image to a conjugate of `H`. -/
theorem hasPermGaloisGroup_iff_forall :
    f.HasPermGaloisGroup H ↔
      f.Separable ∧ f.natDegree = n ∧
        ∀ e : f.rootSet f.SplittingField ≃ Fin n,
          ∃ τ : Equiv.Perm (Fin n),
            ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom).map
              (MulAut.conj τ).toMonoidHom = H := by
  refine ⟨fun h ↦ ⟨h.separable, h.natDegree_eq, h.exists_map_conj_eq_of_equiv⟩, ?_⟩
  rintro ⟨hsep, rfl, h⟩
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin hsep (SplittingField.splits f)
  obtain ⟨τ, hτ⟩ := h e
  refine ⟨hsep, rfl, e.trans τ, ?_⟩
  rw [permCongrHom_trans, ← Subgroup.map_map, ← Equiv.conj_eq_permCongrHom]
  exact hτ

/-- Conjugating `H` in `Equiv.Perm (Fin n)` preserves `Polynomial.HasPermGaloisGroup`. -/
@[simp]
theorem hasPermGaloisGroup_map_conj_iff (τ : Equiv.Perm (Fin n)) :
    f.HasPermGaloisGroup (H.map (MulAut.conj τ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) ↔
      f.HasPermGaloisGroup H := by
  constructor
  · rintro ⟨hsep, hdeg, e, he⟩
    refine ⟨hsep, hdeg, e.trans τ.symm, ?_⟩
    rw [permCongrHom_trans, ← Subgroup.map_map, he, ← Equiv.conj_eq_permCongrHom,
      Subgroup.map_map]
    ext σ
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [← Equiv.Perm.inv_def, mul_assoc] using hx
    · intro hσ
      exact ⟨σ, hσ, by simp [← Equiv.Perm.inv_def, mul_assoc]⟩
  · rintro ⟨hsep, hdeg, e, rfl⟩
    refine ⟨hsep, hdeg, e.trans τ, ?_⟩
    rw [permCongrHom_trans, ← Subgroup.map_map, ← Equiv.conj_eq_permCongrHom,
      MulEquiv.toMonoidHom_eq_coe]

/-- Any two subgroups of `Equiv.Perm (Fin n)` realized by `f` are conjugate in `Equiv.Perm (Fin n)`.
-/
theorem HasPermGaloisGroup.exists_map_conj_eq (h₁ : f.HasPermGaloisGroup H₁)
    (h₂ : f.HasPermGaloisGroup H₂) :
    ∃ τ : Equiv.Perm (Fin n), H₁.map (MulAut.conj τ).toMonoidHom = H₂ := by
  obtain ⟨-, -, e₁, rfl⟩ := h₁
  exact h₂.exists_map_conj_eq_of_equiv e₁

/-- If `f.HasPermGaloisGroup H`, the order of `f.Gal` equals `Nat.card H`. -/
theorem HasPermGaloisGroup.natCard_gal (h : f.HasPermGaloisGroup H) :
    Nat.card f.Gal = Nat.card H := by
  obtain ⟨-, -, e, rfl⟩ := h
  rw [Subgroup.card_map_of_injective e.permCongrHom.injective, natCard_galActionHom_range]

/-- If `f.HasPermGaloisGroup H`, the Galois action on the roots consists of even permutations if
and only if `H ≤ alternatingGroup (Fin n)`. -/
theorem HasPermGaloisGroup.range_le_alternatingGroup_iff (h : f.HasPermGaloisGroup H)
    [DecidableEq (f.rootSet f.SplittingField)] :
    (Gal.galActionHom f f.SplittingField).range ≤
        alternatingGroup (f.rootSet f.SplittingField) ↔
      H ≤ alternatingGroup (Fin n) := by
  obtain ⟨-, -, e, rfl⟩ := h
  exact (Equiv.map_permCongrHom_le_alternatingGroup_iff e _).symm

/-- Away from characteristic `2`, if `f.HasPermGaloisGroup H`, then `f.discr` is a square in `F` if
and only if `H ≤ alternatingGroup (Fin n)`. -/
theorem HasPermGaloisGroup.isSquare_discr_iff (h : f.HasPermGaloisGroup H)
    (hchar : ringChar F ≠ 2) :
    IsSquare f.discr ↔ H ≤ alternatingGroup (Fin n) := by
  classical
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field h.separable
  rw [← h.range_le_alternatingGroup_iff,
    h.separable.isSquare_discr_iff_range_le_alternatingGroup (E := f.SplittingField) hchar]

/-- In positive degree `n`, if `f.HasPermGaloisGroup H`, then `f` is irreducible over `F` if and
only if `H` acts transitively on `Fin n`. -/
theorem HasPermGaloisGroup.irreducible_iff (h : f.HasPermGaloisGroup H) (hn : 0 < n) :
    Irreducible f ↔ IsPretransitive H (Fin n) := by
  obtain ⟨hsep, rfl, e, rfl⟩ := h
  exact (TauCeti.isPretransitive_map_range_galActionHom_iff hsep hn e).symm

/-- In positive degree `n`, a polynomial realizing a transitive subgroup `H ≤ Equiv.Perm (Fin n)`
is irreducible. -/
theorem HasPermGaloisGroup.irreducible (h : f.HasPermGaloisGroup H) [IsPretransitive H (Fin n)]
    (hn : 0 < n) : Irreducible f :=
  (h.irreducible_iff hn).mpr inferInstance

/-- If `f.HasPermGaloisGroup H`, then `f.Gal` is solvable if and only if `H` is solvable. -/
theorem HasPermGaloisGroup.isSolvable_iff (h : f.HasPermGaloisGroup H) :
    Group.IsSolvable f.Gal ↔ Group.IsSolvable H := by
  obtain ⟨-, -, e, rfl⟩ := h
  exact MulEquiv.isSolvable_congr <|
    (MonoidHom.ofInjective (Gal.galActionHom_injective f f.SplittingField)).trans
      (e.permCongrHom.subgroupMap _)

/-- If `f.HasPermGaloisGroup H`, the Galois image acts primitively on the roots if and only if `H`
acts primitively on `Fin n`. -/
theorem HasPermGaloisGroup.isPreprimitive_iff (h : f.HasPermGaloisGroup H) :
    IsPreprimitive (Gal.galActionHom f f.SplittingField).range (f.rootSet f.SplittingField) ↔
      IsPreprimitive H (Fin n) := by
  obtain ⟨-, -, e, rfl⟩ := h
  exact (Equiv.isPreprimitive_map_permCongrHom_iff e _).symm

/-- If `f.HasPermGaloisGroup H`, the full cycle-type set `Gal.cycleTypes f` equals the set of full
cycle types of elements of `H`. -/
theorem HasPermGaloisGroup.cycleTypes_eq (h : f.HasPermGaloisGroup H) :
    Gal.cycleTypes f = Equiv.Perm.fullCycleType '' (H : Set (Equiv.Perm (Fin n))) := by
  classical
  obtain ⟨-, -, e, rfl⟩ := h
  calc
    Gal.cycleTypes f = Equiv.Perm.fullCycleType ''
        ((Gal.galActionHom f f.SplittingField).range :
          Set (Equiv.Perm (f.rootSet f.SplittingField))) := by
      ext t
      exact Gal.mem_cycleTypes_iff_exists_mem_range f f.SplittingField
    _ = Equiv.Perm.fullCycleType ''
        ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom :
          Set (Equiv.Perm (Fin n))) :=
      (Equiv.image_fullCycleType_map_permCongrHom e _).symm

/-- Characterization of `f.HasPermGaloisGroup H` inside an arbitrary splitting extension `E` of `f`.
-/
theorem hasPermGaloisGroup_iff_splittingExtension (E : Type*) [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] :
    f.HasPermGaloisGroup H ↔
      f.Separable ∧ f.natDegree = n ∧
        ∃ e : f.rootSet E ≃ Fin n,
          (Gal.galActionHom f E).range.map e.permCongrHom.toMonoidHom = H := by
  let r : f.rootSet f.SplittingField ≃ f.rootSet E := Gal.rootsEquivRoots f f.SplittingField E
  have hrange : (Gal.galActionHom f E).range =
      (Gal.galActionHom f f.SplittingField).range.map r.permCongrHom.toMonoidHom := by
    ext σ
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom,
      Equiv.permCongrHom_coe]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, (Gal.galActionHom_eq_permCongr f f.SplittingField E g).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, Gal.galActionHom_eq_permCongr f f.SplittingField E g⟩
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e₀, rfl⟩
    refine ⟨r.symm.trans e₀, ?_⟩
    rw [hrange, Subgroup.map_map, ← permCongrHom_trans, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans]
  · rintro ⟨e, rfl⟩
    refine ⟨r.trans e, ?_⟩
    rw [hrange, Subgroup.map_map, ← permCongrHom_trans]

/-- Realizing the LMFDB reference subgroup `TauCeti.referenceSubgroup n j` via
`Polynomial.HasPermGaloisGroup` is equivalent to `TauCeti.HasGaloisLabel f j`. -/
theorem hasPermGaloisGroup_referenceSubgroup_iff {j : TauCeti.TransitiveGroupIndex n} :
    f.HasPermGaloisGroup (TauCeti.referenceSubgroup n j) ↔ TauCeti.HasGaloisLabel f j := by
  constructor
  · rintro ⟨hsep, hdeg, e, he⟩
    subst hdeg
    refine TauCeti.HasGaloisLabel.mk hsep e ((TauCeti.transitiveGroupLabel_iff j _).mpr ⟨1, ?_⟩)
    ext σ
    simp [← he]
  · intro h
    obtain ⟨e⟩ := nonempty_rootSet_equiv_fin h.separable (SplittingField.splits f)
    have hlab := h.transitiveGroupLabel (e.trans (finCongr h.natDegree_eq))
    rw [TauCeti.transitiveGroupLabel_iff] at hlab
    obtain ⟨τ, hτ⟩ := hlab
    refine ⟨h.separable, h.natDegree_eq, (e.trans (finCongr h.natDegree_eq)).trans τ, ?_⟩
    rw [permCongrHom_trans, ← Subgroup.map_map, ← Equiv.conj_eq_permCongrHom]
    exact hτ

end PermGaloisGroup

end Polynomial
