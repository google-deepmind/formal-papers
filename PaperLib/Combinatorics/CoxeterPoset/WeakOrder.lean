module

public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Reflection Inversion Sets and Weak Orders on Coxeter Groups

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. This module develops the reflection inversion sets of elements of `W`, their twisted cocycle
law under group multiplication, the right and left weak orders on `W`, the standard parabolic
Coxeter system on `cs.parabolic J`, and the parabolic weak-order projection onto `cs.parabolic J`.

## Main declarations

* `CoxeterMatrix.comap`: pullback of a Coxeter matrix along an injective map of index types.
* `CoxeterSystem.parabolicSystem`: canonical Coxeter system on the standard parabolic subgroup
  `cs.parabolic J` with Coxeter matrix `M.comap Subtype.val_injective`.
* `CoxeterSystem.leftInversions` and `CoxeterSystem.rightInversions`: the finite sets of left and
  right reflection inversions of an element, of cardinality `cs.length w`.
* `CoxeterSystem.leftInversions_mul`: twisted symmetric-difference cocycle identity for
  `cs.leftInversions (u * v)`.
* `CoxeterSystem.RightWeakLE` and `CoxeterSystem.LeftWeakLE`: the right and left weak order
  relations on `W`, characterized equivalently by length additivity, inversion-set inclusion, and
  reduced-word prefixes, and refining `CoxeterSystem.BruhatLE`.
* `CoxeterSystem.RightWeak` and `CoxeterSystem.LeftWeak`: bundled order carriers for the right and
  left weak partial orders with bottom element `1`, inversion order isomorphism
  `CoxeterSystem.rightWeakOrderIsoLeftWeak`, and cover characterization
  `CoxeterSystem.covBy_rightWeak_iff`.
* `CoxeterSystem.parabolicProj`: the parabolic weak-order projection onto `cs.parabolic J`,
  satisfying `cs.leftInversions (cs.parabolicProj J w) = cs.leftInversions w ∩ cs.parabolic J` and
  `cs.RightWeakLE x (cs.parabolicProj J w) ↔ cs.RightWeakLE x w` for `x ∈ cs.parabolic J`.

## References

* Paolo Sentinelli, *Reflections and quotients in Coxeter groups*, arXiv:2405.10985 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterMatrix

/-- Pull back a Coxeter matrix along an injective map of index types. -/
def comap {B B' : Type*} (M : CoxeterMatrix B) {f : B' → B} (hf : Function.Injective f) :
    CoxeterMatrix B' where
  M := M.M.submatrix f f
  isSymm := M.isSymm.submatrix f
  diagonal i := M.diagonal (f i)
  off_diagonal i j hij := M.off_diagonal (f i) (f j) (hf.ne hij)

/-- Definitional unfolding of the underlying matrix of `CoxeterMatrix.comap`. -/
theorem comap_def {B B' : Type*} (M : CoxeterMatrix B) {f : B' → B} (hf : Function.Injective f) :
    (M.comap hf).M = M.M.submatrix f f := (rfl)

/-- Entrywise evaluation of `M.comap hf`. -/
@[simp, grind =]
theorem comap_apply {B B' : Type*} (M : CoxeterMatrix B) {f : B' → B}
    (hf : Function.Injective f) (i j : B') : M.comap hf i j = M (f i) (f j) := (rfl)

end CoxeterMatrix

namespace CoxeterSystem

section ParabolicSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def parabolicMulEquiv (J : Set B) :
    (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).Group ≃* cs.parabolic J :=
  let M' := M.comap (f := (Subtype.val : J → B)) Subtype.val_injective
  let csJ := M'.toCoxeterSystem
  let hf : ∀ i j : J, M' i j = M i.val j.val := fun _ _ ↦ rfl
  let φ := csJ.parabolicHom cs hf
  have hrange : φ.range = cs.parabolic J := by rw [csJ.range_parabolicHom hf, Subtype.range_val]
  let ψ : M'.Group →* cs.parabolic J := φ.codRestrict (cs.parabolic J) fun g ↦ hrange ▸ ⟨g, rfl⟩
  MulEquiv.ofBijective ψ
    ⟨fun _ _ hxy ↦ csJ.parabolicHom_injective hf (congrArg Subtype.val hxy),
     fun ⟨_, hw⟩ ↦ let ⟨g, hg⟩ := hrange ▸ hw; ⟨g, Subtype.ext hg⟩⟩

private lemma coe_parabolicMulEquiv_simple (J : Set B) (i : J) :
    (parabolicMulEquiv cs J
      ((M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).toCoxeterSystem.simple i) :
      W) = cs.simple i.val := by
  let M' := M.comap (f := (Subtype.val : J → B)) Subtype.val_injective
  dsimp [parabolicMulEquiv]
  exact M'.toCoxeterSystem.parabolicHom_simple (cs' := cs) (fun _ _ ↦ rfl) i

/-- The canonical Coxeter system on the standard parabolic subgroup `cs.parabolic J`, indexed by
`J` with restricted Coxeter matrix `M.comap Subtype.val_injective`. -/
noncomputable def parabolicSystem (J : Set B) :
    CoxeterSystem (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective) (cs.parabolic J) :=
  (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).toCoxeterSystem.map
    (parabolicMulEquiv cs J)

/-- The `i`-th simple reflection of `cs.parabolicSystem J` coerces to `cs.simple i.1`. -/
@[simp]
theorem parabolicSystem_simple (J : Set B) (i : J) :
    ((cs.parabolicSystem J).simple i : W) = cs.simple i.val := by
  rw [parabolicSystem, map_simple]
  exact coe_parabolicMulEquiv_simple cs J i

/-- Word products in `cs.parabolicSystem J` coerce to word products in `cs`. -/
@[simp]
theorem parabolicSystem_wordProd (J : Set B) (ω : List J) :
    ((cs.parabolicSystem J).wordProd ω : W) = cs.wordProd (ω.map Subtype.val) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [(cs.parabolicSystem J).wordProd_cons, List.map_cons, cs.wordProd_cons, Subgroup.coe_mul,
      cs.parabolicSystem_simple, ih]

/-- Word length in `cs.parabolicSystem J` agrees with the ambient Coxeter length `cs.length`. -/
@[simp]
theorem parabolicSystem_length (J : Set B) (x : cs.parabolic J) :
    (cs.parabolicSystem J).length x = cs.length x.val := by
  have hf : ∀ i j : J,
      M.comap (f := (Subtype.val : J → B)) Subtype.val_injective i j = M i.val j.val :=
        fun _ _ ↦ rfl
  have hhom : (cs.parabolicSystem J).parabolicHom cs hf = (cs.parabolic J).subtype :=
    (cs.parabolicSystem J).ext_simple fun i ↦ by
      rw [parabolicHom_simple, Subgroup.coe_subtype, cs.parabolicSystem_simple]
  have hlen := (cs.parabolicSystem J).length_parabolicHom (cs' := cs) hf x
  rwa [hhom, Subgroup.coe_subtype, eq_comm] at hlen

/-- A word in `J` is reduced in `cs.parabolicSystem J` if and only if its coercion is reduced in
`cs`. -/
@[simp]
theorem parabolicSystem_isReduced_iff (J : Set B) (ω : List J) :
    (cs.parabolicSystem J).IsReduced ω ↔ cs.IsReduced (ω.map Subtype.val) := by
  rw [IsReduced, IsReduced, cs.parabolicSystem_length, cs.parabolicSystem_wordProd,
    List.length_map]

end ParabolicSystem

/-! ### Reflection inversion sets and the twisted cocycle law -/

section Inversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set of left reflection inversions of `w`: reflections `t` satisfying
`cs.length (t * w) < cs.length w`. -/
def leftInversions (w : W) : Set W := {t | cs.IsLeftInversion w t}

/-- The set of right reflection inversions of `w`: reflections `t` satisfying
`cs.length (w * t) < cs.length w`. -/
def rightInversions (w : W) : Set W := {t | cs.IsRightInversion w t}

/-- Definitional unfolding of `CoxeterSystem.leftInversions`. -/
theorem leftInversions_def (w : W) : cs.leftInversions w = {t | cs.IsLeftInversion w t} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.rightInversions`. -/
theorem rightInversions_def (w : W) : cs.rightInversions w = {t | cs.IsRightInversion w t} := (rfl)

/-- Membership characterization of `cs.leftInversions w`. -/
@[simp, grind =]
theorem mem_leftInversions {w t : W} : t ∈ cs.leftInversions w ↔ cs.IsLeftInversion w t := Iff.rfl

/-- Membership characterization of `cs.rightInversions w`. -/
@[simp, grind =]
theorem mem_rightInversions {w t : W} : t ∈ cs.rightInversions w ↔ cs.IsRightInversion w t :=
  Iff.rfl

/-- Every element of `cs.leftInversions w` is a reflection of `cs`. -/
theorem isReflection_of_mem_leftInversions {w t : W} (ht : t ∈ cs.leftInversions w) :
    cs.IsReflection t := ht.1

/-- Every element of `cs.rightInversions w` is a reflection of `cs`. -/
theorem isReflection_of_mem_rightInversions {w t : W} (ht : t ∈ cs.rightInversions w) :
    cs.IsReflection t := ht.1

/-- The identity element `1` has no left reflection inversions. -/
@[simp]
theorem leftInversions_one : cs.leftInversions 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ by simp [IsLeftInversion] at ht

/-- The identity element `1` has no right reflection inversions. -/
@[simp]
theorem rightInversions_one : cs.rightInversions 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ by simp [IsRightInversion] at ht

/-- The right inversions of `w` coincide with the left inversions of `w⁻¹`. -/
theorem rightInversions_eq_leftInversions_inv (w : W) :
    cs.rightInversions w = cs.leftInversions w⁻¹ := by
  ext t; simp [cs.isLeftInversion_inv_iff]

/-- The left inversions of `w⁻¹` coincide with the right inversions of `w`. -/
theorem leftInversions_inv (w : W) : cs.leftInversions w⁻¹ = cs.rightInversions w :=
  (cs.rightInversions_eq_leftInversions_inv w).symm

/-- For a reduced word `ω`, `cs.leftInversions (cs.wordProd ω)` is the set of entries of its left
inversion sequence `cs.leftInvSeq ω`. -/
theorem leftInversions_eq_setOf_mem_leftInvSeq {ω : List B} (hω : cs.IsReduced ω) :
    cs.leftInversions (cs.wordProd ω) = {t | t ∈ cs.leftInvSeq ω} := by
  ext t; simp [cs.mem_leftInvSeq_iff_isLeftInversion hω]

/-- For a reduced word `ω`, `cs.rightInversions (cs.wordProd ω)` is the set of entries of its right
inversion sequence `cs.rightInvSeq ω`. -/
theorem rightInversions_eq_setOf_mem_rightInvSeq {ω : List B} (hω : cs.IsReduced ω) :
    cs.rightInversions (cs.wordProd ω) = {t | t ∈ cs.rightInvSeq ω} := by
  ext t; simp [cs.mem_rightInvSeq_iff_isRightInversion hω]

/-- Every element of a Coxeter group has finitely many left inversions. -/
theorem finite_leftInversions (w : W) : (cs.leftInversions w).Finite := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hset : cs.leftInversions (cs.wordProd ω) = ((cs.leftInvSeq ω).toFinset : Set W) := by
    ext t; simp [cs.leftInversions_eq_setOf_mem_leftInvSeq hω]
  exact hset ▸ Finset.finite_toSet _

/-- Every element of a Coxeter group has finitely many right inversions. -/
theorem finite_rightInversions (w : W) : (cs.rightInversions w).Finite :=
  cs.rightInversions_eq_leftInversions_inv w ▸ cs.finite_leftInversions w⁻¹

/-- The number of left inversions of `w` equals its Coxeter length `cs.length w`. -/
@[simp]
theorem ncard_leftInversions (w : W) : (cs.leftInversions w).ncard = cs.length w := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hset : cs.leftInversions (cs.wordProd ω) = ((cs.leftInvSeq ω).toFinset : Set W) := by
    ext t; simp [cs.leftInversions_eq_setOf_mem_leftInvSeq hω]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hω.nodup_leftInvSeq,
    cs.length_leftInvSeq, hω.eq]

/-- The number of right inversions of `w` equals its Coxeter length `cs.length w`. -/
@[simp]
theorem ncard_rightInversions (w : W) : (cs.rightInversions w).ncard = cs.length w := by
  rw [cs.rightInversions_eq_leftInversions_inv, cs.ncard_leftInversions, cs.length_inv]

/-- The only left reflection inversion of a simple reflection `cs.simple i` is itself. -/
@[simp]
theorem leftInversions_simple (i : B) : cs.leftInversions (cs.simple i) = {cs.simple i} := by
  simpa using cs.leftInversions_eq_setOf_mem_leftInvSeq (ω := [i]) (by simp [IsReduced])

/-- The only right reflection inversion of a simple reflection `cs.simple i` is itself. -/
@[simp]
theorem rightInversions_simple (i : B) : cs.rightInversions (cs.simple i) = {cs.simple i} := by
  rw [cs.rightInversions_eq_leftInversions_inv, cs.inv_simple, cs.leftInversions_simple]

private lemma conj_injective (u : W) : Function.Injective (fun t : W ↦ u * t * u⁻¹) := by
  intro x y h
  simpa [mul_assoc] using congrArg (fun z ↦ u⁻¹ * z * u) h

/-- When `i` is not a left descent of `w`, `cs.simple i` does not lie in the `cs.simple i`-conjugate
image of `cs.leftInversions w`. -/
theorem simple_notMem_image_leftInversions_of_not_isLeftDescent {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) :
    cs.simple i ∉ (fun t ↦ cs.simple i * t * cs.simple i) '' cs.leftInversions w := by
  rintro ⟨t, ht, heq⟩
  have hts : t = cs.simple i := by
    simpa [mul_assoc] using congrArg (fun z ↦ cs.simple i * z * cs.simple i) heq
  rw [hts, cs.mem_leftInversions, cs.isLeftInversion_simple_iff_isLeftDescent] at ht
  exact h ht

/-- Left-multiplying `w` by a simple reflection `cs.simple i` that is not a left descent of `w`
conjugates all left inversions of `w` by `cs.simple i` and adjoins `cs.simple i`. -/
theorem leftInversions_simple_mul_of_not_isLeftDescent {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) :
    cs.leftInversions (cs.simple i * w) =
      insert (cs.simple i) ((fun t ↦ cs.simple i * t * cs.simple i) '' cs.leftInversions w) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcons : cs.IsReduced (i :: ω) := cs.isReduced_cons_of_not_isLeftDescent h hω rfl
  rw [← cs.wordProd_cons i ω, cs.leftInversions_eq_setOf_mem_leftInvSeq hcons,
    cs.leftInversions_eq_setOf_mem_leftInvSeq hω]
  ext t; simp [leftInvSeq]

/-- When `i` is a left descent of `w`, the left inversions of `w` are obtained from those of
`cs.simple i * w` by conjugating by `cs.simple i` and adjoining `cs.simple i`. -/
theorem leftInversions_simple_mul_of_isLeftDescent {w : W} {i : B} (h : cs.IsLeftDescent w i) :
    cs.leftInversions w =
      insert (cs.simple i)
        ((fun t ↦ cs.simple i * t * cs.simple i) '' cs.leftInversions (cs.simple i * w)) := by
  simpa using cs.leftInversions_simple_mul_of_not_isLeftDescent
    (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h)

private lemma leftInversions_simple_mul_eq_symmDiff (i : B) (v : W) :
    cs.leftInversions (cs.simple i * v) =
      symmDiff {cs.simple i}
        ((fun t ↦ cs.simple i * t * cs.simple i) '' cs.leftInversions v) := by
  by_cases hv : cs.IsLeftDescent v i
  · have himg : (fun t ↦ cs.simple i * t * cs.simple i) '' cs.leftInversions v =
        insert (cs.simple i) (cs.leftInversions (cs.simple i * v)) := by
      rw [cs.leftInversions_simple_mul_of_isLeftDescent hv, Set.image_insert_eq]
      have hcomp : ((fun t ↦ cs.simple i * t * cs.simple i) ∘
          (fun t ↦ cs.simple i * t * cs.simple i)) = id := by ext t; simp [mul_assoc]
      rw [← Set.image_comp, hcomp, Set.image_id, cs.simple_mul_simple_self, one_mul]
    have hnotin : cs.simple i ∉ cs.leftInversions (cs.simple i * v) := by
      rw [cs.mem_leftInversions, cs.isLeftInversion_simple_iff_isLeftDescent]
      exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hv
    rw [himg]; ext x
    simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun hx ↦ Or.inr ⟨Or.inr hx, fun hxs ↦ hnotin (hxs ▸ hx)⟩, ?_⟩
    rintro (⟨rfl, h⟩ | ⟨rfl | hx, hne⟩)
    · exact absurd (Or.inl rfl) h
    · exact absurd rfl hne
    · exact hx
  · have hnotin := cs.simple_notMem_image_leftInversions_of_not_isLeftDescent hv
    rw [cs.leftInversions_simple_mul_of_not_isLeftDescent hv]; ext x
    simp only [Set.mem_insert_iff, Set.mem_symmDiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hx)
      · exact Or.inl ⟨rfl, hnotin⟩
      · exact Or.inr ⟨hx, fun hxs ↦ hnotin (hxs ▸ hx)⟩
    · rintro (⟨rfl, -⟩ | ⟨hx, -⟩)
      · exact Or.inl rfl
      · exact Or.inr hx

/-- Twisted cocycle law for left reflection inversions: the left inversions of `u * v` are the
symmetric difference of `cs.leftInversions u` and the `u`-conjugate of `cs.leftInversions v`. -/
theorem leftInversions_mul (u v : W) :
    cs.leftInversions (u * v) =
      symmDiff (cs.leftInversions u) ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions v) := by
  induction u using cs.simple_induction_left generalizing v with
  | one => ext t; simp [Set.mem_symmDiff]
  | mul_simple_left u i ih =>
    have h1 := leftInversions_simple_mul_eq_symmDiff cs i (u * v)
    have h2 := leftInversions_simple_mul_eq_symmDiff cs i u
    have hinj : Function.Injective (fun t : W ↦ cs.simple i * t * cs.simple i) := by
      simpa using conj_injective (cs.simple i)
    have himg_symm : ∀ A B : Set W,
        (fun t ↦ cs.simple i * t * cs.simple i) '' symmDiff A B =
          symmDiff ((fun t ↦ cs.simple i * t * cs.simple i) '' A)
            ((fun t ↦ cs.simple i * t * cs.simple i) '' B) := fun A B ↦ by
      rw [symmDiff_def, Set.image_union, Set.image_sdiff hinj, Set.image_sdiff hinj, ← symmDiff_def]
    have himg_comp :
        (fun t ↦ cs.simple i * t * cs.simple i) '' ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions v) =
          (fun t ↦ cs.simple i * u * t * (cs.simple i * u)⁻¹) '' cs.leftInversions v := by
      rw [← Set.image_comp]; congr 1; ext t; simp [mul_assoc]
    rw [mul_assoc, h1, ih v, himg_symm, himg_comp, ← symmDiff_assoc, ← h2]

end Inversions

/-! ### Right and left weak orders -/

section WeakOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The right weak order relation on `W`: `u` precedes `w` when
`cs.length u + cs.length (u⁻¹ * w) = cs.length w`. -/
def RightWeakLE (u w : W) : Prop := cs.length u + cs.length (u⁻¹ * w) = cs.length w

/-- The left weak order relation on `W`: `u` precedes `w` when
`cs.length (w * u⁻¹) + cs.length u = cs.length w`. -/
def LeftWeakLE (u w : W) : Prop := cs.length (w * u⁻¹) + cs.length u = cs.length w

/-- Definitional unfolding of `CoxeterSystem.RightWeakLE`. -/
theorem rightWeakLE_def (u w : W) :
    cs.RightWeakLE u w = (cs.length u + cs.length (u⁻¹ * w) = cs.length w) := (rfl)

/-- Definitional unfolding of `CoxeterSystem.LeftWeakLE`. -/
theorem leftWeakLE_def (u w : W) :
    cs.LeftWeakLE u w = (cs.length (w * u⁻¹) + cs.length u = cs.length w) := (rfl)

/-- Characterization of `cs.RightWeakLE u w` via length additivity. -/
@[grind =]
theorem rightWeakLE_iff {u w : W} :
    cs.RightWeakLE u w ↔ cs.length u + cs.length (u⁻¹ * w) = cs.length w := Iff.rfl

/-- Characterization of `cs.LeftWeakLE u w` via length additivity. -/
@[grind =]
theorem leftWeakLE_iff {u w : W} :
    cs.LeftWeakLE u w ↔ cs.length (w * u⁻¹) + cs.length u = cs.length w := Iff.rfl

/-- Inversion exchanges the left weak order with the right weak order. -/
theorem leftWeakLE_iff_rightWeakLE_inv {u w : W} :
    cs.LeftWeakLE u w ↔ cs.RightWeakLE u⁻¹ w⁻¹ := by
  rw [leftWeakLE_iff, rightWeakLE_iff, inv_inv, ← cs.length_inv (w * u⁻¹), mul_inv_rev, inv_inv,
    cs.length_inv u, cs.length_inv w, add_comm]

/-- Inversion exchanges the right weak order with the left weak order. -/
theorem rightWeakLE_iff_leftWeakLE_inv {u w : W} :
    cs.RightWeakLE u w ↔ cs.LeftWeakLE u⁻¹ w⁻¹ := by
  rw [leftWeakLE_iff_rightWeakLE_inv, inv_inv, inv_inv]

/-- Right weak order on inverses `u⁻¹`, `w⁻¹` is equivalent to left weak order on `u`, `w`. -/
@[simp]
theorem rightWeakLE_inv_iff_leftWeakLE {u w : W} :
    cs.RightWeakLE u⁻¹ w⁻¹ ↔ cs.LeftWeakLE u w := cs.leftWeakLE_iff_rightWeakLE_inv.symm

/-- Left weak order on inverses `u⁻¹`, `w⁻¹` is equivalent to right weak order on `u`, `w`. -/
@[simp]
theorem leftWeakLE_inv_iff_rightWeakLE {u w : W} :
    cs.LeftWeakLE u⁻¹ w⁻¹ ↔ cs.RightWeakLE u w := cs.rightWeakLE_iff_leftWeakLE_inv.symm

/-- Reflexivity of the right weak order. -/
@[refl] theorem rightWeakLE_refl (w : W) : cs.RightWeakLE w w := by simp [RightWeakLE]

/-- Reflexivity of the left weak order. -/
@[refl] theorem leftWeakLE_refl (w : W) : cs.LeftWeakLE w w := by simp [LeftWeakLE]

section DotOrder

variable {cs}

/-- Transitivity of the right weak order. -/
theorem RightWeakLE.trans {u v w : W} (h₁ : cs.RightWeakLE u v) (h₂ : cs.RightWeakLE v w) :
    cs.RightWeakLE u w := by
  rw [cs.rightWeakLE_iff] at h₁ h₂ ⊢
  have hmul : cs.length (u⁻¹ * w) ≤ cs.length (u⁻¹ * v) + cs.length (v⁻¹ * w) := by
    simpa [mul_assoc] using cs.length_mul_le (u⁻¹ * v) (v⁻¹ * w)
  have hlow : cs.length w ≤ cs.length u + cs.length (u⁻¹ * w) := by
    simpa using cs.length_mul_le u (u⁻¹ * w)
  omega

/-- Length is monotone along the right weak order. -/
theorem RightWeakLE.length_le {u w : W} (h : cs.RightWeakLE u w) : cs.length u ≤ cs.length w := by
  rw [cs.rightWeakLE_iff] at h; omega

/-- Length is strictly monotone along strict right weak order comparisons. -/
theorem RightWeakLE.length_lt_of_ne {u w : W} (h : cs.RightWeakLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  rw [cs.rightWeakLE_iff] at h
  have hpos : cs.length (u⁻¹ * w) ≠ 0 :=
    mt cs.length_eq_zero_iff.mp fun h1 ↦ hne (inv_mul_eq_one.mp h1)
  omega

/-- Antisymmetry of the right weak order. -/
theorem RightWeakLE.antisymm {u w : W} (h₁ : cs.RightWeakLE u w) (h₂ : cs.RightWeakLE w u) :
    u = w := by
  rw [cs.rightWeakLE_iff] at h₁ h₂
  exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp (by omega))

/-- Transitivity of the left weak order. -/
theorem LeftWeakLE.trans {u v w : W} (h₁ : cs.LeftWeakLE u v) (h₂ : cs.LeftWeakLE v w) :
    cs.LeftWeakLE u w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- Length is monotone along the left weak order. -/
theorem LeftWeakLE.length_le {u w : W} (h : cs.LeftWeakLE u w) : cs.length u ≤ cs.length w := by
  rw [cs.leftWeakLE_iff] at h; omega

/-- Length is strictly monotone along strict left weak order comparisons. -/
theorem LeftWeakLE.length_lt_of_ne {u w : W} (h : cs.LeftWeakLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv] at h
  simpa using h.length_lt_of_ne (mt inv_inj.mp hne)

/-- Antisymmetry of the left weak order. -/
theorem LeftWeakLE.antisymm {u w : W} (h₁ : cs.LeftWeakLE u w) (h₂ : cs.LeftWeakLE w u) :
    u = w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv] at h₁ h₂
  exact inv_inj.mp (h₁.antisymm h₂)

end DotOrder

/-- The identity element `1` is the least element in the right weak order. -/
@[simp] theorem one_rightWeakLE (w : W) : cs.RightWeakLE 1 w := by simp [RightWeakLE]

/-- An element lies below `1` in the right weak order if and only if it equals `1`. -/
@[simp]
theorem rightWeakLE_one_iff {w : W} : cs.RightWeakLE w 1 ↔ w = 1 :=
  ⟨fun h ↦ h.antisymm (cs.one_rightWeakLE w), fun h ↦ h ▸ cs.rightWeakLE_refl 1⟩

/-- The identity element `1` is the least element in the left weak order. -/
@[simp] theorem one_leftWeakLE (w : W) : cs.LeftWeakLE 1 w := by simp [LeftWeakLE]

/-- An element lies below `1` in the left weak order if and only if it equals `1`. -/
@[simp]
theorem leftWeakLE_one_iff {w : W} : cs.LeftWeakLE w 1 ↔ w = 1 :=
  ⟨fun h ↦ h.antisymm (cs.one_leftWeakLE w), fun h ↦ h ▸ cs.leftWeakLE_refl 1⟩

/-- A simple reflection `cs.simple i` precedes `w` in the right weak order if and only if `i` is a
left descent of `w`. -/
@[simp]
theorem simple_rightWeakLE_iff_isLeftDescent {w : W} {i : B} :
    cs.RightWeakLE (cs.simple i) w ↔ cs.IsLeftDescent w i := by
  rw [rightWeakLE_iff, cs.inv_simple, cs.length_simple, add_comm, cs.isLeftDescent_iff]

/-- A simple reflection `cs.simple i` precedes `w` in the left weak order if and only if `i` is a
right descent of `w`. -/
@[simp]
theorem simple_leftWeakLE_iff_isRightDescent {w : W} {i : B} :
    cs.LeftWeakLE (cs.simple i) w ↔ cs.IsRightDescent w i := by
  rw [leftWeakLE_iff, cs.inv_simple, cs.length_simple, cs.isRightDescent_iff]

/-- When a simple reflection `cs.simple i` is a left descent of both `u` and `w`, left
multiplication by `cs.simple i` preserves and reflects the right weak order. -/
theorem rightWeakLE_simple_mul_iff {u w : W} {i : B}
    (hu : cs.IsLeftDescent u i) (hw : cs.IsLeftDescent w i) :
    cs.RightWeakLE u w ↔ cs.RightWeakLE (cs.simple i * u) (cs.simple i * w) := by
  have hu' := cs.isLeftDescent_iff.mp hu
  have hw' := cs.isLeftDescent_iff.mp hw
  have hmul : (cs.simple i * u)⁻¹ * (cs.simple i * w) = u⁻¹ * w := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
  rw [cs.rightWeakLE_iff, cs.rightWeakLE_iff, hmul]
  omega

/-- When `u` precedes `w` in the right weak order, `cs.leftInversions u` and the `u`-conjugate of
`cs.leftInversions (u⁻¹ * w)` are disjoint. -/
theorem disjoint_leftInversions_of_rightWeakLE {u w : W} (h : cs.RightWeakLE u w) :
    Disjoint (cs.leftInversions u) ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * w)) := by
  set A := cs.leftInversions u
  set B := (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * w)
  have hA : A.Finite := cs.finite_leftInversions u
  have hB : B.Finite := (cs.finite_leftInversions (u⁻¹ * w)).image _
  have hBcard : B.ncard = cs.length (u⁻¹ * w) := by
    rw [Set.ncard_image_of_injective _ (conj_injective u), cs.ncard_leftInversions]
  have hsymm : cs.leftInversions w = symmDiff A B := by
    simpa [A, B] using cs.leftInversions_mul u (u⁻¹ * w)
  have hscard : (symmDiff A B).ncard = cs.length w := by rw [← hsymm, cs.ncard_leftInversions]
  have hsub : symmDiff A B ⊆ A ∪ B :=
    fun _ hx ↦ hx.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hle : (symmDiff A B).ncard ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub (hA.union hB)
  have hadd := Set.ncard_union_add_ncard_inter A B hA hB
  have hlen : cs.length u + cs.length (u⁻¹ * w) = cs.length w := h
  rw [cs.ncard_leftInversions, hBcard] at hadd
  exact Set.disjoint_iff_inter_eq_empty.mpr
    ((Set.ncard_eq_zero (hA.inter_of_left B)).mp (by omega))

/-- When `u` precedes `w` in the right weak order, `cs.leftInversions w` decomposes as the
disjoint union of `cs.leftInversions u` and the `u`-conjugate of `cs.leftInversions (u⁻¹ * w)`. -/
theorem leftInversions_eq_union_of_rightWeakLE {u w : W} (h : cs.RightWeakLE u w) :
    cs.leftInversions w =
      cs.leftInversions u ∪ (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * w) := by
  have hsymm : cs.leftInversions w =
      symmDiff (cs.leftInversions u)
        ((fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * w)) := by
    simpa using cs.leftInversions_mul u (u⁻¹ * w)
  rw [hsymm, (cs.disjoint_leftInversions_of_rightWeakLE h).symmDiff_eq_sup]

/-- Characterization of the right weak order by inclusion of left reflection inversion sets. -/
theorem rightWeakLE_iff_leftInversions_subset {u w : W} :
    cs.RightWeakLE u w ↔ cs.leftInversions u ⊆ cs.leftInversions w := by
  refine ⟨fun h ↦ ?_, fun hsub ↦ ?_⟩
  · rw [cs.leftInversions_eq_union_of_rightWeakLE h]
    exact Set.subset_union_left
  · set A := cs.leftInversions u
    set B := (fun t ↦ u * t * u⁻¹) '' cs.leftInversions (u⁻¹ * w)
    have hsymm : cs.leftInversions w = symmDiff A B := by
      simpa [A, B] using cs.leftInversions_mul u (u⁻¹ * w)
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      rcases (hsymm ▸ hsub hxA : x ∈ symmDiff A B) with ⟨-, hnotB⟩ | ⟨-, hnotA⟩
      · exact hnotB hxB
      · exact hnotA hxA
    have hunion : cs.leftInversions w = A ∪ B := by rw [hsymm, hdisj.symmDiff_eq_sup]
    have hcard := congrArg Set.ncard hunion
    rw [cs.ncard_leftInversions,
      Set.ncard_union_eq hdisj (cs.finite_leftInversions u)
        ((cs.finite_leftInversions (u⁻¹ * w)).image _),
      cs.ncard_leftInversions, Set.ncard_image_of_injective _ (conj_injective u),
      cs.ncard_leftInversions] at hcard
    exact hcard.symm

/-- Characterization of the left weak order by inclusion of right reflection inversion sets. -/
theorem leftWeakLE_iff_rightInversions_subset {u w : W} :
    cs.LeftWeakLE u w ↔ cs.rightInversions u ⊆ cs.rightInversions w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, cs.rightWeakLE_iff_leftInversions_subset,
    cs.rightInversions_eq_leftInversions_inv, cs.rightInversions_eq_leftInversions_inv]

/-- An element of a Coxeter group is uniquely determined by its set of left inversions. -/
theorem leftInversions_injective : Function.Injective cs.leftInversions := fun _ _ h ↦
  (cs.rightWeakLE_iff_leftInversions_subset.mpr h.le).antisymm
    (cs.rightWeakLE_iff_leftInversions_subset.mpr h.ge)

/-- An element of a Coxeter group is uniquely determined by its set of right inversions. -/
theorem rightInversions_injective : Function.Injective cs.rightInversions := fun _ _ h ↦
  (cs.leftWeakLE_iff_rightInversions_subset.mpr h.le).antisymm
    (cs.leftWeakLE_iff_rightInversions_subset.mpr h.ge)

/-- Reduced-prefix characterization of the right weak order: `u` precedes `w` if and only if some
reduced word for `u` extends on the right to a reduced word for `w`. -/
theorem rightWeakLE_iff_exists_isReduced_append {u w : W} :
    cs.RightWeakLE u w ↔
      ∃ ω₁ ω₂ : List B,
        cs.IsReduced (ω₁ ++ ω₂) ∧ cs.wordProd ω₁ = u ∧ cs.wordProd (ω₁ ++ ω₂) = w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨ω₁, hω₁, hu⟩ := cs.exists_isReduced u
    obtain ⟨ω₂, hω₂, hv⟩ := cs.exists_isReduced (u⁻¹ * w)
    have hprod : cs.wordProd (ω₁ ++ ω₂) = w := by
      rw [cs.wordProd_append, ← hu, ← hv, mul_inv_cancel_left]
    refine ⟨ω₁, ω₂, ?_, hu.symm, hprod⟩
    rw [IsReduced, hprod, List.length_append, ← hω₁.eq, ← hω₂.eq, ← hu, ← hv]
    exact h.symm
  · rintro ⟨ω₁, ω₂, hred, rfl, rfl⟩
    have h1 : cs.IsReduced ω₁ := by simpa [List.take_left] using hred.take ω₁.length
    have h2 : cs.IsReduced ω₂ := by simpa [List.drop_left] using hred.drop ω₁.length
    have hinv : (cs.wordProd ω₁)⁻¹ * cs.wordProd (ω₁ ++ ω₂) = cs.wordProd ω₂ := by
      rw [cs.wordProd_append, inv_mul_cancel_left]
    rw [cs.rightWeakLE_iff, hinv, h1.eq, h2.eq, hred.eq, List.length_append]

section BruhatRefinement

variable {cs}

/-- The right weak order refines the Bruhat order. -/
theorem RightWeakLE.bruhatLE {u w : W} (h : cs.RightWeakLE u w) : cs.BruhatLE u w := by
  obtain ⟨ω₁, ω₂, hred, rfl, rfl⟩ := cs.rightWeakLE_iff_exists_isReduced_append.mp h
  exact cs.bruhatLE_wordProd_of_sublist hred (List.sublist_append_left ω₁ ω₂)

/-- The left weak order refines the Bruhat order. -/
theorem LeftWeakLE.bruhatLE {u w : W} (h : cs.LeftWeakLE u w) : cs.BruhatLE u w :=
  cs.bruhatLE_inv_iff.mp (cs.leftWeakLE_iff_rightWeakLE_inv.mp h).bruhatLE

end BruhatRefinement

/-- The right weak order packaged as a `PartialOrder` structure on `W`. -/
@[instance_reducible]
def rightWeakPartialOrder : PartialOrder W where
  le := cs.RightWeakLE
  le_refl := cs.rightWeakLE_refl
  le_trans _ _ _ := RightWeakLE.trans
  le_antisymm _ _ := RightWeakLE.antisymm

/-- The `≤` relation of `cs.rightWeakPartialOrder` is `cs.RightWeakLE`. -/
@[simp] theorem rightWeakPartialOrder_le : cs.rightWeakPartialOrder.le = cs.RightWeakLE := (rfl)

/-- The strict `<` relation of `cs.rightWeakPartialOrder` is `cs.RightWeakLE u w ∧ u ≠ w`. -/
@[simp]
theorem rightWeakPartialOrder_lt {u w : W} :
    cs.rightWeakPartialOrder.lt u w ↔ cs.RightWeakLE u w ∧ u ≠ w :=
  @lt_iff_le_and_ne W cs.rightWeakPartialOrder u w

/-- The left weak order packaged as a `PartialOrder` structure on `W`. -/
@[instance_reducible]
def leftWeakPartialOrder : PartialOrder W where
  le := cs.LeftWeakLE
  le_refl := cs.leftWeakLE_refl
  le_trans _ _ _ := LeftWeakLE.trans
  le_antisymm _ _ := LeftWeakLE.antisymm

/-- The `≤` relation of `cs.leftWeakPartialOrder` is `cs.LeftWeakLE`. -/
@[simp] theorem leftWeakPartialOrder_le : cs.leftWeakPartialOrder.le = cs.LeftWeakLE := (rfl)

/-- The strict `<` relation of `cs.leftWeakPartialOrder` is `cs.LeftWeakLE u w ∧ u ≠ w`. -/
@[simp]
theorem leftWeakPartialOrder_lt {u w : W} :
    cs.leftWeakPartialOrder.lt u w ↔ cs.LeftWeakLE u w ∧ u ≠ w :=
  @lt_iff_le_and_ne W cs.leftWeakPartialOrder u w

end WeakOrder

/-! ### Bundled carriers for the right and left weak orders -/

section BundledWeak

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Bundled type wrapper equipping `W` with the right weak partial order of `cs`. -/
structure RightWeak (cs : CoxeterSystem M W) where
  /-- Wrap an element of `W` in `cs.RightWeak`. -/
  ofElem ::
  /-- The underlying element of `W`. -/
  elem : W

/-- Bundled type wrapper equipping `W` with the left weak partial order of `cs`. -/
structure LeftWeak (cs : CoxeterSystem M W) where
  /-- Wrap an element of `W` in `cs.LeftWeak`. -/
  ofElem ::
  /-- The underlying element of `W`. -/
  elem : W

namespace RightWeak

variable {cs : CoxeterSystem M W}

/-- Two elements of `cs.RightWeak` are equal if their underlying elements of `W` agree. -/
@[ext (iff := false)]
theorem ext {x y : cs.RightWeak} (h : x.elem = y.elem) : x = y := by
  cases x; cases y; congr

/-- Extensionality characterization of equality in `cs.RightWeak`. -/
theorem ext_iff {x y : cs.RightWeak} : x = y ↔ x.elem = y.elem :=
  ⟨congrArg elem, ext⟩

/-- Unwrapping `RightWeak.ofElem w` returns `w`. -/
@[simp] theorem elem_ofElem (w : W) : (ofElem (cs := cs) w).elem = w := (rfl)

/-- Re-wrapping `a.elem` via `RightWeak.ofElem` recovers `a`. -/
@[simp] theorem ofElem_elem (a : cs.RightWeak) : ofElem a.elem = a := (rfl)

/-- Canonical equivalence between `cs.RightWeak` and the underlying group `W`. -/
def equiv : cs.RightWeak ≃ W where
  toFun := elem
  invFun := ofElem
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `RightWeak.equiv` returns the underlying group element. -/
@[simp] theorem equiv_apply (a : cs.RightWeak) : equiv a = a.elem := (rfl)

/-- Evaluation of `RightWeak.equiv.symm` wraps a group element in `cs.RightWeak`. -/
@[simp] theorem equiv_symm_apply (w : W) : (equiv (cs := cs)).symm w = ofElem w := (rfl)

/-- Partial order instance on `cs.RightWeak` induced by `cs.RightWeakLE`. -/
instance instPartialOrder : PartialOrder cs.RightWeak where
  le a b := cs.RightWeakLE a.elem b.elem
  le_refl a := cs.rightWeakLE_refl a.elem
  le_trans _ _ _ := RightWeakLE.trans
  le_antisymm _ _ h₁ h₂ := RightWeak.ext (h₁.antisymm h₂)

/-- Comparison `a ≤ b` in `cs.RightWeak` is equivalent to `cs.RightWeakLE a.elem b.elem`. -/
@[simp, grind =]
theorem le_iff {a b : cs.RightWeak} : a ≤ b ↔ cs.RightWeakLE a.elem b.elem := Iff.rfl

/-- Strict comparison `a < b` in `cs.RightWeak` is equivalent to
`cs.RightWeakLE a.elem b.elem ∧ a.elem ≠ b.elem`. -/
@[simp]
theorem lt_iff {a b : cs.RightWeak} :
    a < b ↔ cs.RightWeakLE a.elem b.elem ∧ a.elem ≠ b.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, RightWeak.ext_iff]

/-- Bottom element instance on `cs.RightWeak`, given by the group identity `1`. -/
instance instOrderBot : OrderBot cs.RightWeak where
  bot := ofElem 1
  bot_le a := cs.one_rightWeakLE a.elem

/-- The underlying group element of `⊥ : cs.RightWeak` is `1`. -/
@[simp] theorem bot_elem : (⊥ : cs.RightWeak).elem = 1 := (rfl)

end RightWeak

namespace LeftWeak

variable {cs : CoxeterSystem M W}

/-- Two elements of `cs.LeftWeak` are equal if their underlying elements of `W` agree. -/
@[ext (iff := false)]
theorem ext {x y : cs.LeftWeak} (h : x.elem = y.elem) : x = y := by
  cases x; cases y; congr

/-- Extensionality characterization of equality in `cs.LeftWeak`. -/
theorem ext_iff {x y : cs.LeftWeak} : x = y ↔ x.elem = y.elem :=
  ⟨congrArg elem, ext⟩

/-- Unwrapping `LeftWeak.ofElem w` returns `w`. -/
@[simp] theorem elem_ofElem (w : W) : (ofElem (cs := cs) w).elem = w := (rfl)

/-- Re-wrapping `a.elem` via `LeftWeak.ofElem` recovers `a`. -/
@[simp] theorem ofElem_elem (a : cs.LeftWeak) : ofElem a.elem = a := (rfl)

/-- Canonical equivalence between `cs.LeftWeak` and the underlying group `W`. -/
def equiv : cs.LeftWeak ≃ W where
  toFun := elem
  invFun := ofElem
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `LeftWeak.equiv` returns the underlying group element. -/
@[simp] theorem equiv_apply (a : cs.LeftWeak) : equiv a = a.elem := (rfl)

/-- Evaluation of `LeftWeak.equiv.symm` wraps a group element in `cs.LeftWeak`. -/
@[simp] theorem equiv_symm_apply (w : W) : (equiv (cs := cs)).symm w = ofElem w := (rfl)

/-- Partial order instance on `cs.LeftWeak` induced by `cs.LeftWeakLE`. -/
instance instPartialOrder : PartialOrder cs.LeftWeak where
  le a b := cs.LeftWeakLE a.elem b.elem
  le_refl a := cs.leftWeakLE_refl a.elem
  le_trans _ _ _ := LeftWeakLE.trans
  le_antisymm _ _ h₁ h₂ := LeftWeak.ext (h₁.antisymm h₂)

/-- Comparison `a ≤ b` in `cs.LeftWeak` is equivalent to `cs.LeftWeakLE a.elem b.elem`. -/
@[simp, grind =]
theorem le_iff {a b : cs.LeftWeak} : a ≤ b ↔ cs.LeftWeakLE a.elem b.elem := Iff.rfl

/-- Strict comparison `a < b` in `cs.LeftWeak` is equivalent to
`cs.LeftWeakLE a.elem b.elem ∧ a.elem ≠ b.elem`. -/
@[simp]
theorem lt_iff {a b : cs.LeftWeak} :
    a < b ↔ cs.LeftWeakLE a.elem b.elem ∧ a.elem ≠ b.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, LeftWeak.ext_iff]

/-- Bottom element instance on `cs.LeftWeak`, given by the group identity `1`. -/
instance instOrderBot : OrderBot cs.LeftWeak where
  bot := ofElem 1
  bot_le a := cs.one_leftWeakLE a.elem

/-- The underlying group element of `⊥ : cs.LeftWeak` is `1`. -/
@[simp] theorem bot_elem : (⊥ : cs.LeftWeak).elem = 1 := (rfl)

end LeftWeak

variable (cs : CoxeterSystem M W)

/-- Group inversion `w ↦ w⁻¹` is an order isomorphism from `cs.RightWeak` to `cs.LeftWeak`. -/
def rightWeakOrderIsoLeftWeak : cs.RightWeak ≃o cs.LeftWeak where
  toFun a := LeftWeak.ofElem a.elem⁻¹
  invFun b := RightWeak.ofElem b.elem⁻¹
  left_inv a := by simp
  right_inv b := by simp
  map_rel_iff' := by simp

/-- Evaluation of `cs.rightWeakOrderIsoLeftWeak` sends `a` to `LeftWeak.ofElem a.elem⁻¹`. -/
@[simp]
theorem rightWeakOrderIsoLeftWeak_apply (a : cs.RightWeak) :
    cs.rightWeakOrderIsoLeftWeak a = LeftWeak.ofElem a.elem⁻¹ := (rfl)

/-- Evaluation of `cs.rightWeakOrderIsoLeftWeak.symm` sends `b` to
`RightWeak.ofElem b.elem⁻¹`. -/
@[simp]
theorem rightWeakOrderIsoLeftWeak_symm_apply (b : cs.LeftWeak) :
    cs.rightWeakOrderIsoLeftWeak.symm b = RightWeak.ofElem b.elem⁻¹ := (rfl)

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : CovBy (e a) (e b) ↔ CovBy a b :=
  ⟨fun ⟨hlt, hmid⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ hac hcb ↦ hmid (e.lt_iff_lt.mpr hac)
      (e.lt_iff_lt.mpr hcb)⟩,
   fun ⟨hlt, hmid⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb ↦ by
     refine hmid (c := e.symm c) ?_ ?_
     · simpa using e.symm.lt_iff_lt.mpr hac
     · simpa using e.symm.lt_iff_lt.mpr hcb⟩⟩

/-- Graded cover characterization of the right weak order: `w` covers `u` in `cs.RightWeak` if and
only if `w = u * cs.simple i` for some simple generator `i` with `cs.length u + 1 = cs.length w`. -/
theorem covBy_rightWeak_iff {u w : W} :
    CovBy (RightWeak.ofElem (cs := cs) u) (RightWeak.ofElem w) ↔
      ∃ i : B, w = u * cs.simple i ∧ cs.length u + 1 = cs.length w := by
  refine ⟨fun hcov ↦ ?_, ?_⟩
  · obtain ⟨huw, hne⟩ : cs.RightWeakLE u w ∧ u ≠ w := by simpa using hcov.lt
    have hne1 : u⁻¹ * w ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne1
    have hi' := cs.isLeftDescent_iff.mp hi
    have hwlen : cs.length u + cs.length (u⁻¹ * w) = cs.length w := huw
    have hmul1 : cs.length (u * cs.simple i) ≤ cs.length u + 1 := by
      simpa using cs.length_mul_le u (cs.simple i)
    have hmul2 : cs.length w ≤
        cs.length (u * cs.simple i) + cs.length (cs.simple i * (u⁻¹ * w)) := by
      have hprod : (u * cs.simple i) * (cs.simple i * (u⁻¹ * w)) = w := by
        rw [mul_assoc, ← mul_assoc (cs.simple i), cs.simple_mul_simple_self, one_mul,
          mul_inv_cancel_left]
      simpa [hprod] using cs.length_mul_le (u * cs.simple i) (cs.simple i * (u⁻¹ * w))
    have huslen : cs.length (u * cs.simple i) = cs.length u + 1 := by omega
    have huv : cs.RightWeakLE u (u * cs.simple i) := by
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]
      exact huslen.symm
    have hvw : cs.RightWeakLE (u * cs.simple i) w := by
      rw [cs.rightWeakLE_iff, mul_inv_rev, cs.inv_simple, mul_assoc]; omega
    have hlt1 : RightWeak.ofElem (cs := cs) u < RightWeak.ofElem (u * cs.simple i) := by
      simp only [RightWeak.lt_iff]
      refine ⟨huv, fun heq ↦ ?_⟩
      have := congrArg cs.length heq; omega
    have heqw : RightWeak.ofElem (cs := cs) (u * cs.simple i) = RightWeak.ofElem w :=
      (hcov.eq_or_eq hlt1.le hvw).resolve_left hlt1.ne'
    have hwu : w = u * cs.simple i := (congrArg RightWeak.elem heqw).symm
    exact ⟨i, hwu, hwu ▸ huslen.symm⟩
  · rintro ⟨i, rfl, hlen⟩
    have huw : cs.RightWeakLE u (u * cs.simple i) := by
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]; exact hlen
    have hlt : RightWeak.ofElem (cs := cs) u < RightWeak.ofElem (u * cs.simple i) := by
      simp only [RightWeak.lt_iff]
      refine ⟨huw, fun heq ↦ ?_⟩
      have := congrArg cs.length heq; omega
    refine ⟨hlt, fun c huc hcw ↦ ?_⟩
    simp only [RightWeak.lt_iff] at huc hcw
    have h1 := huc.1.length_lt_of_ne huc.2
    have h2 := hcw.1.length_lt_of_ne hcw.2
    omega

/-- Graded cover characterization of the left weak order: `w` covers `u` in `cs.LeftWeak` if and
only if `w = cs.simple i * u` for some simple generator `i` with `cs.length u + 1 = cs.length w`. -/
theorem covBy_leftWeak_iff {u w : W} :
    CovBy (LeftWeak.ofElem (cs := cs) u) (LeftWeak.ofElem w) ↔
      ∃ i : B, w = cs.simple i * u ∧ cs.length u + 1 = cs.length w := by
  rw [← orderIso_covBy_iff cs.rightWeakOrderIsoLeftWeak.symm]
  simp only [rightWeakOrderIsoLeftWeak_symm_apply, cs.covBy_rightWeak_iff, cs.length_inv]
  refine ⟨fun ⟨i, hi, hlen⟩ ↦ ⟨i, ?_, hlen⟩, fun ⟨i, hi, hlen⟩ ↦ ⟨i, ?_, hlen⟩⟩
  · simpa [mul_inv_rev] using congrArg Inv.inv hi
  · rw [hi, mul_inv_rev, cs.inv_simple]

end BundledWeak

/-! ### Parabolic weak-order projection -/

section ParabolicProj

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The parabolic weak-order projection of `w` onto `cs.parabolic J`, defined as the parabolic
factor in the unique decomposition `w = x * v` with `x ∈ cs.parabolic J` and `v` having no left
descent in `J`. -/
noncomputable def parabolicProj (J : Set B) (w : W) : W := ((cs.parabolicProdEquiv J).symm w).1.val

/-- Definitional unfolding of `CoxeterSystem.parabolicProj`. -/
theorem parabolicProj_def (J : Set B) (w : W) :
    cs.parabolicProj J w = ((cs.parabolicProdEquiv J).symm w).1.val := (rfl)

/-- The parabolic projection of `w` lies in `cs.parabolic J`. -/
theorem parabolicProj_mem (J : Set B) (w : W) : cs.parabolicProj J w ∈ cs.parabolic J :=
  ((cs.parabolicProdEquiv J).symm w).1.property

private lemma snd_parabolicProdEquiv_symm (J : Set B) (w : W) :
    ((cs.parabolicProdEquiv J).symm w).2.val = (cs.parabolicProj J w)⁻¹ * w := by
  have h := (cs.parabolicProdEquiv J).apply_symm_apply w
  rw [cs.parabolicProdEquiv_apply] at h
  exact eq_inv_mul_of_mul_eq h

/-- The right factor `(cs.parabolicProj J w)⁻¹ * w` has no left descent in `J`. -/
theorem not_isLeftDescent_parabolicProj_inv_mul (J : Set B) (w : W) {i : B} (hi : i ∈ J) :
    ¬ cs.IsLeftDescent ((cs.parabolicProj J w)⁻¹ * w) i := by
  rw [← snd_parabolicProdEquiv_symm cs J w]
  exact ((cs.parabolicProdEquiv J).symm w).2.property i hi

/-- Lengths add across the parabolic factorization of `w` via `cs.parabolicProj J w`. -/
theorem length_parabolicProj_add (J : Set B) (w : W) :
    cs.length (cs.parabolicProj J w) + cs.length ((cs.parabolicProj J w)⁻¹ * w) = cs.length w := by
  have h := cs.length_mul_of_forall_not_isLeftDescent (cs.parabolicProj_mem J w)
    (fun i hi ↦ cs.not_isLeftDescent_parabolicProj_inv_mul J w hi)
  rwa [mul_inv_cancel_left, eq_comm] at h

/-- Every element `w` lies above its parabolic projection `cs.parabolicProj J w` in the right weak
order. -/
theorem parabolicProj_rightWeakLE (J : Set B) (w : W) :
    cs.RightWeakLE (cs.parabolicProj J w) w := cs.length_parabolicProj_add J w

/-- Uniqueness characterization of `cs.parabolicProj J w`: it is the unique `x ∈ cs.parabolic J`
such that `x⁻¹ * w` has no left descent in `J`. -/
theorem parabolicProj_eq_iff {J : Set B} {x w : W} :
    cs.parabolicProj J w = x ↔
      x ∈ cs.parabolic J ∧ ∀ i ∈ J, ¬ cs.IsLeftDescent (x⁻¹ * w) i := by
  refine ⟨?_, fun ⟨hx, hv⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨cs.parabolicProj_mem J w,
      fun i hi ↦ cs.not_isLeftDescent_parabolicProj_inv_mul J w hi⟩
  · let q : cs.parabolic J × {v : W // ∀ i ∈ J, ¬ cs.IsLeftDescent v i} :=
      (⟨x, hx⟩, ⟨x⁻¹ * w, hv⟩)
    have hq : cs.parabolicProdEquiv J q = w := by
      rw [cs.parabolicProdEquiv_apply]; exact mul_inv_cancel_left x w
    exact congrArg (fun p ↦ p.1.val) ((cs.parabolicProdEquiv J).symm_apply_eq.mpr hq.symm)

/-- Elements of `cs.parabolic J` are fixed by `cs.parabolicProj J`. -/
theorem parabolicProj_eq_self_of_mem {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.parabolicProj J w = w :=
  cs.parabolicProj_eq_iff.mpr ⟨hw, fun i _ ↦ by simp [cs.not_isLeftDescent_one i]⟩

/-- The parabolic projection `cs.parabolicProj J` is idempotent. -/
@[simp]
theorem parabolicProj_idem (J : Set B) (w : W) :
    cs.parabolicProj J (cs.parabolicProj J w) = cs.parabolicProj J w :=
  cs.parabolicProj_eq_self_of_mem (cs.parabolicProj_mem J w)

/-- The parabolic projection `cs.parabolicProj J` fixes the identity element `1`. -/
@[simp]
theorem parabolicProj_one (J : Set B) : cs.parabolicProj J 1 = 1 :=
  cs.parabolicProj_eq_self_of_mem (one_mem _)

/-- Every left reflection inversion of an element of `cs.parabolic J` lies in `cs.parabolic J`. -/
theorem leftInversions_subset_parabolic {J : Set B} {x : W} (hx : x ∈ cs.parabolic J) :
    cs.leftInversions x ⊆ (cs.parabolic J : Set W) := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx
  intro t ht
  rw [cs.leftInversions_eq_setOf_mem_leftInvSeq hred] at ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  rw [cs.length_leftInvSeq] at hk
  rw [cs.getElem_leftInvSeq ω k hk]
  have htake : cs.wordProd (ω.take k) ∈ cs.parabolic J :=
    cs.wordProd_mem_parabolic fun i hi ↦ hωJ i (List.mem_of_mem_take hi)
  exact mul_mem (mul_mem htake (cs.simple_mem_parabolic (hωJ _ (List.getElem_mem hk))))
    (inv_mem htake)

/-- The left inversions of `cs.parabolicProj J w` are precisely the left inversions of `w` that lie
in the standard parabolic subgroup `cs.parabolic J`. -/
theorem leftInversions_parabolicProj (J : Set B) (w : W) :
    cs.leftInversions (cs.parabolicProj J w) = cs.leftInversions w ∩ (cs.parabolic J : Set W) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.subset_inter
      (cs.rightWeakLE_iff_leftInversions_subset.mp (cs.parabolicProj_rightWeakLE J w))
      (cs.leftInversions_subset_parabolic (cs.parabolicProj_mem J w))
  · rintro t ⟨htw, htJ⟩
    rw [cs.leftInversions_eq_union_of_rightWeakLE (cs.parabolicProj_rightWeakLE J w)] at htw
    rcases htw with htp | ⟨t', ht'v, rfl⟩
    · exact htp
    · exfalso
      have hpJ : cs.parabolicProj J w ∈ cs.parabolic J := cs.parabolicProj_mem J w
      have ht'J : t' ∈ cs.parabolic J := by
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hpJ) htJ) hpJ
      have hlen := cs.length_mul_of_forall_not_isLeftDescent ht'J
        (fun i hi ↦ cs.not_isLeftDescent_parabolicProj_inv_mul J w hi)
      have hlt : cs.length (t' * ((cs.parabolicProj J w)⁻¹ * w)) <
          cs.length ((cs.parabolicProj J w)⁻¹ * w) := ht'v.2
      omega

/-- Galois adjunction property of `cs.parabolicProj J` for the right weak order: an element
`x ∈ cs.parabolic J` precedes `cs.parabolicProj J w` if and only if `x` precedes `w`. -/
theorem rightWeakLE_parabolicProj_iff {J : Set B} {x w : W} (hx : x ∈ cs.parabolic J) :
    cs.RightWeakLE x (cs.parabolicProj J w) ↔ cs.RightWeakLE x w := by
  rw [cs.rightWeakLE_iff_leftInversions_subset, cs.leftInversions_parabolicProj,
    Set.subset_inter_iff, and_iff_left (cs.leftInversions_subset_parabolic hx),
    ← cs.rightWeakLE_iff_leftInversions_subset]

end ParabolicProj

/-! ### Non-vacuity witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, the right weak order holds strictly between concrete distinct
permutations while failing on a Bruhat-comparable pair, witnessing both non-vacuity and strict
refinement of `CoxeterSystem.BruhatLE` by `CoxeterSystem.RightWeakLE`. -/
theorem exists_bruhatLE_and_not_rightWeakLE_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ u v w : Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.RightWeakLE v w ∧ v ≠ w ∧
      cs.BruhatLE u w ∧ ¬ cs.RightWeakLE u w := by
  let cs := TauCeti.permCoxeterSystem 3
  let s0 : Equiv.Perm (Fin 3) := cs.simple 0
  let s1 : Equiv.Perm (Fin 3) := cs.simple 1
  let w : Equiv.Perm (Fin 3) := s0 * s1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hw_ne_one : w ≠ 1 := fun hw ↦ by
    have hs : s0 = s1 := (mul_eq_one_iff_eq_inv.mp hw).trans (cs.inv_simple 1)
    exact h01 (cs.simple_injective hs)
  have hw_len : cs.length w = 2 := by
    have hle : cs.length w ≤ 2 := by
      simpa [w, s0, s1, cs.wordProd_cons] using cs.length_wordProd_le [0, 1]
    have hmod : cs.length w % 2 = 0 := by simp [w, s0, s1, cs.length_mul_mod_two]
    have hne0 : cs.length w ≠ 0 := mt cs.length_eq_zero_iff.mp hw_ne_one
    omega
  have hred : cs.IsReduced ([0, 1] : List (Fin 2)) := by
    simpa [IsReduced, cs.wordProd_cons, w, s0, s1] using hw_len
  have hvw : cs.RightWeakLE s0 w := by
    rw [cs.simple_rightWeakLE_iff_isLeftDescent, cs.isLeftDescent_iff]
    simpa [w, s0, s1] using hw_len.symm
  have hv_ne_w : s0 ≠ w := fun heq ↦ by
    have := congrArg cs.length heq
    simp [s0, hw_len] at this
  have huw_bruhat : cs.BruhatLE s1 w := by
    have hsub : ([1] : List (Fin 2)).Sublist [0, 1] := List.Sublist.cons 0 (List.Sublist.refl [1])
    simpa [cs.wordProd_cons, w, s0, s1] using cs.bruhatLE_wordProd_of_sublist hred hsub
  have hnot_uw : ¬ cs.RightWeakLE s1 w := fun huw ↦ by
    have hmem : s1 ∈ cs.leftInversions w :=
      cs.rightWeakLE_iff_leftInversions_subset.mp huw (by simp [s1])
    have hnot0 : ¬ cs.IsLeftDescent s1 0 := fun hd ↦ by
      have hlen := cs.isLeftDescent_iff.mp hd
      exact hw_ne_one (by simpa [s1] using hlen)
    rw [show w = cs.simple 0 * s1 from rfl,
      cs.leftInversions_simple_mul_of_not_isLeftDescent hnot0] at hmem
    simp only [s1, cs.leftInversions_simple, Set.image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with h10 | hcomm
    · exact h01 (cs.simple_injective h10.symm)
    · have hsq : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
        rw [sq, ← mul_assoc, hcomm.symm, cs.simple_mul_simple_self]
      have hdvd : orderOf (cs.simple 0 * cs.simple 1) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [cs.orderOf_simple_mul_simple,
        TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)] at hdvd
      omega
  exact ⟨s1, s0, w, inferInstance, hvw, hv_ne_w, huw_bruhat, hnot_uw⟩

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, the left weak order holds strictly between concrete distinct
permutations while failing on a Bruhat-comparable pair, witnessing both non-vacuity and strict
refinement of `CoxeterSystem.BruhatLE` by `CoxeterSystem.LeftWeakLE`. -/
theorem exists_bruhatLE_and_not_leftWeakLE_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ u v w : Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.LeftWeakLE v w ∧ v ≠ w ∧
      cs.BruhatLE u w ∧ ¬ cs.LeftWeakLE u w := by
  let cs := TauCeti.permCoxeterSystem 3
  obtain ⟨u, v, w, hnt, hvw, hne, hbru, hnot⟩ :=
    exists_bruhatLE_and_not_rightWeakLE_permCoxeterSystem
  refine ⟨u⁻¹, v⁻¹, w⁻¹, hnt, ?_, ?_, ?_, ?_⟩
  · simpa [cs] using hvw
  · exact inv_inj.ne.mpr hne
  · exact cs.bruhatLE_inv_iff.mpr hbru
  · simpa [cs] using hnot

end NonVacuity

end CoxeterSystem
