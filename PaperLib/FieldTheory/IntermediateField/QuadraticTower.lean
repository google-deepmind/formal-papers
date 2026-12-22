module

public import PaperLib.FieldTheory.Galois.TranscendentalBaseChange
public import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Quadratic Intermediate Fields and Multi-Quadratic Kummer Towers

This module develops the coordinate linear structure of quadratic intermediate field extensions and
the relative and absolute multi-quadratic Kummer tower degree criteria over fields of characteristic
different from $2$, building on `TauCeti.FieldTheory.IntermediateField.Quadratic` and
`PaperLib.FieldTheory.Galois.TranscendentalBaseChange`:

1. Explicit quadratic intermediate field `IntermediateField.quadIntermediateField`
   ($F[s] = \{u + v s \mid u, v \in F\}$ for $s^2 \in F$), its equality with $F \sqcup K(s)$, its
   `IntermediateField.IsQuadraticTower` bridges, and its canonical $K$-linear equivalence
   `IntermediateField.quadIntermediateFieldLinearEquiv` with $F \times F$ when $s \notin F$.
2. Single-step and iterated square-class descent across $F \sqcup K(s)$ and
   $F \sqcup \bigsqcup_{x \in T} K(s_x)$, in both elementwise and idiomatic `IsSquare` forms.
3. Relative multi-quadratic Kummer degree bounds and exact $2^{|T|}$ characterization over an
   arbitrary (possibly transcendental) intermediate field $F$ via `IntermediateField.extendScalars`,
   corresponding absolute degree formulas over $K$ under `[FiniteDimensional K F]`, and positive and
   negative biquadratic separation witnesses over $\mathbb{Q}$.

## Main declarations

- `IntermediateField.quadIntermediateField`, `IntermediateField.quadIntermediateField_eq_sup`,
  `IntermediateField.quadIntermediateFieldLinearMap`,
  `IntermediateField.quadIntermediateFieldLinearEquiv`
- `IntermediateField.sq_mem_of_mem_sup_adjoin_simple`,
  `IntermediateField.isSquare_or_isSquare_mul_of_isSquare_sup_adjoin_simple`,
  `IntermediateField.sq_mem_of_mem_sup_finset`,
  `IntermediateField.exists_subset_isSquare_mul_prod_of_isSquare_sup_finset`
- `IntermediateField.isQuadraticTower_sup_finset_of_sq_mem`,
  `IntermediateField.finrank_extendScalars_sup_finset_eq_two_pow_iff`,
  `IntermediateField.finrank_sup_finset_eq_mul_two_pow_iff`
- `IntermediateField.exists_finrank_sup_univ_eq_four_rat`,
  `IntermediateField.exists_sq_mem_finrank_sup_univ_ne_eight_rat`
-/

@[expose] public section

namespace IntermediateField

/-! ### Explicit quadratic intermediate field and coordinate isomorphism -/

section QuadIntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Let `L/K` be a field extension, `F` an intermediate field of `L/K`, and `s, u, v ∈ L` with
`s ^ 2 ∈ F`, `u ∈ F`, and `v ∈ F`. Then `(u + v * s)⁻¹` has the form `u' + v' * s` for some
`u' ∈ F` and `v' ∈ F`. -/
theorem exists_inv_eq_add_mul_of_sq_mem {F : IntermediateField K L} {s u v : L}
    (hs : s ^ 2 ∈ F) (hu : u ∈ F) (hv : v ∈ F) :
    ∃ u' ∈ F, ∃ v' ∈ F, (u + v * s)⁻¹ = u' + v' * s := by
  have hmem : (u + v * s)⁻¹ ∈ F ⊔ K⟮s⟯ :=
    inv_mem ((TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mpr ⟨u, v, hu, hv, rfl⟩)
  obtain ⟨u', v', hu', hv', heq⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mp hmem
  exact ⟨u', hu', v', hv', heq⟩

/-- Explicit quadratic intermediate field `{u + v * s | u, v ∈ F}` of `L/K` when `s ^ 2 ∈ F`. -/
def quadIntermediateField (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F) :
    IntermediateField K L where
  carrier := {z : L | ∃ u ∈ F, ∃ v ∈ F, z = u + v * s}
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, F.add_mem hu₁ hu₂, v₁ + v₂, F.add_mem hv₁ hv₂, by ring⟩
  zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    refine ⟨u₁ * u₂ + v₁ * v₂ * s ^ 2,
      F.add_mem (F.mul_mem hu₁ hu₂) (F.mul_mem (F.mul_mem hv₁ hv₂) hs),
      u₁ * v₂ + v₁ * u₂, F.add_mem (F.mul_mem hu₁ hv₂) (F.mul_mem hv₁ hu₂), by ring⟩
  one_mem' := ⟨1, F.one_mem, 0, F.zero_mem, by ring⟩
  algebraMap_mem' c := ⟨algebraMap K L c, F.algebraMap_mem c, 0, F.zero_mem, by ring⟩
  inv_mem' := by rintro _ ⟨u, hu, v, hv, rfl⟩; exact exists_inv_eq_add_mul_of_sq_mem hs hu hv

/-- Carrier description for `IntermediateField.quadIntermediateField`. -/
theorem quadIntermediateField_def (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F) :
    (quadIntermediateField F hs : Set L) = {z : L | ∃ u ∈ F, ∃ v ∈ F, z = u + v * s} := rfl

/-- Membership characterization for `IntermediateField.quadIntermediateField`. -/
@[simp, grind =]
theorem mem_quadIntermediateField_iff (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F) {z : L} :
    z ∈ quadIntermediateField F hs ↔ ∃ u ∈ F, ∃ v ∈ F, z = u + v * s := Iff.rfl

/-- When `s ^ 2 ∈ F`, `IntermediateField.quadIntermediateField F hs` coincides with `F ⊔ K⟮s⟯`. -/
theorem quadIntermediateField_eq_sup (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F) :
    quadIntermediateField F hs = (F ⊔ K⟮s⟯ : IntermediateField K L) := by
  ext z
  rw [mem_quadIntermediateField_iff, TauCeti.IntermediateField.mem_sup_adjoin_sq hs]
  exact ⟨fun ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, v, hu, hv, hz⟩,
    fun ⟨u, v, hu, hv, hz⟩ ↦ ⟨u, hu, v, hv, hz⟩⟩

/-- When `s ^ 2 ∈ F`, `F ⊔ K⟮s⟯` is a quadratic tower over `F`. -/
theorem isQuadraticTower_sup_adjoin_simple_of_sq_mem {F : IntermediateField K L} {s : L}
    (hs : s ^ 2 ∈ F) : IsQuadraticTower F (F ⊔ K⟮s⟯) :=
  .step s hs .refl

/-- When `s ^ 2 ∈ F`, `IntermediateField.quadIntermediateField F hs` is a quadratic tower over
`F`. -/
theorem isQuadraticTower_quadIntermediateField (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) : IsQuadraticTower F (quadIntermediateField F hs) :=
  quadIntermediateField_eq_sup F hs ▸ isQuadraticTower_sup_adjoin_simple_of_sq_mem hs

/-- Canonical `K`-linear map `F × F →ₗ[K] ↥(F ⊔ K⟮s⟯)` sending `(u, v) ↦ u + v * s` when
`s ^ 2 ∈ F`. -/
def quadIntermediateFieldLinearMap (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F) :
    (F × F) →ₗ[K] ↥(F ⊔ K⟮s⟯ : IntermediateField K L) where
  toFun p := ⟨p.1.val + p.2.val * s,
    (TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mpr ⟨p.1.val, p.2.val, p.1.property,
        p.2.property, rfl⟩⟩
  map_add' p q := by ext; simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add]; ring
  map_smul' c p := by
    ext
    simp only [RingHom.id_apply, Algebra.smul_def, Prod.algebraMap_apply, Prod.fst_mul,
      MulMemClass.coe_mul, SubalgebraClass.coe_algebraMap, Prod.snd_mul]
    ring

/-- Pointwise definition of `IntermediateField.quadIntermediateFieldLinearMap`. -/
theorem quadIntermediateFieldLinearMap_def (F : IntermediateField K L) {s : L} (hs : s ^ 2 ∈ F)
    (p : F × F) :
    quadIntermediateFieldLinearMap F hs p =
      ⟨p.1.val + p.2.val * s,
        (TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mpr ⟨p.1.val, p.2.val, p.1.property,
            p.2.property, rfl⟩⟩ :=
  rfl

/-- Underlying coercion formula for `IntermediateField.quadIntermediateFieldLinearMap`. -/
@[simp, grind =]
theorem coe_quadIntermediateFieldLinearMap_apply (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) (p : F × F) :
    (quadIntermediateFieldLinearMap F hs p : L) = p.1.val + p.2.val * s := rfl

/-- The `K`-linear map `IntermediateField.quadIntermediateFieldLinearMap` is surjective. -/
theorem surjective_quadIntermediateFieldLinearMap (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) : Function.Surjective (quadIntermediateFieldLinearMap F hs) := by
  rintro ⟨z, hz⟩
  obtain ⟨u, v, hu, hv, rfl⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mp hz
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

/-- When `s ^ 2 ∈ F` and `s ∉ F`, `IntermediateField.quadIntermediateFieldLinearMap` upgrades to a
canonical `K`-linear equivalence `(F × F) ≃ₗ[K] ↥(F ⊔ K⟮s⟯)`. -/
noncomputable def quadIntermediateFieldLinearEquiv (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) (hnot : s ∉ F) :
    (F × F) ≃ₗ[K] ↥(F ⊔ K⟮s⟯ : IntermediateField K L) :=
  LinearEquiv.ofBijective (quadIntermediateFieldLinearMap F hs)
    ⟨fun p q hpq ↦ by
      have heq : p.1.val + p.2.val * s = q.1.val + q.2.val * s := congrArg Subtype.val hpq
      have hsub : (p.2.val - q.2.val) * s = q.1.val - p.1.val := by linear_combination heq
      have hv_eq : p.2.val - q.2.val = 0 := by
        by_contra hne
        have hs_eq : s = (q.1.val - p.1.val) * (p.2.val - q.2.val)⁻¹ := by
          rw [← hsub, mul_comm _ s, mul_inv_cancel_right₀ hne]
        exact hnot (hs_eq ▸ F.mul_mem (F.sub_mem q.1.property p.1.property) (F.inv_mem
            (F.sub_mem p.2.property q.2.property)))
      have hp2 : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp hv_eq)
      have hp1 : p.1 = q.1 := Subtype.ext <| by
        rw [hv_eq, zero_mul] at hsub; exact (sub_eq_zero.mp hsub.symm).symm
      exact Prod.ext hp1 hp2,
     surjective_quadIntermediateFieldLinearMap F hs⟩

/-- Underlying linear map of `IntermediateField.quadIntermediateFieldLinearEquiv`. -/
theorem quadIntermediateFieldLinearEquiv_def (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) (hnot : s ∉ F) :
    (quadIntermediateFieldLinearEquiv F hs hnot).toLinearMap =
      quadIntermediateFieldLinearMap F hs := rfl

/-- Underlying coercion formula for `IntermediateField.quadIntermediateFieldLinearEquiv`. -/
@[simp, grind =]
theorem coe_quadIntermediateFieldLinearEquiv_apply (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) (hnot : s ∉ F) (p : F × F) :
    (quadIntermediateFieldLinearEquiv F hs hnot p : L) = p.1.val + p.2.val * s := rfl

/-- Inverse evaluation of `IntermediateField.quadIntermediateFieldLinearEquiv` on `u + v * s` with
`u, v : F`. -/
@[simp, grind =]
theorem quadIntermediateFieldLinearEquiv_symm_mk_add_mul (F : IntermediateField K L) {s : L}
    (hs : s ^ 2 ∈ F) (hnot : s ∉ F) (u v : F)
    (hmem : (u : L) + (v : L) * s ∈ (F ⊔ K⟮s⟯ : IntermediateField K L)) :
    (quadIntermediateFieldLinearEquiv F hs hnot).symm ⟨(u : L) + (v : L) * s, hmem⟩ = (u, v) :=
  (quadIntermediateFieldLinearEquiv F hs hnot).symm_apply_eq.mpr (Subtype.ext rfl)

/-- If `s ∈ F`, adjoining `s` leaves `F` unchanged: `F ⊔ K⟮s⟯ = F`. -/
theorem sup_adjoin_simple_eq_left_of_mem {F : IntermediateField K L} {s : L} (hs : s ∈ F) :
    (F ⊔ K⟮s⟯ : IntermediateField K L) = F :=
  sup_eq_left.mpr (adjoin_simple_le_iff.mpr hs)

end QuadIntermediateField

/-! ### Single-step and iterated square-class descent -/

section SquareDescent

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Square descent in a single quadratic extension: if `(2 : L) ≠ 0`, `s ^ 2 ∈ F`, `a ∈ F`, and
`a = z * z` for some `z ∈ F ⊔ K⟮s⟯`, then either `a = w * w` for some `w ∈ F` or
`a * s ^ 2 = w * w` for some `w ∈ F`. -/
theorem sq_mem_of_mem_sup_adjoin_simple (h2 : (2 : L) ≠ 0) {F : IntermediateField K L}
    {s a : L} (hs : s ^ 2 ∈ F) (ha : a ∈ F)
    (hsq : ∃ z ∈ (F ⊔ K⟮s⟯ : IntermediateField K L), a = z * z) :
    (∃ w ∈ F, a = w * w) ∨ (∃ w ∈ F, a * s ^ 2 = w * w) := by
  obtain ⟨z, hz, hza⟩ := hsq
  by_cases hsF : s ∈ F
  · rw [sup_adjoin_simple_eq_left_of_mem hsF] at hz
    exact Or.inl ⟨z, hz, hza⟩
  · have : NeZero (2 : L) := ⟨h2⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq hs).mp hz
    have huv : u * v = 0 :=
      (TauCeti.add_mul_sq_mem_iff_mul_eq_zero hs hsF hu hv).mp (by rwa [sq, ← hza])
    rcases mul_eq_zero.mp huv with rfl | rfl
    · exact Or.inr ⟨v * s ^ 2, F.mul_mem hv hs, by rw [hza]; ring⟩
    · exact Or.inl ⟨u, hu, by simpa using hza⟩

/-- Idiomatic `IsSquare` square descent in a single quadratic extension: if `(2 : L) ≠ 0`,
`s ^ 2 ∈ F`, and `a : F` becomes a square in `↥(F ⊔ K⟮s⟯)`, then either `IsSquare a` or
`IsSquare (a * ⟨s ^ 2, hs⟩)` in `↥F`. -/
theorem isSquare_or_isSquare_mul_of_isSquare_sup_adjoin_simple (h2 : (2 : L) ≠ 0)
    {F : IntermediateField K L} {s : L} (hs : s ^ 2 ∈ F) {a : F}
    (hsq : IsSquare (inclusion (le_sup_left : F ≤ F ⊔ K⟮s⟯) a)) :
    IsSquare a ∨ IsSquare (a * ⟨s ^ 2, hs⟩) := by
  obtain ⟨z, hz⟩ := hsq
  rcases sq_mem_of_mem_sup_adjoin_simple h2 hs a.property
      ⟨z.val, z.property, congrArg Subtype.val hz⟩ with ⟨w, hw, hwa⟩ | ⟨w, hw, hwa⟩
  · exact Or.inl ⟨⟨w, hw⟩, Subtype.ext hwa⟩
  · exact Or.inr ⟨⟨w, hw⟩, Subtype.ext hwa⟩

private lemma sup_insert_adjoin_simple_eq {ι : Type*} [DecidableEq ι] (F : IntermediateField K L)
    (s : ι → L) (x₀ : ι) (T₀ : Finset ι) :
    (F ⊔ (insert x₀ T₀).sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) =
      (F ⊔ T₀.sup (fun x ↦ K⟮s x⟯)) ⊔ K⟮s x₀⟯ := by
  rw [Finset.sup_insert, sup_comm K⟮s x₀⟯, ← sup_assoc]

/-- Iterated square descent through a multi-quadratic tower: if `(2 : L) ≠ 0`, `F` is an
intermediate field of `L/K`, `T` is a finite index set, `s : ι → L` satisfies `(s x) ^ 2 ∈ F` for
all `x ∈ T`, and `a ∈ F` is a square in `F ⊔ T.sup (fun x ↦ K⟮s x⟯)`, then there exists a subset
`S ⊆ T` such that `a * ∏ x ∈ S, (s x) ^ 2` is a square in `F`. -/
theorem sq_mem_of_mem_sup_finset {ι : Type*} (h2 : (2 : L) ≠ 0) {F : IntermediateField K L}
    {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) {a : L} (ha : a ∈ F)
    (hsq : ∃ z ∈ (F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L), a = z * z) :
    ∃ S ⊆ T, ∃ w ∈ F, a * (∏ x ∈ S, (s x) ^ 2) = w * w := by
  classical
  induction T using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq] at hsq
    obtain ⟨w, hw, hwa⟩ := hsq
    exact ⟨∅, Finset.empty_subset _, w, hw, by simpa using hwa⟩
  | @insert x₀ T₀ hx₀ ih =>
    have hs₀ : (s x₀) ^ 2 ∈ F := hs x₀ (Finset.mem_insert_self x₀ T₀)
    have hsT₀ : ∀ x ∈ T₀, (s x) ^ 2 ∈ F := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    rw [sup_insert_adjoin_simple_eq F s x₀ T₀] at hsq
    rcases sq_mem_of_mem_sup_adjoin_simple h2 ((le_sup_left : F ≤ _) hs₀)
        ((le_sup_left : F ≤ _) ha) hsq with h1 | h2'
    · obtain ⟨S, hST₀, w, hw, hwa⟩ := ih hsT₀ ha h1
      exact ⟨S, hST₀.trans (Finset.subset_insert x₀ T₀), w, hw, hwa⟩
    · obtain ⟨S, hST₀, w, hw, hwa⟩ := ih hsT₀ (F.mul_mem ha hs₀) h2'
      refine ⟨insert x₀ S, Finset.insert_subset_insert x₀ hST₀, w, hw, ?_⟩
      rw [Finset.prod_insert (fun hxS ↦ hx₀ (hST₀ hxS)), ← mul_assoc, hwa]

/-- Idiomatic `IsSquare` iterated square descent through a multi-quadratic tower: if `(2 : L) ≠ 0`,
`(s x) ^ 2 ∈ F` for all `x ∈ T`, and `a : F` becomes a square in `↥(F ⊔ T.sup fun x ↦ K⟮s x⟯)`,
then there exists `S ⊆ T` such that `a * ⟨∏ x ∈ S, (s x) ^ 2, ...⟩` is a square in `↥F`. -/
theorem exists_subset_isSquare_mul_prod_of_isSquare_sup_finset {ι : Type*} (h2 : (2 : L) ≠ 0)
    {F : IntermediateField K L} {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F)
    {a : F} (hsq : IsSquare (inclusion (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯) a)) :
    ∃ (S : Finset ι) (hST : S ⊆ T),
      IsSquare (a * ⟨∏ x ∈ S, (s x) ^ 2, prod_mem fun x hx ↦ hs x (hST hx)⟩) := by
  obtain ⟨z, hz⟩ := hsq
  obtain ⟨S, hST, w, hw, hwa⟩ := sq_mem_of_mem_sup_finset h2 hs a.property
    ⟨z.val, z.property, congrArg Subtype.val hz⟩
  exact ⟨S, hST, ⟨w, hw⟩, Subtype.ext hwa⟩

end SquareDescent

/-! ### Multi-quadratic Kummer tower degree criterion (absolute and relative) -/

section KummerTower

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For any intermediate field `F` of `L/K` and finite set `T` with `(s x) ^ 2 ∈ F` for all
`x ∈ T`, the compositum `F ⊔ T.sup (fun x ↦ K⟮s x⟯)` is a quadratic tower over `F`. -/
theorem isQuadraticTower_sup_finset_of_sq_mem {ι : Type*} (F : IntermediateField K L)
    {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) :
    IsQuadraticTower F (F ⊔ T.sup (fun x ↦ K⟮s x⟯)) := by
  have heq : (F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) =
      F ⊔ T.sup (fun x ↦ F ⊔ K⟮s x⟯) := by
    refine le_antisymm
      (sup_le le_sup_left (le_sup_of_le_right (Finset.sup_mono_fun fun _ _ ↦ le_sup_right)))
      (sup_le le_sup_left (Finset.sup_le fun x hx ↦
        sup_le le_sup_left (le_sup_of_le_right (Finset.le_sup (f := fun y ↦ K⟮s y⟯) hx))))
  rw [heq]
  exact IsQuadraticTower.sup_finsetSup T F
    fun x hx ↦ isQuadraticTower_sup_adjoin_simple_of_sq_mem (hs x hx)

/-- If `F` is finite-dimensional over `K` and `s ^ 2 ∈ F`, then `F ⊔ K⟮s⟯` is finite-dimensional
over `K`. -/
theorem finiteDimensional_sup_adjoin_simple_of_sq_mem (F : IntermediateField K L)
    [FiniteDimensional K F] {s : L} (hs : s ^ 2 ∈ F) :
    FiniteDimensional K ↥(F ⊔ K⟮s⟯ : IntermediateField K L) :=
  Module.Finite.of_surjective (quadIntermediateFieldLinearMap F hs)
    (surjective_quadIntermediateFieldLinearMap F hs)

/-- For any intermediate field `F` of `L/K` and `s : L` with `s ^ 2 ∈ F`,
`Module.finrank K ↥(F ⊔ K⟮s⟯) ≤ Module.finrank K F * 2`. -/
theorem finrank_sup_adjoin_simple_le_of_sq_mem (F : IntermediateField K L)
    {s : L} (hs : s ^ 2 ∈ F) :
    Module.finrank K ↥(F ⊔ K⟮s⟯ : IntermediateField K L) ≤ Module.finrank K F * 2 := by
  by_cases hmem : s ∈ F
  · rw [sup_adjoin_simple_eq_left_of_mem hmem]; omega
  · rw [F.finrank_sup_adjoin_simple_eq_mul_two hs hmem]

/-- For any finite-dimensional intermediate field `F` of `L/K` and finite set `T` with
`(s x) ^ 2 ∈ F` for all `x ∈ T`, the compositum `F ⊔ T.sup (fun x ↦ K⟮s x⟯)` is
finite-dimensional over `K`. -/
theorem finiteDimensional_sup_finset_of_sq_mem {ι : Type*} (F : IntermediateField K L)
    [FiniteDimensional K F] {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) :
    FiniteDimensional K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq]; infer_instance
  | @insert x₀ T₀ hx₀ ih =>
    have : FiniteDimensional K ↥(F ⊔ T₀.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) :=
      ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    rw [sup_insert_adjoin_simple_eq F s x₀ T₀]
    exact finiteDimensional_sup_adjoin_simple_of_sq_mem _
      ((le_sup_left : F ≤ _) (hs x₀ (Finset.mem_insert_self x₀ T₀)))

/-- Upper bound `Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯)) ≤ Module.finrank K F * 2 ^ T.card`
for any intermediate field `F` of `L/K` when `(s x) ^ 2 ∈ F` for all `x ∈ T`. -/
theorem finrank_sup_finset_le_of_sq_mem {ι : Type*} (F : IntermediateField K L)
    {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) :
    Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) ≤
      Module.finrank K F * 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, pow_zero, mul_one]
  | @insert x₀ T₀ hx₀ ih =>
    have hsT₀ : ∀ x ∈ T₀, (s x) ^ 2 ∈ F := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    rw [sup_insert_adjoin_simple_eq F s x₀ T₀, Finset.card_insert_of_notMem hx₀, pow_succ,
      ← mul_assoc]
    exact (finrank_sup_adjoin_simple_le_of_sq_mem _
      ((le_sup_left : F ≤ _) (hs x₀ (Finset.mem_insert_self x₀ T₀)))).trans
      (Nat.mul_le_mul_right 2 (ih hsT₀))

/-- If `(2 : L) ≠ 0`, `(s x) ^ 2 ∈ F` for all `x ∈ T`, and every nonempty subset `S ⊆ T` has
non-square product `∏ x ∈ S, (s x) ^ 2` in `F`, then
`Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯)) = Module.finrank K F * 2 ^ T.card`. -/
theorem finrank_sup_finset_eq_mul_two_pow_of_forall_nonempty_not_sq {ι : Type*}
    (h2 : (2 : L) ≠ 0) (F : IntermediateField K L)
    {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F)
    (hnot_sq : ∀ S ⊆ T, S.Nonempty → ¬ ∃ w ∈ F, (∏ x ∈ S, (s x) ^ 2) = w * w) :
    Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) =
      Module.finrank K F * 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, pow_zero, mul_one]
  | @insert x₀ T₀ hx₀ ih =>
    have hs₀ : (s x₀) ^ 2 ∈ F := hs x₀ (Finset.mem_insert_self x₀ T₀)
    have hsT₀ : ∀ x ∈ T₀, (s x) ^ 2 ∈ F := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    have hnotMem : s x₀ ∉ (F ⊔ T₀.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) := by
      intro hmem
      obtain ⟨S₀, hS₀, w, hw, hwa⟩ := sq_mem_of_mem_sup_finset h2 hsT₀ hs₀ ⟨s x₀, hmem, sq (s x₀)⟩
      rw [← Finset.prod_insert (f := fun x ↦ (s x) ^ 2) (fun hxS₀ ↦ hx₀ (hS₀ hxS₀))] at hwa
      exact hnot_sq (insert x₀ S₀) (Finset.insert_subset_insert x₀ hS₀)
        (Finset.insert_nonempty x₀ S₀) ⟨w, hw, hwa⟩
    rw [sup_insert_adjoin_simple_eq F s x₀ T₀,
      IntermediateField.finrank_sup_adjoin_simple_eq_mul_two _ ((le_sup_left : F ≤ _) hs₀) hnotMem,
      ih hsT₀ (fun S hS hne ↦ hnot_sq S (hS.trans (Finset.subset_insert x₀ T₀)) hne),
      Finset.card_insert_of_notMem hx₀, pow_succ, mul_assoc]

/-- Absolute multi-quadratic Kummer tower degree criterion: let `F` be a finite-dimensional
intermediate field of `L/K` (`(2 : L) ≠ 0`), `T` a finite index set, and `s : ι → L` a family of
nonzero elements with `(s x) ^ 2 ∈ F` for all `x ∈ T`. Then
`Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯)) = Module.finrank K F * 2 ^ T.card` if and only if
for every nonempty subset `S ⊆ T`, `∏ x ∈ S, (s x) ^ 2` is not a square in `F`. -/
theorem finrank_sup_finset_eq_mul_two_pow_iff {ι : Type*}
    (h2 : (2 : L) ≠ 0) (F : IntermediateField K L) [FiniteDimensional K F]
    {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) (hs0 : ∀ x ∈ T, s x ≠ 0) :
    Module.finrank K ↥(F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) =
      Module.finrank K F * 2 ^ T.card ↔
      ∀ S ⊆ T, S.Nonempty → ¬ ∃ w ∈ F, (∏ x ∈ S, (s x) ^ 2) = w * w := by
  classical
  refine ⟨fun hfin S hST ⟨x₀, hx₀S⟩ ⟨w, hw, hwa⟩ ↦ ?_,
    finrank_sup_finset_eq_mul_two_pow_of_forall_nonempty_not_sq h2 F hs⟩
  have hx₀T : x₀ ∈ T := hST hx₀S
  set T' := T.erase x₀
  set F' : IntermediateField K L := F ⊔ T'.sup (fun x ↦ K⟮s x⟯)
  set P := ∏ x ∈ S.erase x₀, s x
  have hP_mem : P ∈ F' := prod_mem fun x hx ↦ (le_sup_right : _ ≤ F')
    (Finset.le_sup (f := fun y ↦ K⟮s y⟯) (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hx).1, hST (Finset.mem_of_mem_erase hx)⟩)
      (mem_adjoin_simple_self K (s x)))
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx ↦
    hs0 x (hST (Finset.mem_of_mem_erase hx))
  have hsq_eq : (s x₀ * P) ^ 2 = w ^ 2 := by
    rw [mul_pow, ← Finset.prod_pow _ 2 _, Finset.mul_prod_erase S (fun x ↦ (s x) ^ 2) hx₀S, hwa,
      sq]
  have hsx₀_mem : s x₀ ∈ F' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | heq
    · have hsx₀ : s x₀ = w * P⁻¹ := by rw [← heq, mul_inv_cancel_right₀ hP_ne]
      exact hsx₀ ▸ F'.mul_mem ((le_sup_left : F ≤ F') hw) (F'.inv_mem hP_mem)
    · have hsx₀ : s x₀ = -w * P⁻¹ := by rw [← heq, mul_inv_cancel_right₀ hP_ne]
      exact hsx₀ ▸ F'.mul_mem (F'.neg_mem ((le_sup_left : F ≤ F') hw)) (F'.inv_mem hP_mem)
  have hsup_eq : (F ⊔ T.sup (fun x ↦ K⟮s x⟯) : IntermediateField K L) = F' := by
    conv_lhs => rw [← Finset.insert_erase hx₀T, sup_insert_adjoin_simple_eq F s x₀ T']
    exact sup_adjoin_simple_eq_left_of_mem hsx₀_mem
  have hle : Module.finrank K F' ≤ Module.finrank K F * 2 ^ T'.card :=
    finrank_sup_finset_le_of_sq_mem F fun x hx ↦ hs x (Finset.mem_of_mem_erase hx)
  rw [← hsup_eq, hfin] at hle
  have hcard : T'.card + 1 = T.card := Finset.card_erase_add_one hx₀T
  exact (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) Module.finrank_pos).not_ge hle

private lemma mem_bot_intermediateField_iff {F : IntermediateField K L} {z : L} :
    z ∈ (⊥ : IntermediateField F L) ↔ z ∈ F :=
  ⟨fun h ↦ by obtain ⟨c, rfl⟩ :=
      mem_bot.mp h; exact c.property, fun hz ↦ mem_bot.mpr ⟨⟨z, hz⟩, rfl⟩⟩

private lemma extendScalars_sup_finset_eq {ι : Type*} (F : IntermediateField K L)
    (s : ι → L) (T : Finset ι) :
    extendScalars (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯) =
      (⊥ : IntermediateField F L) ⊔ T.sup fun x ↦ F⟮s x⟯ := by
  refine le_antisymm ?_
    (sup_le bot_le (Finset.sup_le fun x hx ↦ adjoin_simple_le_iff.mpr
      ((le_sup_of_le_right (a := F) (Finset.le_sup (f := fun y ↦ K⟮s y⟯) hx))
        (mem_adjoin_simple_self K _))))
  change F ⊔ T.sup (fun x ↦ K⟮s x⟯) ≤
    ((⊥ : IntermediateField F L) ⊔ T.sup fun x ↦ F⟮s x⟯).restrictScalars K
  exact sup_le (fun z hz ↦ le_sup_left (a := (⊥ : IntermediateField F L))
      (mem_bot_intermediateField_iff.mpr hz))
    (Finset.sup_le fun x hx ↦ adjoin_simple_le_iff.mpr
      ((le_sup_of_le_right (a := (⊥ : IntermediateField F L))
        (Finset.le_sup (f := fun y ↦ F⟮s y⟯) hx)) (mem_adjoin_simple_self F _)))

/-- Relative finite-dimensionality over an arbitrary (possibly transcendental) intermediate field
`F`: if `(s x) ^ 2 ∈ F` for all `x ∈ T`, then `extendScalars le_sup_left` for
`F ≤ F ⊔ T.sup (fun x ↦ K⟮s x⟯)` is finite-dimensional over `F`. -/
theorem finiteDimensional_extendScalars_sup_finset_of_sq_mem {ι : Type*}
    (F : IntermediateField K L) {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) :
    FiniteDimensional F ↥(extendScalars (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯)) := by
  rw [extendScalars_sup_finset_eq]
  exact finiteDimensional_sup_finset_of_sq_mem (⊥ : IntermediateField F L)
    fun x hx ↦ mem_bot_intermediateField_iff.mpr (hs x hx)

/-- Relative degree upper bound over an arbitrary intermediate field `F`: if `(s x) ^ 2 ∈ F` for
all `x ∈ T`, then `[F ⊔ T.sup (fun x ↦ K⟮s x⟯) : F] ≤ 2 ^ T.card`. -/
theorem finrank_extendScalars_sup_finset_le_of_sq_mem {ι : Type*}
    (F : IntermediateField K L) {s : ι → L} {T : Finset ι} (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) :
    Module.finrank F ↥(extendScalars (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯)) ≤
      2 ^ T.card := by
  rw [extendScalars_sup_finset_eq]
  have hle := finrank_sup_finset_le_of_sq_mem (⊥ : IntermediateField F L)
    (s := s) (T := T) fun x hx ↦ mem_bot_intermediateField_iff.mpr (hs x hx)
  rwa [IntermediateField.finrank_bot, one_mul] at hle

/-- Relative Kummer degree formula over an arbitrary intermediate field `F`: if `(2 : L) ≠ 0`,
`(s x) ^ 2 ∈ F` for all `x ∈ T`, and every nonempty subset `S ⊆ T` has non-square product
`∏ x ∈ S, (s x) ^ 2` in `F`, then `[F ⊔ T.sup (fun x ↦ K⟮s x⟯) : F] = 2 ^ T.card`. -/
theorem finrank_extendScalars_sup_finset_eq_two_pow_of_not_sq {ι : Type*}
    (h2 : (2 : L) ≠ 0) (F : IntermediateField K L) {s : ι → L} {T : Finset ι}
    (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F)
    (hnot_sq : ∀ S ⊆ T, S.Nonempty → ¬ ∃ w ∈ F, (∏ x ∈ S, (s x) ^ 2) = w * w) :
    Module.finrank F ↥(extendScalars (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯)) =
      2 ^ T.card := by
  rw [extendScalars_sup_finset_eq]
  have heq := finrank_sup_finset_eq_mul_two_pow_of_forall_nonempty_not_sq h2
    (⊥ : IntermediateField F L) (s := s) (T := T)
    (fun x hx ↦ mem_bot_intermediateField_iff.mpr (hs x hx))
    (fun S hST hSne ⟨w, hw, hwa⟩ ↦ hnot_sq S hST hSne ⟨w, mem_bot_intermediateField_iff.mp hw, hwa⟩)
  rwa [IntermediateField.finrank_bot, one_mul] at heq

/-- Relative multi-quadratic Kummer tower degree criterion over an arbitrary (possibly
transcendental) intermediate field `F`: when `(2 : L) ≠ 0`, `(s x) ^ 2 ∈ F`, and `s x ≠ 0` for all
`x ∈ T`, `[F ⊔ T.sup (fun x ↦ K⟮s x⟯) : F] = 2 ^ T.card` if and only if for every nonempty subset
`S ⊆ T`, `∏ x ∈ S, (s x) ^ 2` is not a square in `F`. -/
theorem finrank_extendScalars_sup_finset_eq_two_pow_iff {ι : Type*}
    (h2 : (2 : L) ≠ 0) (F : IntermediateField K L) {s : ι → L} {T : Finset ι}
    (hs : ∀ x ∈ T, (s x) ^ 2 ∈ F) (hs0 : ∀ x ∈ T, s x ≠ 0) :
    Module.finrank F ↥(extendScalars (le_sup_left : F ≤ F ⊔ T.sup fun x ↦ K⟮s x⟯)) =
      2 ^ T.card ↔
      ∀ S ⊆ T, S.Nonempty → ¬ ∃ w ∈ F, (∏ x ∈ S, (s x) ^ 2) = w * w := by
  have hbot : Module.finrank F ↥(⊥ : IntermediateField F L) = 1 := IntermediateField.finrank_bot
  rw [extendScalars_sup_finset_eq, ← one_mul (2 ^ T.card), ← hbot,
    finrank_sup_finset_eq_mul_two_pow_iff h2 (⊥ : IntermediateField F L)
      (fun x hx ↦ mem_bot_intermediateField_iff.mpr (hs x hx)) hs0]
  simp only [mem_bot_intermediateField_iff]

end KummerTower

/-! ### Biquadratic Kummer separation witnesses over `ℚ` -/

section BiquadraticWitnesses

private lemma not_exists_mem_bot_sq_eq_of_not_isSquare_int {n : ℤ} (hn : ¬ IsSquare n) :
    ¬ ∃ w ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)),
        ((n : AlgebraicClosure ℚ)) = w * w := by
  rintro ⟨w, hw, hwn⟩
  obtain ⟨q, rfl⟩ := mem_bot.mp hw
  have hq : ((n : ℤ) : ℚ) = q * q :=
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using hwn)
  exact hn (Rat.isSquare_intCast_iff.mp ⟨q, hq⟩)

private lemma not_isSquare_two_int : ¬ IsSquare (2 : ℤ) := fun ⟨k, hk⟩ ↦
  (by decide : ∀ z : ZMod 5, z * z ≠ 2) (k : ZMod 5)
    (by simpa using (congrArg (Int.cast : ℤ → ZMod 5) hk).symm)

private lemma not_isSquare_three_int : ¬ IsSquare (3 : ℤ) := fun ⟨k, hk⟩ ↦
  (by decide : ∀ z : ZMod 5, z * z ≠ 3) (k : ZMod 5)
    (by simpa using (congrArg (Int.cast : ℤ → ZMod 5) hk).symm)

private lemma not_isSquare_six_int : ¬ IsSquare (6 : ℤ) := fun ⟨k, hk⟩ ↦
  (by decide : ∀ z : ZMod 7, z * z ≠ 6) (k : ZMod 7)
    (by simpa using (congrArg (Int.cast : ℤ → ZMod 7) hk).symm)

/-- Positive biquadratic Kummer witness over `ℚ`: there exist `r₂, r₃ : AlgebraicClosure ℚ` with
`r₂ ^ 2 = 2` and `r₃ ^ 2 = 3` whose two-generator compositum over `⊥` achieves maximal Kummer
degree `1 * 2 ^ 2 = 4`. -/
theorem exists_finrank_sup_univ_eq_four_rat :
    ∃ r₂ r₃ : AlgebraicClosure ℚ, r₂ ^ 2 = 2 ∧ r₃ ^ 2 = 3 ∧
      Module.finrank ℚ
        ↥((⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ⊔
          Finset.univ.sup fun i : Fin 2 ↦ ℚ⟮![r₂, r₃] i⟯) = 4 := by
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  obtain ⟨r₃, hr₃⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) two_pos
  refine ⟨r₂, r₃, hr₂, hr₃, ?_⟩
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (![r₂, r₃] i) ^ 2 ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro i _; fin_cases i <;> simp [hr₂, hr₃]
  have hnot_sq : ∀ S ⊆ (Finset.univ : Finset (Fin 2)), S.Nonempty →
      ¬ ∃ w ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)),
          (∏ i ∈ S, (![r₂, r₃] i) ^ 2) = w * w := by
    intro S _ hSne
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_pair (by decide)]
      simpa [hr₂, hr₃, show (2 : AlgebraicClosure ℚ) * 3 = ((6 : ℤ) : AlgebraicClosure ℚ) by
        norm_num] using not_exists_mem_bot_sq_eq_of_not_isSquare_int not_isSquare_six_int
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_singleton]
      simpa [hr₂] using not_exists_mem_bot_sq_eq_of_not_isSquare_int not_isSquare_two_int
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_singleton]
      simpa [hr₃] using not_exists_mem_bot_sq_eq_of_not_isSquare_int not_isSquare_three_int
    · obtain ⟨i, hi⟩ := hSne; fin_cases i <;> contradiction
  have hfin := finrank_sup_finset_eq_mul_two_pow_of_forall_nonempty_not_sq
    (two_ne_zero : (2 : AlgebraicClosure ℚ) ≠ 0)
    (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) hs hnot_sq
  simpa [IntermediateField.finrank_bot] using hfin

/-- Negative Kummer separation witness over `ℚ`: there exist `r₂, r₃ : AlgebraicClosure ℚ` with
`r₂ ^ 2 = 2` and `r₃ ^ 2 = 3` such that every entry of `![r₂, r₃, r₂ * r₃]` is nonzero with square
in `⊥`, yet the three-generator compositum over `⊥` has degree different from `2 ^ 3 = 8` because
the full product `2 * 3 * 6 = 6 ^ 2` is a square in `ℚ`. -/
theorem exists_sq_mem_finrank_sup_univ_ne_eight_rat :
    ∃ r₂ r₃ : AlgebraicClosure ℚ, r₂ ^ 2 = 2 ∧ r₃ ^ 2 = 3 ∧
      (∀ i : Fin 3, (![r₂, r₃, r₂ * r₃] i) ^ 2 ∈
        (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) ∧
      (∀ i : Fin 3, ![r₂, r₃, r₂ * r₃] i ≠ 0) ∧
      Module.finrank ℚ
        ↥((⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ⊔
          Finset.univ.sup fun i : Fin 3 ↦ ℚ⟮![r₂, r₃, r₂ * r₃] i⟯) ≠ 8 := by
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  obtain ⟨r₃, hr₃⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) two_pos
  have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ by norm_num [h0] at hr₂
  have hr₃_ne : r₃ ≠ 0 := fun h0 ↦ by norm_num [h0] at hr₃
  have hs : ∀ i : Fin 3, (![r₂, r₃, r₂ * r₃] i) ^ 2 ∈
      (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro i; fin_cases i
    · simp [hr₂]
    · simp [hr₃]
    · have hr6 : (r₂ * r₃) ^ 2 = 6 := by rw [mul_pow, hr₂, hr₃]; norm_num
      simp [hr6]
  have hs0 : ∀ i : Fin 3, ![r₂, r₃, r₂ * r₃] i ≠ 0 := by
    intro i; fin_cases i
    · exact hr₂_ne
    · exact hr₃_ne
    · exact mul_ne_zero hr₂_ne hr₃_ne
  refine ⟨r₂, r₃, hr₂, hr₃, hs, hs0, fun h8 ↦ ?_⟩
  have hiff := (finrank_sup_finset_eq_mul_two_pow_iff
    (two_ne_zero : (2 : AlgebraicClosure ℚ) ≠ 0)
    (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
    (T := Finset.univ) (fun i _ ↦ hs i) (fun i _ ↦ hs0 i)).mp
    (by simpa [IntermediateField.finrank_bot] using h8)
  refine hiff Finset.univ (Finset.Subset.refl _) Finset.univ_nonempty
    ⟨6, ofNat_mem _ 6, ?_⟩
  rw [Fin.prod_univ_three]
  change r₂ ^ 2 * r₃ ^ 2 * (r₂ * r₃) ^ 2 = 6 * 6
  rw [mul_pow, hr₂, hr₃]
  norm_num

end BiquadraticWitnesses

end IntermediateField
