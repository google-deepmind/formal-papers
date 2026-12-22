module

public import PaperLib.Order.ModularLattice.LinearMorphism.Defs

/-!
# Modular Projections, Interval Extensions, and Splittings

This module develops modular projections onto complemented elements of bounded modular lattices,
interval restriction and corestriction constructors for `PaperLib.Order.LinearMorphism`, interval
extensions of linear morphisms along complements, splitting characterizations of complemented
elements via inclusions and join projections, and complement transitivity and stability lemmas.

## Main declarations

- `PaperLib.Order.LinearMorphism.projOrderIso`, `PaperLib.Order.LinearMorphism.proj`,
  `PaperLib.Order.LinearMorphism.proj_apply`, `PaperLib.Order.LinearMorphism.ker_proj`,
  `PaperLib.Order.LinearMorphism.proj_apply_top`,
  `PaperLib.Order.LinearMorphism.proj_apply_of_le`, `PaperLib.Order.LinearMorphism.proj_le_iff`,
  `PaperLib.Order.LinearMorphism.proj_eq_ofIntervalIso`,
  `PaperLib.Order.LinearMorphism.proj_eq_comp`,
  `PaperLib.Order.LinearMorphism.isIdempotentElem_proj`,
  `PaperLib.Order.LinearMorphism.eq_proj_of_isIdempotentElem`,
  `PaperLib.Order.LinearMorphism.ker_proj_comp_proj`,
  `PaperLib.Order.LinearMorphism.ker_proj_mul_proj`: modular projection onto `x` along a
  complement `x'`, idempotent characterization, and composition kernel formula.
- `PaperLib.Order.LinearMorphism.corestrictIic`, `PaperLib.Order.LinearMorphism.restrictIci`,
  `PaperLib.Order.LinearMorphism.restrictIic`: interval corestriction and restriction constructors
  with kernel and evaluation APIs.
- `PaperLib.Order.LinearMorphism.extend`, `PaperLib.Order.LinearMorphism.extend_apply`,
  `PaperLib.Order.LinearMorphism.extend_apply_of_le`, `PaperLib.Order.LinearMorphism.ker_extend`,
  `PaperLib.Order.LinearMorphism.extend_apply_top`: extension of `Set.Iic x → Set.Iic y` linear
  morphisms to `L → L` along a complementary pair `(x, x')`.
- `PaperLib.Order.LinearMorphism.isCompl_iff_exists_splitting_inclusion`,
  `PaperLib.Order.LinearMorphism.isCompl_iff_exists_splitting_joinProj`: splitting characterizations
  of `IsComplemented a` via `PaperLib.Order.LinearMorphism.inclusion` and
  `PaperLib.Order.LinearMorphism.joinProj`.
- `PaperLib.Order.IsCompl.isCompl_of_Iic`, `PaperLib.Order.IsCompl.isCompl_inf_sup_compl`,
  `PaperLib.Order.IsCompl.isCompl_sup_inf_compl`, `PaperLib.Order.IsCompl.sup_compl_of_Iic`,
  `PaperLib.Order.IsCompl.proj_of_sup_compl`,
  `PaperLib.Order.IsCompl.isComplemented_Iic_iff_isComplemented_sup_compl`: complement transitivity
  from initial intervals and modular complement join/meet stability.

## References

- G. Călugăreanu, *Lattice Concepts of Module Theory*, Kluwer Academic Publishers, Dordrecht,
  2000, doi:10.1007/978-94-015-9588-9.
- P. Crawley and R. P. Dilworth, *Algebraic Theory of Lattices*, Prentice-Hall, Englewood Cliffs,
  NJ, 1973.
- F. Maeda and S. Maeda, *Theory of Symmetric Lattices*, Springer-Verlag, Berlin, 1970,
  doi:10.1007/978-3-642-46248-1.
* Mauricio Medina-Bárcenas, Hugo Rincón Mejía, *$\mathfrak{m}$-Baer and $\mathfrak{m}$-Rickart
  lattices*, arXiv:2204.11800 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

namespace LinearMorphism

section Projection

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]

/-- The diamond order isomorphism `Set.Ici x' ≃o Set.Iic x` induced by a complementary pair
`(x, x')` in a bounded modular lattice, sending `b ↦ b ⊓ x` and `c ↦ c ⊔ x'`. -/
@[expose]
def projOrderIso (x x' : L) (h : IsCompl x x') : Set.Ici x' ≃o Set.Iic x where
  toFun b := ⟨(b : L) ⊓ x, inf_le_right⟩
  invFun c := ⟨(c : L) ⊔ x', le_sup_right⟩
  left_inv b := Subtype.ext <| by
    have hb : x' ≤ (b : L) := b.property
    calc
      ((b : L) ⊓ x) ⊔ x' = x' ⊔ (x ⊓ (b : L)) := by rw [sup_comm, inf_comm]
      _ = (x' ⊔ x) ⊓ (b : L) := (sup_inf_assoc_of_le x hb).symm
      _ = (b : L) := by rw [sup_comm, h.sup_eq_top, top_inf_eq]
  right_inv c := Subtype.ext <| by
    have hc : (c : L) ≤ x := c.property
    calc
      ((c : L) ⊔ x') ⊓ x = (c : L) ⊔ (x' ⊓ x) := sup_inf_assoc_of_le x' hc
      _ = (c : L) := by rw [h.symm.inf_eq_bot, sup_bot_eq]
  map_rel_iff' {b₁ b₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ Subtype.mk_le_mk.mpr (inf_le_inf_right x hle)⟩
    have hb₁ : x' ≤ (b₁ : L) := b₁.property
    have hb₂ : x' ≤ (b₂ : L) := b₂.property
    have hsup : ((b₁ : L) ⊓ x) ⊔ x' ≤ ((b₂ : L) ⊓ x) ⊔ x' :=
      sup_le_sup_right (Subtype.coe_le_coe.mpr hle) x'
    calc
      (b₁ : L) = (x' ⊔ x) ⊓ (b₁ : L) := by rw [sup_comm, h.sup_eq_top, top_inf_eq]
      _ = x' ⊔ (x ⊓ (b₁ : L)) := sup_inf_assoc_of_le x hb₁
      _ = ((b₁ : L) ⊓ x) ⊔ x' := by rw [sup_comm, inf_comm]
      _ ≤ ((b₂ : L) ⊓ x) ⊔ x' := hsup
      _ = x' ⊔ (x ⊓ (b₂ : L)) := by rw [sup_comm, inf_comm]
      _ = (x' ⊔ x) ⊓ (b₂ : L) := (sup_inf_assoc_of_le x hb₂).symm
      _ = (b₂ : L) := by rw [sup_comm, h.sup_eq_top, top_inf_eq]

@[simp, grind =]
theorem coe_projOrderIso_apply (x x' : L) (h : IsCompl x x') (b : Set.Ici x') :
    (projOrderIso x x' h b : L) = (b : L) ⊓ x := rfl

@[simp, grind =]
theorem coe_projOrderIso_symm_apply (x x' : L) (h : IsCompl x x') (c : Set.Iic x) :
    ((projOrderIso x x' h).symm c : L) = (c : L) ⊔ x' := rfl

/-- The modular projection `a ↦ (a ⊔ x') ⊓ x` onto `x` along a complement `x'` in a bounded
modular lattice `L`. -/
@[expose]
def proj (x x' : L) (h : IsCompl x x') : LinearMorphism L L :=
  mk' (fun a ↦ (a ⊔ x') ⊓ x) x' x
    (fun a ↦ by simp)
    (projOrderIso x x' h)
    (fun a ↦ by simp [sup_eq_left.mpr a.property])

/-- Evaluation formula for `PaperLib.Order.LinearMorphism.proj`. -/
@[simp, grind =]
theorem proj_apply (x x' : L) (h : IsCompl x x') (a : L) : proj x x' h a = (a ⊔ x') ⊓ x :=
  mk'_apply _ _ _ _ _ _ a

/-- The kernel of `PaperLib.Order.LinearMorphism.proj x x' h` is `x'`. -/
@[simp, grind =]
theorem ker_proj (x x' : L) (h : IsCompl x x') : (proj x x' h).ker = x' :=
  ker_mk' _ _ _ _ _ _

/-- Applying `PaperLib.Order.LinearMorphism.proj x x' h` to `⊤` yields `x`. -/
@[grind =]
theorem proj_apply_top (x x' : L) (h : IsCompl x x') : proj x x' h ⊤ = x := by simp

/-- The modular projection `PaperLib.Order.LinearMorphism.proj x x' h` fixes every element
`a ≤ x`. -/
theorem proj_apply_of_le (x x' : L) (h : IsCompl x x') {a : L} (ha : a ≤ x) :
    proj x x' h a = a := by
  rw [proj_apply, sup_inf_assoc_of_le x' ha, h.symm.inf_eq_bot, sup_bot_eq]

/-- Galois characterization of `proj x x' h a ≤ k` for elements `k ≤ x`. -/
theorem proj_le_iff (x x' : L) (h : IsCompl x x') {k : L} (hk : k ≤ x) (a : L) :
    proj x x' h a ≤ k ↔ a ≤ k ⊔ x' := by
  constructor
  · intro hle
    have hmod : (x' ⊔ x) ⊓ (a ⊔ x') = x' ⊔ (x ⊓ (a ⊔ x')) :=
      sup_inf_assoc_of_le x (le_sup_right : x' ≤ a ⊔ x')
    have htop : a ⊔ x' = ((a ⊔ x') ⊓ x) ⊔ x' := by
      calc
        a ⊔ x' = (x' ⊔ x) ⊓ (a ⊔ x') := by rw [sup_comm x' x, h.sup_eq_top, top_inf_eq]
        _ = x' ⊔ (x ⊓ (a ⊔ x')) := hmod
        _ = ((a ⊔ x') ⊓ x) ⊔ x' := by rw [sup_comm, inf_comm]
    calc
      a ≤ a ⊔ x' := le_sup_left
      _ = proj x x' h a ⊔ x' := htop
      _ ≤ k ⊔ x' := sup_le_sup_right hle x'
  · intro hle
    have hsup : a ⊔ x' ≤ k ⊔ x' := sup_le hle le_sup_right
    calc
      proj x x' h a = (a ⊔ x') ⊓ x := proj_apply x x' h a
      _ ≤ (k ⊔ x') ⊓ x := inf_le_inf_right x hsup
      _ = k ⊔ (x' ⊓ x) := sup_inf_assoc_of_le x' hk
      _ = k := by rw [h.symm.inf_eq_bot, sup_bot_eq]

/-- `PaperLib.Order.LinearMorphism.proj x x' h` agrees with
`PaperLib.Order.LinearMorphism.ofIntervalIso` for `projOrderIso x x' h`. -/
theorem proj_eq_ofIntervalIso (x x' : L) (h : IsCompl x x') :
    proj x x' h = ofIntervalIso x' x (projOrderIso x x' h) := by
  ext a
  simp [sup_comm]

/-- Canonical factorization `π_{x, x'} = ι_x ∘ τ_{x, x'} ∘ ρ_{x'}` of a modular projection. -/
theorem proj_eq_comp (x x' : L) (h : IsCompl x x') :
    proj x x' h =
      (inclusion x).comp ((ofOrderIso (projOrderIso x x' h)).comp (joinProj x')) := by
  ext a
  simp [sup_comm]

/-- Every modular projection `PaperLib.Order.LinearMorphism.proj x x' h` is idempotent. -/
theorem isIdempotentElem_proj (x x' : L) (h : IsCompl x x') : IsIdempotentElem (proj x x' h) := by
  rw [IsIdempotentElem]
  ext a
  exact proj_apply_of_le x x' h inf_le_right

/-- Every idempotent linear endomorphism `φ` of a bounded modular lattice equals the modular
projection onto `φ ⊤` along `φ.ker`. -/
theorem eq_proj_of_isIdempotentElem {φ : LinearMorphism L L} (hφ : IsIdempotentElem φ) :
    φ = proj (φ ⊤) φ.ker (IsIdempotentElem.isCompl_ker_apply_top hφ).symm := by
  have hidem : ∀ a : L, φ (φ a) = φ a := fun a ↦ DFunLike.congr_fun hφ.eq a
  ext a
  let p : L := proj (φ ⊤) φ.ker (IsIdempotentElem.isCompl_ker_apply_top hφ).symm a
  have hp_le : p ≤ φ ⊤ := inf_le_right
  have hp_sup : p ⊔ φ.ker = a ⊔ φ.ker := by
    calc
      p ⊔ φ.ker = φ.ker ⊔ (φ ⊤ ⊓ (a ⊔ φ.ker)) := by
        simp only [p, proj_apply]
        rw [sup_comm, inf_comm]
      _ = (φ.ker ⊔ φ ⊤) ⊓ (a ⊔ φ.ker) :=
        (sup_inf_assoc_of_le (φ ⊤) (le_sup_right : φ.ker ≤ a ⊔ φ.ker)).symm
      _ = a ⊔ φ.ker := by
        rw [(IsIdempotentElem.isCompl_ker_apply_top hφ).sup_eq_top, top_inf_eq]
  have hp_fixed : φ p = p := by
    let w : Set.Ici φ.ker := φ.overline.symm ⟨p, hp_le⟩
    have hw : φ w = p := φ.apply_overline_symm ⟨p, hp_le⟩
    calc
      φ p = φ (φ w) := by rw [hw]
      _ = φ w := hidem w
      _ = p := hw
  calc
    φ a = φ (a ⊔ φ.ker) := (φ.map_sup_ker a).symm
    _ = φ (p ⊔ φ.ker) := by rw [hp_sup]
    _ = φ p := φ.map_sup_ker p
    _ = p := hp_fixed

/-- Kernel of the composition of two modular projections. -/
@[grind =]
theorem ker_proj_comp_proj (y y' : L) (hy : IsCompl y y') (x x' : L) (hx : IsCompl x x') :
    ((proj y y' hy).comp (proj x x' hx)).ker = (x ⊓ y') ⊔ x' := by
  refine (eq_ker_of_iff ((proj y y' hy).comp (proj x x' hx)) fun a ↦ ?_).symm
  rw [comp_apply, (proj y y' hy).apply_eq_bot_iff, ker_proj]
  calc
    proj x x' hx a ≤ y' ↔ proj x x' hx a ≤ x ⊓ y' :=
      ⟨fun hle ↦ le_inf inf_le_right hle, fun hle ↦ hle.trans inf_le_right⟩
    _ ↔ a ≤ (x ⊓ y') ⊔ x' := proj_le_iff x x' hx inf_le_left a

/-- Kernel of the product of two modular projections in `End_lin(L)`. -/
@[grind =]
theorem ker_proj_mul_proj (y y' : L) (hy : IsCompl y y') (x x' : L) (hx : IsCompl x x') :
    (proj y y' hy * proj x x' hx).ker = (x ⊓ y') ⊔ x' :=
  ker_proj_comp_proj y y' hy x x' hx

end Projection

section IntervalRestrictions

section CorestrictIic

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']

/-- Corestrict a linear morphism `φ : LinearMorphism L L'` whose image lies below `x` to a
linear morphism `L → Set.Iic x`, preserving the kernel. -/
@[expose]
def corestrictIic (x : L') (φ : LinearMorphism L L') (hx : φ ⊤ ≤ x) :
    LinearMorphism L (Set.Iic x) where
  toFun a := ⟨φ a, (φ.map_le_apply_top a).trans hx⟩
  isLinearMorphism' := by
    refine (isLinearMorphism_iff _).mpr
      ⟨φ.ker, ⟨φ ⊤, hx⟩, fun a ↦ Subtype.ext (φ.map_sup_ker a), ?_, ?_⟩
    · exact
        { toFun := fun u ↦ ⟨⟨φ u.val,
            (φ.map_le_apply_top u.val).trans hx⟩, φ.map_le_apply_top u.val⟩
          invFun := fun v ↦ φ.overline.symm ⟨v.val.val, v.property⟩
          left_inv := fun u ↦ by
            have hu : (⟨φ u.val, φ.map_le_apply_top u.val⟩ : Set.Iic (φ ⊤)) = φ.overline u :=
              Subtype.ext (φ.coe_overline_apply u).symm
            change φ.overline.symm ⟨φ u.val, φ.map_le_apply_top u.val⟩ = u
            rw [hu, φ.overline.symm_apply_apply]
          right_inv := fun v ↦ Subtype.ext (Subtype.ext
              (φ.apply_overline_symm ⟨v.val.val, v.property⟩))
          map_rel_iff' := fun {u₁ u₂} ↦ by
            change φ (u₁ : L) ≤ φ (u₂ : L) ↔ u₁ ≤ u₂
            rw [← φ.coe_overline_apply u₁, ← φ.coe_overline_apply u₂, Subtype.coe_le_coe,
              φ.overline.map_rel_iff] }
    · exact fun _ ↦ rfl

@[simp, grind =]
theorem corestrictIic_apply (x : L') (φ : LinearMorphism L L') (hx : φ ⊤ ≤ x) (a : L) :
    corestrictIic x φ hx a = ⟨φ a, (φ.map_le_apply_top a).trans hx⟩ :=
  (congrFun (toFun_eq_coe (corestrictIic x φ hx)).symm a)

@[simp, grind =]
theorem ker_corestrictIic (x : L') (φ : LinearMorphism L L') (hx : φ ⊤ ≤ x) :
    (corestrictIic x φ hx).ker = φ.ker := by
  refine (eq_ker_of_iff (corestrictIic x φ hx) fun a ↦ ?_).symm
  rw [corestrictIic_apply, Subtype.ext_iff, Set.Iic.coe_bot, φ.apply_eq_bot_iff]

@[grind =]
theorem corestrictIic_apply_top (x : L') (φ : LinearMorphism L L') (hx : φ ⊤ ≤ x) :
    corestrictIic x φ hx ⊤ = ⟨φ ⊤, hx⟩ :=
  corestrictIic_apply x φ hx ⊤

end CorestrictIic

section RestrictIci

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']

/-- Restrict a linear morphism `φ : LinearMorphism L L'` to the upper interval `Set.Ici a`
whenever `a ≤ φ.ker`, obtaining a linear morphism with kernel `⟨φ.ker, ha⟩`. -/
@[expose]
def restrictIci (a : L) (φ : LinearMorphism L L') (ha : a ≤ φ.ker) :
    LinearMorphism (Set.Ici a) L' where
  toFun u := φ u.val
  isLinearMorphism' := by
    refine (isLinearMorphism_iff _).mpr
      ⟨⟨φ.ker, ha⟩, φ ⊤, fun u ↦ φ.map_sup_ker u.val, ?_, ?_⟩
    · exact
        { toFun := fun v ↦ φ.overline ⟨v.val.val, v.property⟩
          invFun := fun w ↦
            ⟨⟨(φ.overline.symm w : L), ha.trans (φ.overline_symm_mem w)⟩, φ.overline_symm_mem w⟩
          left_inv := fun v ↦ by
            refine Subtype.ext (Subtype.ext ?_)
            change (φ.overline.symm (φ.overline ⟨v.val.val, v.property⟩) : L) = v.val.val
            rw [φ.overline.symm_apply_apply]
          right_inv := fun w ↦ Subtype.ext (φ.apply_overline_symm w)
          map_rel_iff' := fun {v₁ v₂} ↦ by
            change φ.overline ⟨v₁.val.val, v₁.property⟩ ≤ φ.overline ⟨v₂.val.val, v₂.property⟩ ↔
                v₁ ≤ v₂
            rw [φ.overline.map_rel_iff]
            rfl }
    · exact fun _ ↦ rfl

@[simp, grind =]
theorem restrictIci_apply (a : L) (φ : LinearMorphism L L') (ha : a ≤ φ.ker) (u : Set.Ici a) :
    restrictIci a φ ha u = φ u :=
  (congrFun (toFun_eq_coe (restrictIci a φ ha)).symm u)

@[simp, grind =]
theorem ker_restrictIci (a : L) (φ : LinearMorphism L L') (ha : a ≤ φ.ker) :
    (restrictIci a φ ha).ker = ⟨φ.ker, ha⟩ := by
  refine (eq_ker_of_iff (restrictIci a φ ha) fun u ↦ ?_).symm
  rw [restrictIci_apply, φ.apply_eq_bot_iff, ← Subtype.coe_le_coe]

@[grind =]
theorem restrictIci_apply_top (a : L) (φ : LinearMorphism L L') (ha : a ≤ φ.ker) :
    restrictIci a φ ha ⊤ = φ ⊤ :=
  restrictIci_apply a φ ha ⊤

end RestrictIci

section RestrictIic

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]

/-- Restrict a linear endomorphism `φ : LinearMorphism L L` on a bounded modular lattice `L` to
an invariant initial interval `Set.Iic x` (`φ x ≤ x`), with kernel `⟨φ.ker ⊓ x, inf_le_right⟩`. -/
@[expose]
def restrictIic (x : L) (φ : LinearMorphism L L) (hx : φ x ≤ x) :
    LinearMorphism (Set.Iic x) (Set.Iic x) where
  toFun u := ⟨φ u.val, (φ.monotone u.property).trans hx⟩
  isLinearMorphism' := by
    refine (isLinearMorphism_iff _).mpr
      ⟨⟨φ.ker ⊓ x, inf_le_right⟩, ⟨φ x, hx⟩, fun u ↦ Subtype.ext ?_, ?_, ?_⟩
    · change φ (u.val ⊔ (φ.ker ⊓ x)) = φ u.val
      rw [φ.map_sup, φ.apply_eq_bot_iff.mpr inf_le_left, sup_bot_eq]
    · exact
        { toFun := fun u ↦ ⟨⟨φ u.val.val,
            (φ.monotone u.val.property).trans hx⟩, φ.monotone u.val.property⟩
          invFun := fun v ↦
            ⟨⟨(φ.overline.symm ⟨v.val.val, v.property.trans
                (φ.map_le_apply_top x)⟩ : L) ⊓ x, inf_le_right⟩,
              inf_le_inf_right x (φ.overline_symm_mem _)⟩
          left_inv := fun u ↦ by
            refine Subtype.ext (Subtype.ext ?_)
            change (φ.overline.symm ⟨φ u.val.val, (φ.monotone u.val.property).trans
                (φ.map_le_apply_top x)⟩ :
              L) ⊓ x = u.val.val
            have hu : (⟨φ u.val.val, (φ.monotone u.val.property).trans (φ.map_le_apply_top x)⟩ :
                Set.Iic (φ ⊤)) = φ.overline ⟨u.val.val ⊔ φ.ker, le_sup_right⟩ := by
              refine Subtype.ext ?_
              rw [φ.coe_overline_apply, φ.map_sup_ker]
            rw [hu, φ.overline.symm_apply_apply]
            change (u.val.val ⊔ φ.ker) ⊓ x = u.val.val
            rw [sup_inf_assoc_of_le φ.ker u.val.property]
            exact sup_eq_left.mpr u.property
          right_inv := fun v ↦ by
            refine Subtype.ext (Subtype.ext ?_)
            let w : L := (φ.overline.symm ⟨v.val.val, v.property.trans (φ.map_le_apply_top x)⟩ : L)
            change φ (w ⊓ x) = v.val.val
            have hw_mem : φ.ker ≤ w := φ.overline_symm_mem _
            have hw_le : w ≤ φ.ker ⊔ x := by
              have hbar : φ.overline ⟨w, hw_mem⟩ ≤ φ.overline ⟨x ⊔ φ.ker, le_sup_right⟩ := by
                refine Subtype.mk_le_mk.mpr ?_
                change φ w ≤ φ (x ⊔ φ.ker)
                rw [φ.apply_overline_symm, φ.map_sup_ker]
                exact v.property
              exact (Subtype.coe_le_coe.mpr (φ.overline.map_rel_iff.mp hbar)).trans_eq
                (sup_comm x φ.ker)
            have hw_eq : (w ⊓ x) ⊔ φ.ker = w := by
              calc
                (w ⊓ x) ⊔ φ.ker = φ.ker ⊔ (x ⊓ w) := by rw [sup_comm, inf_comm]
                _ = (φ.ker ⊔ x) ⊓ w := (sup_inf_assoc_of_le x hw_mem).symm
                _ = w := inf_eq_right.mpr hw_le
            calc
              φ (w ⊓ x) = φ ((w ⊓ x) ⊔ φ.ker) := (φ.map_sup_ker (w ⊓ x)).symm
              _ = φ w := by rw [hw_eq]
              _ = v.val.val :=
                  φ.apply_overline_symm ⟨v.val.val, v.property.trans (φ.map_le_apply_top x)⟩
          map_rel_iff' := fun {u₁ u₂} ↦ by
            refine ⟨fun hle ↦ ?_, fun hle ↦ φ.monotone hle⟩
            have hbar : φ.overline ⟨u₁.val.val ⊔ φ.ker, le_sup_right⟩ ≤
                φ.overline ⟨u₂.val.val ⊔ φ.ker, le_sup_right⟩ := by
              refine Subtype.mk_le_mk.mpr ?_
              change φ (u₁.val.val ⊔ φ.ker) ≤ φ (u₂.val.val ⊔ φ.ker)
              rw [φ.map_sup_ker, φ.map_sup_ker]
              exact hle
            have hsup : u₁.val.val ⊔ φ.ker ≤ u₂.val.val ⊔ φ.ker := φ.overline.map_rel_iff.mp hbar
            have hinf : (u₁.val.val ⊔ φ.ker) ⊓ x ≤ (u₂.val.val ⊔ φ.ker) ⊓ x :=
                inf_le_inf_right x hsup
            rw [sup_inf_assoc_of_le φ.ker u₁.val.property, sup_inf_assoc_of_le φ.ker
                u₂.val.property,
              sup_eq_left.mpr u₁.property, sup_eq_left.mpr u₂.property] at hinf
            exact hinf }
    · exact fun _ ↦ rfl

@[simp, grind =]
theorem restrictIic_apply (x : L) (φ : LinearMorphism L L) (hx : φ x ≤ x) (u : Set.Iic x) :
    restrictIic x φ hx u = ⟨φ u, (φ.monotone u.property).trans hx⟩ :=
  (congrFun (toFun_eq_coe (restrictIic x φ hx)).symm u)

@[simp, grind =]
theorem ker_restrictIic (x : L) (φ : LinearMorphism L L) (hx : φ x ≤ x) :
    (restrictIic x φ hx).ker = ⟨φ.ker ⊓ x, inf_le_right⟩ := by
  refine (eq_ker_of_iff (restrictIic x φ hx) fun u ↦ ?_).symm
  rw [restrictIic_apply, Subtype.ext_iff, Set.Iic.coe_bot, φ.apply_eq_bot_iff,
    ← Subtype.coe_le_coe]
  exact ⟨fun h ↦ le_inf h u.property, fun h ↦ h.trans inf_le_left⟩

@[grind =]
theorem restrictIic_apply_top (x : L) (φ : LinearMorphism L L) (hx : φ x ≤ x) :
    restrictIic x φ hx ⊤ = ⟨φ x, hx⟩ :=
  restrictIic_apply x φ hx ⊤

end RestrictIic

end IntervalRestrictions

section Extension

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]

/-- Extend a linear morphism `φ : LinearMorphism (Set.Iic x) (Set.Iic y)` to `LinearMorphism L L`
by composing with the modular projection `proj x x' h` and the inclusion `inclusion y`. -/
@[expose]
def extend (x x' y : L) (h : IsCompl x x') (φ : LinearMorphism (Set.Iic x) (Set.Iic y)) :
    LinearMorphism L L :=
  (inclusion y).comp (φ.comp (corestrictIic x (proj x x' h) (proj_apply_top x x' h).le))

/-- Evaluation formula for `PaperLib.Order.LinearMorphism.extend`. -/
@[simp, grind =]
theorem extend_apply (x x' y : L) (h : IsCompl x x')
    (φ : LinearMorphism (Set.Iic x) (Set.Iic y)) (a : L) :
    extend x x' y h φ a = (φ ⟨(a ⊔ x') ⊓ x, inf_le_right⟩ : L) := rfl

/-- On `a ≤ x`, `PaperLib.Order.LinearMorphism.extend x x' y h φ a` agrees with
`(φ ⟨a, ha⟩ : L)`. -/
theorem extend_apply_of_le (x x' y : L) (h : IsCompl x x')
    (φ : LinearMorphism (Set.Iic x) (Set.Iic y)) {a : L} (ha : a ≤ x) :
    extend x x' y h φ a = (φ ⟨a, ha⟩ : L) := by
  have hproj : (⟨(a ⊔ x') ⊓ x, inf_le_right⟩ : Set.Iic x) = ⟨a, ha⟩ :=
    Subtype.ext (proj_apply_of_le x x' h ha)
  rw [extend_apply, hproj]

/-- The kernel of `PaperLib.Order.LinearMorphism.extend x x' y h φ` is `(φ.ker : L) ⊔ x'`. -/
@[simp, grind =]
theorem ker_extend (x x' y : L) (h : IsCompl x x')
    (φ : LinearMorphism (Set.Iic x) (Set.Iic y)) :
    (extend x x' y h φ).ker = (φ.ker : L) ⊔ x' := by
  refine (eq_ker_of_iff (extend x x' y h φ) fun a ↦ ?_).symm
  rw [extend_apply, ← Set.Iic.coe_bot y, Subtype.coe_inj, φ.apply_eq_bot_iff,
    ← Subtype.coe_le_coe]
  exact proj_le_iff x x' h φ.ker.property a

/-- Applying `PaperLib.Order.LinearMorphism.extend x x' y h φ` to `⊤` yields `(φ ⊤ : L)`. -/
@[grind =]
theorem extend_apply_top (x x' y : L) (h : IsCompl x x')
    (φ : LinearMorphism (Set.Iic x) (Set.Iic y)) :
    extend x x' y h φ ⊤ = (φ ⊤ : L) := by
  have htop : (⟨(⊤ ⊔ x') ⊓ x, inf_le_right⟩ : Set.Iic x) = ⊤ := Subtype.ext (by simp)
  rw [extend_apply, htop]

end Extension

section Splitting

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]

/-- An element `a : L` is complemented in a bounded modular lattice `L` if and only if the
canonical inclusion `inclusion a : LinearMorphism (Set.Iic a) L` admits a left inverse
`φ : LinearMorphism L (Set.Iic a)`. -/
theorem isCompl_iff_exists_splitting_inclusion (a : L) :
    IsComplemented a ↔
      ∃ φ : LinearMorphism L (Set.Iic a),
        φ.comp (inclusion a) = LinearMorphism.id (Set.Iic a) := by
  constructor
  · rintro ⟨a', ha⟩
    refine ⟨corestrictIic a (proj a a' ha) (proj_apply_top a a' ha).le, ext fun u ↦ ?_⟩
    rw [comp_apply, inclusion_apply, corestrictIic_apply, id_apply]
    exact Subtype.ext (proj_apply_of_le a a' ha u.property)
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.ker, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · have hle : φ.ker ⊓ a ≤ φ.ker := inf_le_left
      have hbot : φ (φ.ker ⊓ a) = ⊥ := φ.apply_eq_bot_iff.mpr hle
      have hid : (φ.comp (inclusion a)) ⟨φ.ker ⊓ a, inf_le_right⟩ = ⟨φ.ker ⊓ a, inf_le_right⟩ :=
        DFunLike.congr_fun hφ ⟨φ.ker ⊓ a, inf_le_right⟩
      have hval : (φ (φ.ker ⊓ a) : L) = φ.ker ⊓ a := congrArg Subtype.val hid
      rw [hbot, Set.Iic.coe_bot, inf_comm] at hval
      exact hval.symm
    · have htop : φ a = ⊤ := by
        simpa using DFunLike.congr_fun hφ ⊤
      have htop' : φ ⊤ = ⊤ := top_le_iff.mp (htop.symm.trans_le (φ.map_le_apply_top a))
      have heq : φ.overline ⟨a ⊔ φ.ker, le_sup_right⟩ = φ.overline ⟨⊤, le_top⟩ := by
        refine Subtype.ext ?_
        rw [coe_overline_apply, coe_overline_apply]
        change φ (a ⊔ φ.ker) = φ ⊤
        rw [φ.map_sup_ker, htop, htop']
      exact congrArg Subtype.val (φ.overline.injective heq)

/-- An element `a : L` is complemented in a bounded modular lattice `L` if and only if the
canonical join projection `joinProj a : LinearMorphism L (Set.Ici a)` admits a right inverse
`φ : LinearMorphism (Set.Ici a) L`. -/
theorem isCompl_iff_exists_splitting_joinProj (a : L) :
    IsComplemented a ↔
      ∃ φ : LinearMorphism (Set.Ici a) L,
        (joinProj a).comp φ = LinearMorphism.id (Set.Ici a) := by
  constructor
  · rintro ⟨a', ha⟩
    refine ⟨restrictIci a (proj a' a ha.symm) (ker_proj a' a ha.symm).ge, ext fun z ↦ ?_⟩
    rw [comp_apply, restrictIci_apply, proj_apply, joinProj_apply, id_apply]
    refine Subtype.ext ?_
    change a ⊔ ((z.val ⊔ a) ⊓ a') = z.val
    rw [sup_eq_left.mpr z.property, inf_comm z.val a', ← sup_inf_assoc_of_le a' z.property,
        ha.sup_eq_top,
      top_inf_eq]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ ⊤, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · let u : Set.Ici a := (φ.overline.symm ⟨a ⊓ φ ⊤, inf_le_right⟩ : Set.Ici a)
      have hu_val : φ u = a ⊓ φ ⊤ := φ.apply_overline_symm ⟨a ⊓ φ ⊤, inf_le_right⟩
      have hid : ((joinProj a).comp φ) u = u := DFunLike.congr_fun hφ u
      rw [comp_apply, joinProj_apply] at hid
      have hu_eq : u = (⊥ : Set.Ici a) := by
        refine Subtype.ext ?_
        have hcoe : a ⊔ φ u = (u : L) := congrArg Subtype.val hid
        rw [hu_val, sup_inf_self] at hcoe
        exact hcoe.symm
      rw [← hu_val, hu_eq, φ.map_bot]
    · have hid : ((joinProj a).comp φ) ⊤ = ⊤ := DFunLike.congr_fun hφ ⊤
      rw [comp_apply, joinProj_apply] at hid
      exact congrArg Subtype.val hid

end Splitting

end LinearMorphism

section ComplementStability

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]

/-- Transitivity of complements from an initial interval `Set.Iic b` in a bounded modular lattice:
if `c` complements `a` in `Set.Iic b` and `b'` complements `b` in `L`, then `c ⊔ b'` complements
`a` in `L`. -/
theorem IsCompl.isCompl_of_Iic {a b c b' : L} {hab : a ≤ b} {hcb : c ≤ b}
    (hac : IsCompl (⟨a, hab⟩ : Set.Iic b) ⟨c, hcb⟩) (hb : IsCompl b b') :
    IsCompl a (c ⊔ b') := by
  obtain ⟨hdisj, hsup⟩ := Set.Iic.isCompl_iff.mp hac
  exact hdisj.isCompl_sup_right_of_isCompl_sup_left (hsup.symm ▸ hb)

/-- Modular meet-to-join complement stability: if `(x, x')` is complementary and `z` complements
`(x ⊓ y) ⊔ x'`, then `x' ⊔ z` complements `x ⊓ y`. -/
theorem IsCompl.isCompl_inf_sup_compl {x x' y z : L} (hx : IsCompl x x')
    (hz : IsCompl ((x ⊓ y) ⊔ x') z) : IsCompl (x ⊓ y) (x' ⊔ z) :=
  (hx.disjoint.mono_left inf_le_left).isCompl_sup_right_of_isCompl_sup_left hz

/-- Modular join-to-meet complement stability: if `(x, x')` is complementary and `w` complements
`(x ⊔ y) ⊓ x'`, then `x' ⊓ w` complements `x ⊔ y`. -/
theorem IsCompl.isCompl_sup_inf_compl {x x' y w : L} (hx : IsCompl x x')
    (hw : IsCompl ((x ⊔ y) ⊓ x') w) : IsCompl (x ⊔ y) (x' ⊓ w) :=
  (hx.codisjoint.mono_left le_sup_left).isCompl_inf_right_of_isCompl_inf_left hw

/-- Given a complementary pair `(x, x')` and a complement `c` of `b` in `Set.Iic x`, `c` also
complements `b ⊔ x'` in `L`. -/
theorem IsCompl.sup_compl_of_Iic {x x' b c : L} {hbx : b ≤ x} {hcx : c ≤ x}
    (hx : IsCompl x x') (hbc : IsCompl (⟨b, hbx⟩ : Set.Iic x) ⟨c, hcx⟩) :
    IsCompl (b ⊔ x') c := by
  obtain ⟨hdisj, hsup⟩ := Set.Iic.isCompl_iff.mp hbc
  refine IsCompl.of_eq ?_ (by rw [sup_right_comm, hsup, hx.sup_eq_top])
  rw [← inf_eq_right.mpr hcx, ← inf_assoc, sup_inf_assoc_of_le x' hbx, hx.symm.inf_eq_bot,
    sup_bot_eq, hdisj.eq_bot]

/-- Given a complementary pair `(x, x')`, `b ≤ x`, and a complement `k'` of `b ⊔ x'` in `L`,
the modular projection `(k' ⊔ x') ⊓ x` complements `b` in `Set.Iic x`. -/
theorem IsCompl.proj_of_sup_compl {x x' b k' : L} (hx : IsCompl x x') (hbx : b ≤ x)
    (hk : IsCompl (b ⊔ x') k') :
    IsCompl (⟨b, hbx⟩ : Set.Iic x) ⟨(k' ⊔ x') ⊓ x, inf_le_right⟩ := by
  refine Set.Iic.isCompl_iff.mpr ⟨?_, ?_⟩
  · have hdisj : Disjoint b (k' ⊔ x') := by
      rw [sup_comm]
      exact (hx.disjoint.mono_left hbx).disjoint_sup_right_of_disjoint_sup_left hk.disjoint
    exact hdisj.inf_right x
  · calc
      b ⊔ ((k' ⊔ x') ⊓ x) = (b ⊔ (k' ⊔ x')) ⊓ x := (sup_inf_assoc_of_le (k' ⊔ x') hbx).symm
      _ = ((b ⊔ x') ⊔ k') ⊓ x := by ac_rfl
      _ = x := by rw [hk.sup_eq_top, top_inf_eq]

/-- For a complementary pair `(x, x')` and `b ≤ x`, `b` is complemented in `Set.Iic x` if and only
if `b ⊔ x'` is complemented in `L`. -/
theorem IsCompl.isComplemented_Iic_iff_isComplemented_sup_compl {x x' b : L}
    (hx : IsCompl x x') (hbx : b ≤ x) :
    IsComplemented (⟨b, hbx⟩ : Set.Iic x) ↔ IsComplemented (b ⊔ x') :=
  ⟨fun ⟨⟨c, _⟩, hbc⟩ ↦ ⟨c, IsCompl.sup_compl_of_Iic hx hbc⟩,
   fun ⟨k', hk⟩ ↦ ⟨⟨(k' ⊔ x') ⊓ x, inf_le_right⟩, IsCompl.proj_of_sup_compl hx hbx hk⟩⟩

end ComplementStability

end PaperLib.Order
