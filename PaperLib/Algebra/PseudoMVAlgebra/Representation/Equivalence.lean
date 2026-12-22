module

public import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup

/-!
# Functoriality of $\Gamma$, Unital $\ell$-Group Reconstruction, and Categorical Equivalence

This module establishes the functorial action of Dvurečenskij's unit-interval construction
`UnitIntervalPseudoMV` on monotone endpoint-preserving maps (`UnitIntervalPseudoMV.mapOrderHom`),
unital $\ell$-group homomorphisms (`UnitalLatticeAddMonoidHom`), and isomorphisms
(`UnitalOrderAddMonoidIso`), proves that every unital $\ell$-group `(G, u)` with a strong order
unit is canonically isomorphic to the universal unital $\ell$-group of `UnitIntervalPseudoMV G u`,
and derives the full-and-faithful bijection of homomorphisms and isomorphisms between unital
$\ell$-groups and Georgescu–Iorgulescu pseudo MV-algebras.

## Main declarations

- `UnitIntervalPseudoMV.mapOrderHom`, `UnitIntervalPseudoMV.mapHom`,
  `UnitIntervalPseudoMV.mapEquiv`: functorial unit-interval restriction of monotone
  endpoint-preserving maps (`0 ↦ 0`, `u₁ ↦ u₂`), `UnitalLatticeAddMonoidHom`, and
  `UnitalOrderAddMonoidIso`, preserving identities, compositions, and inverses.
- `UnitIntervalPseudoMV.universalGroupEquiv`: canonical unital $\ell$-group isomorphism
  `(UniversalGroup (UnitIntervalPseudoMV G u), universalUnit _) ≃ (G, u)` when
  `Order.IsStrongOrderUnit u`.
- `UnitIntervalPseudoMV.liftUnitalHom`, `UnitIntervalPseudoMV.liftUnitalHom_unique`,
  `UnitIntervalPseudoMV.unitalHomEquiv`,
  `PseudoMVAlgebra.UniversalGroup.liftUnitalHom_injective_iff`,
  `UnitIntervalPseudoMV.mapHom_injective_iff`,
  `UnitIntervalPseudoMV.liftUnitalHom_injective_iff`,
  `UnitIntervalPseudoMV.mapHom_surjective_iff`,
  `UnitIntervalPseudoMV.liftUnitalHom_surjective_iff`: unique lifting of
  `PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)` to
  `UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂`, the resulting `Equiv` of morphism sets, and injectivity
  and surjectivity reflections.
- `UnitIntervalPseudoMV.liftUnitalEquiv`, `UnitIntervalPseudoMV.unitalEquivEquiv`: unique lifting
  and `Equiv` between unital $\ell$-group isomorphisms and pseudo MV-algebra isomorphisms.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section UnitIntervalOrderRestriction

namespace UnitIntervalPseudoMV

variable {G₁ G₂ G₃ : Type*}
  [AddGroup G₁] [Lattice G₁]
  [AddGroup G₂] [Lattice G₂]
  [AddGroup G₃] [Lattice G₃]
  {u₁ : G₁} {u₂ : G₂} {u₃ : G₃}

/-- Unit-interval restriction $\Gamma(f) : \Gamma(G_1, u_1) \to \Gamma(G_2, u_2)$ of a monotone map
`f : G₁ → G₂` satisfying `f 0 = 0` and `f u₁ = u₂`. -/
def mapOrderHom (f : G₁ → G₂) (hf_mono : Monotone f) (hf0 : f 0 = 0) (hfu : f u₁ = u₂) :
    UnitIntervalPseudoMV G₁ u₁ →o UnitIntervalPseudoMV G₂ u₂ where
  toFun x := ⟨f x.val, hf0 ▸ hf_mono x.val_nonneg, hfu ▸ hf_mono x.val_le_unit⟩
  monotone' _ _ hxy := hf_mono hxy

/-- Underlying group value of `mapOrderHom f hf_mono hf0 hfu x`. -/
@[simp, grind =]
lemma val_mapOrderHom_apply (f : G₁ → G₂) (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hfu : f u₁ = u₂) (x : UnitIntervalPseudoMV G₁ u₁) :
    (mapOrderHom f hf_mono hf0 hfu x).val = f x.val := rfl

/-- Definitional formula for `mapOrderHom f hf_mono hf0 hfu x`. -/
lemma mapOrderHom_def (f : G₁ → G₂) (hf_mono : Monotone f) (hf0 : f 0 = 0) (hfu : f u₁ = u₂)
    (x : UnitIntervalPseudoMV G₁ u₁) :
    mapOrderHom f hf_mono hf0 hfu x =
      ⟨f x.val, (mapOrderHom f hf_mono hf0 hfu x).val_nonneg,
        (mapOrderHom f hf_mono hf0 hfu x).val_le_unit⟩ := rfl

/-- `mapOrderHom` preserves the identity map. -/
@[simp, grind =]
lemma mapOrderHom_id :
    mapOrderHom (id : G₁ → G₁) monotone_id rfl (rfl : id u₁ = u₁) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun _ ↦ ext rfl)

/-- `mapOrderHom` preserves composition of monotone endpoint-preserving maps. -/
@[simp, grind =]
lemma mapOrderHom_comp (g : G₂ → G₃) (hg_mono : Monotone g) (hg0 : g 0 = 0) (hgu : g u₂ = u₃)
    (f : G₁ → G₂) (hf_mono : Monotone f) (hf0 : f 0 = 0) (hfu : f u₁ = u₂) :
    (mapOrderHom g hg_mono hg0 hgu).comp (mapOrderHom f hf_mono hf0 hfu) =
      mapOrderHom (g ∘ f) (hg_mono.comp hf_mono) (by simp [hf0, hg0]) (by simp [hfu, hgu]) :=
  OrderHom.ext _ _ (funext fun _ ↦ ext rfl)

end UnitIntervalPseudoMV

end UnitIntervalOrderRestriction

section UnitIntervalFunctor

namespace UnitIntervalPseudoMV

variable {G₁ G₂ G₃ : Type*}
  [AddGroup G₁] [Lattice G₁] [AddLeftMono G₁] [AddRightMono G₁]
  [AddGroup G₂] [Lattice G₂] [AddLeftMono G₂] [AddRightMono G₂]
  [AddGroup G₃] [Lattice G₃] [AddLeftMono G₃] [AddRightMono G₃]
  {u₁ : G₁} {u₂ : G₂} {u₃ : G₃}
  [Fact (0 ≤ u₁)] [Fact (0 ≤ u₂)] [Fact (0 ≤ u₃)]

/-- Functorial action of `UnitIntervalPseudoMV` on a unital $\ell$-group homomorphism
`f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂`. -/
def mapHom (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) where
  toFun := mapOrderHom f (OrderHomClass.mono f) (map_zero f) f.map_unit
  map_zero' := ext (map_zero f)
  map_add' x y := ext <| by
    dsimp only [val_mapOrderHom_apply, val_add]
    rw [map_inf, map_add, f.map_unit]
  map_pNegL' x := ext <| by
    dsimp only [val_mapOrderHom_apply, val_pNegL]
    rw [map_sub, f.map_unit]
  map_pNegR' x := ext <| by
    dsimp only [val_mapOrderHom_apply, val_pNegR]
    rw [map_add, map_neg, f.map_unit]

/-- Underlying group value of `mapHom f x`. -/
@[simp, grind =]
lemma val_mapHom_apply (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂)
    (x : UnitIntervalPseudoMV G₁ u₁) :
    (mapHom f x).val = f x.val := rfl

/-- Definitional formula for `mapHom f x`. -/
lemma mapHom_def (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) (x : UnitIntervalPseudoMV G₁ u₁) :
    mapHom f x = ⟨f x.val, (mapHom f x).val_nonneg, (mapHom f x).val_le_unit⟩ := rfl

/-- The underlying `OrderHom` of `mapHom f` coincides with `mapOrderHom`. -/
@[simp, grind =]
lemma ofClass_mapHom (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    OrderHom.ofClass (mapHom f) =
      mapOrderHom f (OrderHomClass.mono f) (map_zero f) f.map_unit :=
  OrderHom.ext _ _ (funext fun _ ↦ rfl)

/-- Coercion of `mapHom f` agrees with coercion of `mapOrderHom`. -/
lemma coe_mapHom (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    ⇑(mapHom f) = ⇑(mapOrderHom f (OrderHomClass.mono f) (map_zero f) f.map_unit) := rfl

/-- Pointwise evaluation of `mapHom f` agrees with `mapOrderHom`. -/
lemma mapHom_apply_eq_mapOrderHom (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂)
    (x : UnitIntervalPseudoMV G₁ u₁) :
    mapHom f x = mapOrderHom f (OrderHomClass.mono f) (map_zero f) f.map_unit x := rfl

/-- `mapHom` preserves identity morphisms. -/
@[simp, grind =]
lemma mapHom_id :
    mapHom (UnitalLatticeAddMonoidHom.id G₁ u₁) = PseudoMVHom.id (UnitIntervalPseudoMV G₁ u₁) :=
  PseudoMVHom.ext fun _ ↦ ext rfl

/-- `mapHom` preserves composition of unital $\ell$-group homomorphisms. -/
@[simp, grind =]
lemma mapHom_comp (g : UnitalLatticeAddMonoidHom G₂ G₃ u₂ u₃)
    (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) :=
  PseudoMVHom.ext fun _ ↦ ext rfl

/-- Functorial action of `UnitIntervalPseudoMV` on a unital $\ell$-group isomorphism
`e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂`. -/
def mapEquiv (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) where
  toFun := mapHom e.toUnitalLatticeAddMonoidHom
  invFun := mapHom e.symm.toUnitalLatticeAddMonoidHom
  left_inv x := ext (e.symm_apply_apply x.val)
  right_inv y := ext (e.apply_symm_apply y.val)
  map_add' := map_add (mapHom e.toUnitalLatticeAddMonoidHom)
  map_pNegL' := map_pNegL (mapHom e.toUnitalLatticeAddMonoidHom)
  map_pNegR' := map_pNegR (mapHom e.toUnitalLatticeAddMonoidHom)

/-- Underlying group value of `mapEquiv e x`. -/
@[simp, grind =]
lemma val_mapEquiv_apply (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂)
    (x : UnitIntervalPseudoMV G₁ u₁) :
    (mapEquiv e x).val = e x.val := rfl

/-- Underlying group value of `(mapEquiv e).symm y`. -/
@[grind =]
lemma val_mapEquiv_symm_apply (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂)
    (y : UnitIntervalPseudoMV G₂ u₂) :
    ((mapEquiv e).symm y).val = e.symm y.val := rfl

/-- Definitional coercion of `mapEquiv e` to `⇑(mapHom e.toUnitalLatticeAddMonoidHom)`. -/
lemma mapEquiv_def (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    ⇑(mapEquiv e) = ⇑(mapHom e.toUnitalLatticeAddMonoidHom) := rfl

/-- The underlying `PseudoMVHom` of `mapEquiv e` is `mapHom e.toUnitalLatticeAddMonoidHom`. -/
@[simp, grind =]
lemma toPseudoMVHom_mapEquiv (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    (mapEquiv e).toPseudoMVHom = mapHom e.toUnitalLatticeAddMonoidHom :=
  PseudoMVHom.ext fun _ ↦ rfl

/-- `mapEquiv` preserves identity isomorphisms. -/
@[simp, grind =]
lemma mapEquiv_refl :
    mapEquiv (UnitalOrderAddMonoidIso.refl G₁ u₁) =
      PseudoMVEquiv.refl (UnitIntervalPseudoMV G₁ u₁) :=
  PseudoMVEquiv.ext fun _ ↦ ext rfl

/-- `mapEquiv` commutes with inversion of isomorphisms. -/
@[simp, grind =]
lemma mapEquiv_symm (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    (mapEquiv e).symm = mapEquiv e.symm :=
  PseudoMVEquiv.ext fun _ ↦ ext rfl

/-- `mapEquiv` preserves composition of isomorphisms. -/
@[simp, grind =]
lemma mapEquiv_trans (e₁ : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂)
    (e₂ : UnitalOrderAddMonoidIso G₂ G₃ u₂ u₃) :
    (mapEquiv e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) :=
  PseudoMVEquiv.ext fun _ ↦ ext rfl

end UnitIntervalPseudoMV

end UnitIntervalFunctor

section PositiveConeGeneration

namespace UnitIntervalPseudoMV

private lemma eq_zero_of_list_sum_eq_zero {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] :
    ∀ {xs : List G}, (∀ x ∈ xs, 0 ≤ x) → xs.sum = 0 → ∀ x ∈ xs, x = 0
  | [], _, _, _, hx => by simp at hx
  | x :: xs, h0, hsum, y, hy => by
    rw [List.sum_cons] at hsum
    have hx0 : 0 ≤ x := h0 x List.mem_cons_self
    have hxs0 : 0 ≤ xs.sum :=
      List.sum_nonneg fun z hz ↦ h0 z (List.mem_cons_of_mem x hz)
    have hx_eq : x = 0 := le_antisymm ((le_add_of_nonneg_right hxs0).trans_eq hsum) hx0
    have hxs_eq : xs.sum = 0 := by rwa [hx_eq, zero_add] at hsum
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx_eq
    · exact eq_zero_of_list_sum_eq_zero (fun z hz ↦ h0 z (List.mem_cons_of_mem x hz)) hxs_eq y hy'

/-- Every nonnegative `g` in a unital $\ell$-group `(G, u)` (`hu : Order.IsStrongOrderUnit u`)
is a finite sum of elements in `UnitIntervalPseudoMV G u`. -/
theorem exists_list_map_val_sum_eq {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) {g : G} (hg : 0 ≤ g) :
    ∃ l : List (UnitIntervalPseudoMV G u), (l.map val).sum = g := by
  obtain ⟨n, hn⟩ := hu.2 g
  obtain ⟨xs, _, hmem, hsum⟩ :=
    exists_list_sum_eq_of_le_nsmul hu.nonneg hg ((le_abs_self g).trans hn)
  refine ⟨xs.attach.map fun ⟨x, hx⟩ ↦ ⟨x, (hmem x hx).1, (hmem x hx).2⟩, ?_⟩
  rw [List.map_map]
  have hmap : List.map (val ∘ fun x : {x // x ∈ xs} ↦
      (⟨x.val, (hmem x.val x.property).1,
          (hmem x.val x.property).2⟩ : UnitIntervalPseudoMV G u)) xs.attach = xs := by
    simpa only [Function.comp_def] using xs.attach_map_subtype_val
  rw [hmap, hsum]

end UnitIntervalPseudoMV

namespace PseudoMVAlgebra.UniversalGroup

/-- The universal unital $\ell$-group extension `UniversalGroup.liftUnitalHom φ` of a pseudo
MV-algebra homomorphism `φ : PseudoMVHom M (UnitIntervalPseudoMV H v)` is injective if and only if
`φ` is injective. -/
theorem liftUnitalHom_injective_iff
    {M H : Type*} [PseudoMVAlgebra M] [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]
    {v : H} [Fact (0 ≤ v)] (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) :
    Function.Injective (liftUnitalHom φ) ↔ Function.Injective φ := by
  set f := liftUnitalHom φ
  refine ⟨fun hinj x y hxy ↦ ?_, fun hinj ↦ ?_⟩
  · apply EquivLike.injective (PseudoMVAlgebra.universalUnitIntervalEquiv M)
    apply UnitIntervalPseudoMV.ext
    apply hinj
    rw [liftUnitalHom_universalUnitIntervalEquiv,
      liftUnitalHom_universalUnitIntervalEquiv, hxy]
  · rw [injective_iff_map_eq_zero]
    intro g hg
    have hp0 : f g⁺ = 0 := by
      rw [LatticeHomClass.map_posPart f g, hg, posPart_zero]
    have hn0 : f g⁻ = 0 := by
      rw [LatticeHomClass.map_negPart f g, hg, negPart_zero]
    have hcone : ∀ {a : GoodSeq M}, f (ofGoodSeq a) = 0 → a = 0 := fun {a} ha0 ↦ by
      rw [liftUnitalHom_ofGoodSeq] at ha0
      obtain ⟨N, hN⟩ := a.exists_eq_zero_ge
      apply GoodSeq.ext
      intro i
      let m := max N (i + 1)
      have hm : ∀ j : ℕ, m ≤ j → a j = 0 :=
        fun j hj ↦ hN j ((le_max_left N (i + 1)).trans hj)
      rw [evalGoodSeq_eq_sum_of_eq_zero_ge _ hm] at ha0
      have hzero := UnitIntervalPseudoMV.eq_zero_of_list_sum_eq_zero
        (fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          exact (φ (a j)).val_nonneg)
        ha0 ((φ (a i)).val)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i)
          (le_max_right N (i + 1))), rfl⟩)
      rw [GoodSeq.zero_apply]
      exact hinj (UnitIntervalPseudoMV.ext
        (hzero.trans (by rw [map_zero, UnitIntervalPseudoMV.val_zero])))
    obtain ⟨ap, hap⟩ := nonneg_iff_exists_ofGoodSeq.mp (posPart_nonneg g)
    obtain ⟨an, han⟩ := nonneg_iff_exists_ofGoodSeq.mp (negPart_nonneg g)
    have hap0 : ap = 0 := hcone (hap.symm ▸ hp0)
    have han0 : an = 0 := hcone (han.symm ▸ hn0)
    rw [← posPart_sub_negPart g, ← hap, ← han, hap0, han0, map_zero, sub_zero]

end PseudoMVAlgebra.UniversalGroup

end PositiveConeGeneration

section GroupReconstruction

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- Bijectivity of the canonical evaluation homomorphism from
`UniversalGroup (UnitIntervalPseudoMV G u)` onto `G` when `hu : Order.IsStrongOrderUnit u`. -/
theorem liftUnitalHom_id_bijective (hu : Order.IsStrongOrderUnit u) :
    Function.Bijective
      (PseudoMVAlgebra.UniversalGroup.liftUnitalHom
        (PseudoMVHom.id (UnitIntervalPseudoMV G u))) := by
  set ε := PseudoMVAlgebra.UniversalGroup.liftUnitalHom
    (PseudoMVHom.id (UnitIntervalPseudoMV G u))
  refine ⟨(PseudoMVAlgebra.UniversalGroup.liftUnitalHom_injective_iff _).mpr
    Function.injective_id, ?_⟩
  · intro g
    have hcone_surj : ∀ {p : G}, 0 ≤ p →
        ∃ a : PseudoMVAlgebra.GoodSeq (UnitIntervalPseudoMV G u),
          ε (PseudoMVAlgebra.UniversalGroup.ofGoodSeq a) = p := fun {p} hp ↦ by
      obtain ⟨l, hl⟩ := exists_list_map_val_sum_eq hu hp
      refine ⟨(l.map PseudoMVAlgebra.GoodSeq.single).sum, ?_⟩
      have hmap : ∀ xs : List (UnitIntervalPseudoMV G u),
          ε (PseudoMVAlgebra.UniversalGroup.ofGoodSeq
            (xs.map PseudoMVAlgebra.GoodSeq.single).sum) = (xs.map val).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, map_add, map_add, ih,
            PseudoMVAlgebra.UniversalGroup.liftUnitalHom_ofGoodSeq,
            PseudoMVAlgebra.UniversalGroup.evalGoodSeq_single, PseudoMVHom.id_apply,
            List.map_cons, List.sum_cons]
      rw [hmap l, hl]
    obtain ⟨ap, hap⟩ := hcone_surj (posPart_nonneg g)
    obtain ⟨an, han⟩ := hcone_surj (negPart_nonneg g)
    refine ⟨PseudoMVAlgebra.UniversalGroup.ofGoodSeq ap -
      PseudoMVAlgebra.UniversalGroup.ofGoodSeq an, ?_⟩
    rw [map_sub, hap, han, posPart_sub_negPart]

/-- Canonical reconstruction isomorphism identifying the universal unital $\ell$-group of
`UnitIntervalPseudoMV G u` with `(G, u)` whenever `hu : Order.IsStrongOrderUnit u`. -/
noncomputable def universalGroupEquiv (hu : Order.IsStrongOrderUnit u) :
    UnitalOrderAddMonoidIso (PseudoMVAlgebra.UniversalGroup (UnitIntervalPseudoMV G u)) G
      (PseudoMVAlgebra.universalUnit (UnitIntervalPseudoMV G u)) u where
  toOrderAddMonoidIso :=
    LatticeAddMonoidHom.toOrderAddMonoidIso
      (PseudoMVAlgebra.UniversalGroup.liftUnitalHom
        (PseudoMVHom.id (UnitIntervalPseudoMV G u))).toLatticeAddMonoidHom
      (liftUnitalHom_id_bijective hu)
  map_unit' :=
    (PseudoMVAlgebra.UniversalGroup.liftUnitalHom
      (PseudoMVHom.id (UnitIntervalPseudoMV G u))).map_unit

/-- Evaluation of `universalGroupEquiv hu` agrees with the canonical evaluation homomorphism. -/
@[simp, grind =]
lemma universalGroupEquiv_apply (hu : Order.IsStrongOrderUnit u)
    (g : PseudoMVAlgebra.UniversalGroup (UnitIntervalPseudoMV G u)) :
    universalGroupEquiv hu g =
      PseudoMVAlgebra.UniversalGroup.liftUnitalHom
        (PseudoMVHom.id (UnitIntervalPseudoMV G u)) g := rfl

/-- Definitional coercion of `universalGroupEquiv hu` to the canonical evaluation homomorphism. -/
lemma universalGroupEquiv_def (hu : Order.IsStrongOrderUnit u) :
    ⇑(universalGroupEquiv hu) =
      ⇑(PseudoMVAlgebra.UniversalGroup.liftUnitalHom
        (PseudoMVHom.id (UnitIntervalPseudoMV G u))) := rfl

/-- Inverse evaluation of `universalGroupEquiv hu` on `x.val` for `x : UnitIntervalPseudoMV G u`. -/
@[simp, grind =]
lemma universalGroupEquiv_symm_val (hu : Order.IsStrongOrderUnit u)
    (x : UnitIntervalPseudoMV G u) :
    (universalGroupEquiv hu).symm x.val =
      PseudoMVAlgebra.UniversalGroup.ofGoodSeq (PseudoMVAlgebra.GoodSeq.single x) := by
  apply (EquivLike.injective (universalGroupEquiv hu))
  rw [(universalGroupEquiv hu).apply_symm_apply, universalGroupEquiv_apply,
    PseudoMVAlgebra.UniversalGroup.liftUnitalHom_ofGoodSeq,
    PseudoMVAlgebra.UniversalGroup.evalGoodSeq_single, PseudoMVHom.id_apply]

end UnitIntervalPseudoMV

end GroupReconstruction

section MorphismLifting

namespace UnitIntervalPseudoMV

variable {G₁ G₂ : Type*}
  [AddGroup G₁] [Lattice G₁] [AddLeftMono G₁] [AddRightMono G₁] {u₁ : G₁} [Fact (0 ≤ u₁)]
  [AddGroup G₂] [Lattice G₂] [AddLeftMono G₂] [AddRightMono G₂] {u₂ : G₂} [Fact (0 ≤ u₂)]

/-- Unique extension of a pseudo MV-algebra homomorphism
`φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)` to a unital
$\ell$-group homomorphism `UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂` when
`hu₁ : Order.IsStrongOrderUnit u₁`. -/
noncomputable def liftUnitalHom (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂ :=
  (PseudoMVAlgebra.UniversalGroup.liftUnitalHom φ).comp
    (universalGroupEquiv hu₁).symm.toUnitalLatticeAddMonoidHom

/-- Evaluation of `liftUnitalHom hu₁ φ` on the unit interval recovers `φ`. -/
@[simp, grind =]
lemma liftUnitalHom_val (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂))
    (x : UnitIntervalPseudoMV G₁ u₁) :
    liftUnitalHom hu₁ φ x.val = (φ x).val := by
  dsimp only [liftUnitalHom, UnitalLatticeAddMonoidHom.comp_apply,
    UnitalOrderAddMonoidIso.toUnitalLatticeAddMonoidHom_apply]
  rw [universalGroupEquiv_symm_val, PseudoMVAlgebra.UniversalGroup.liftUnitalHom_ofGoodSeq,
    PseudoMVAlgebra.UniversalGroup.evalGoodSeq_single]

/-- Definitional unfolding of `liftUnitalHom hu₁ φ`. -/
lemma liftUnitalHom_def (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    liftUnitalHom hu₁ φ =
      (PseudoMVAlgebra.UniversalGroup.liftUnitalHom φ).comp
        (universalGroupEquiv hu₁).symm.toUnitalLatticeAddMonoidHom := rfl

/-- Restricting `liftUnitalHom hu₁ φ` back to the unit interval recovers `φ`. -/
@[simp, grind =]
lemma mapHom_liftUnitalHom (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    mapHom (liftUnitalHom hu₁ φ) = φ :=
  PseudoMVHom.ext fun x ↦ ext (liftUnitalHom_val hu₁ φ x)

/-- Two unital $\ell$-group homomorphisms out of `(G₁, u₁)` (`Order.IsStrongOrderUnit u₁`) agree if
they induce the same `PseudoMVHom` on `UnitIntervalPseudoMV G₁ u₁`. -/
theorem unitalLatticeAddMonoidHom_ext_of_mapHom (hu₁ : Order.IsStrongOrderUnit u₁)
    {f₁ f₂ : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂} (h : mapHom f₁ = mapHom f₂) :
    f₁ = f₂ := by
  have hcone : ∀ {p : G₁}, 0 ≤ p → f₁ p = f₂ p := fun {p} hp ↦ by
    obtain ⟨l, rfl⟩ := exists_list_map_val_sum_eq hu₁ hp
    clear hp
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx : f₁ x.val = f₂ x.val :=
        congr_arg val (DFunLike.congr_fun h x)
      rw [List.map_cons, List.sum_cons, map_add, map_add, hx, ih]
  ext g
  rw [← posPart_sub_negPart g, map_sub, map_sub, hcone (posPart_nonneg g),
    hcone (negPart_nonneg g)]

/-- Uniqueness of `liftUnitalHom hu₁ φ`. -/
theorem liftUnitalHom_unique (hu₁ : Order.IsStrongOrderUnit u₁)
    {φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)}
    {f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂} (hf : mapHom f = φ) :
    f = liftUnitalHom hu₁ φ :=
  unitalLatticeAddMonoidHom_ext_of_mapHom hu₁ (hf.trans (mapHom_liftUnitalHom hu₁ φ).symm)

/-- Lifting the unit-interval restriction `mapHom f` recovers `f`. -/
@[simp, grind =]
lemma liftUnitalHom_mapHom (hu₁ : Order.IsStrongOrderUnit u₁)
    (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    liftUnitalHom hu₁ (mapHom f) = f :=
  (liftUnitalHom_unique hu₁ rfl).symm

/-- Full-and-faithful hom-set bijection between unital $\ell$-group homomorphisms
`(G₁, u₁) → (G₂, u₂)` and pseudo MV-algebra homomorphisms $\Gamma(G_1, u_1) \to \Gamma(G_2, u_2)$
whenever `hu₁ : Order.IsStrongOrderUnit u₁`. -/
noncomputable def unitalHomEquiv (hu₁ : Order.IsStrongOrderUnit u₁) :
    UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂ ≃
      PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) where
  toFun := mapHom
  invFun := liftUnitalHom hu₁
  left_inv := liftUnitalHom_mapHom hu₁
  right_inv := mapHom_liftUnitalHom hu₁

/-- Forward application of `unitalHomEquiv hu₁` is `mapHom`. -/
@[simp, grind =]
lemma unitalHomEquiv_apply (hu₁ : Order.IsStrongOrderUnit u₁)
    (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    unitalHomEquiv hu₁ f = mapHom f := rfl

/-- Inverse application of `unitalHomEquiv hu₁` is `liftUnitalHom hu₁`. -/
@[simp, grind =]
lemma unitalHomEquiv_symm_apply (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    (unitalHomEquiv hu₁).symm φ = liftUnitalHom hu₁ φ := rfl

/-- Definitional coercion of `unitalHomEquiv hu₁` to `mapHom`. -/
lemma unitalHomEquiv_def (hu₁ : Order.IsStrongOrderUnit u₁) :
    ⇑(unitalHomEquiv (G₂ := G₂) (u₂ := u₂) hu₁) = mapHom := rfl

/-- When `hu₁ : Order.IsStrongOrderUnit u₁`, the lifted unital $\ell$-group homomorphism
`liftUnitalHom hu₁ φ` is injective if and only if `φ` is injective. -/
theorem liftUnitalHom_injective_iff (hu₁ : Order.IsStrongOrderUnit u₁)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    Function.Injective (liftUnitalHom hu₁ φ) ↔ Function.Injective φ := by
  set e := (universalGroupEquiv hu₁).symm
  have hcomp : ⇑(liftUnitalHom hu₁ φ) =
      ⇑(PseudoMVAlgebra.UniversalGroup.liftUnitalHom φ) ∘ ⇑e := rfl
  rw [hcomp, ← PseudoMVAlgebra.UniversalGroup.liftUnitalHom_injective_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ h.comp (EquivLike.injective e)⟩
  obtain ⟨a, rfl⟩ := EquivLike.surjective e x
  obtain ⟨b, rfl⟩ := EquivLike.surjective e y
  exact congr_arg e (h hxy)

/-- When `hu₁ : Order.IsStrongOrderUnit u₁`, `mapHom f` is injective on `UnitIntervalPseudoMV G₁ u₁`
if and only if the unital $\ell$-group homomorphism `f` is injective on `G₁`. -/
theorem mapHom_injective_iff (hu₁ : Order.IsStrongOrderUnit u₁)
    (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    Function.Injective (mapHom f) ↔ Function.Injective f := by
  rw [← liftUnitalHom_injective_iff hu₁ (mapHom f), liftUnitalHom_mapHom]

/-- Every surjective unital $\ell$-group homomorphism restricts to a surjective homomorphism
between unit-interval pseudo MV-algebras. -/
theorem mapHom_surjective_of_surjective {f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂}
    (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) := by
  intro y
  obtain ⟨g, hg⟩ := hf y.val
  refine ⟨⟨(g ⊔ 0) ⊓ u₁, le_inf le_sup_right Fact.out, inf_le_right⟩, ext ?_⟩
  rw [val_mapHom_apply, map_inf, map_sup, map_zero, f.map_unit, hg,
    sup_eq_left.mpr y.val_nonneg, inf_eq_left.mpr y.val_le_unit]

/-- Under `hu₂ : Order.IsStrongOrderUnit u₂`, `mapHom f` is surjective onto
`UnitIntervalPseudoMV G₂ u₂`
if and only if `f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂` is surjective onto `G₂`. -/
theorem mapHom_surjective_iff (hu₂ : Order.IsStrongOrderUnit u₂)
    (f : UnitalLatticeAddMonoidHom G₁ G₂ u₁ u₂) :
    Function.Surjective (mapHom f) ↔ Function.Surjective f := by
  refine ⟨fun hsurj g ↦ ?_, mapHom_surjective_of_surjective⟩
  have hcone : ∀ {p : G₂}, 0 ≤ p → ∃ a : G₁, f a = p := fun {p} hp ↦ by
    obtain ⟨l, rfl⟩ := exists_list_map_val_sum_eq hu₂ hp
    clear hp
    induction l with
    | nil => exact ⟨0, map_zero f⟩
    | cons y l ih =>
      obtain ⟨x, hx⟩ := hsurj y
      obtain ⟨a, ha⟩ := ih
      refine ⟨x.val + a, ?_⟩
      rw [List.map_cons, List.sum_cons, map_add, ← val_mapHom_apply, hx, ha]
  obtain ⟨ap, hap⟩ := hcone (posPart_nonneg g)
  obtain ⟨an, han⟩ := hcone (negPart_nonneg g)
  exact ⟨ap - an, by rw [map_sub, hap, han, posPart_sub_negPart]⟩

/-- When `u₁` and `u₂` are strong order units, `liftUnitalHom hu₁ φ` is surjective if and only if
`φ` is surjective. -/
theorem liftUnitalHom_surjective_iff (hu₁ : Order.IsStrongOrderUnit u₁)
    (hu₂ : Order.IsStrongOrderUnit u₂)
    (φ : PseudoMVHom (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    Function.Surjective (liftUnitalHom hu₁ φ) ↔ Function.Surjective φ := by
  rw [← mapHom_surjective_iff hu₂, mapHom_liftUnitalHom]

end UnitIntervalPseudoMV

end MorphismLifting

section EquivLifting

namespace UnitIntervalPseudoMV

variable {G₁ G₂ : Type*}
  [AddGroup G₁] [Lattice G₁] [AddLeftMono G₁] [AddRightMono G₁] {u₁ : G₁} [Fact (0 ≤ u₁)]
  [AddGroup G₂] [Lattice G₂] [AddLeftMono G₂] [AddRightMono G₂] {u₂ : G₂} [Fact (0 ≤ u₂)]

/-- Unique lifting of a pseudo MV-algebra isomorphism
`e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)` to a unital
$\ell$-group isomorphism `UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂` when `u₁` and `u₂` are strong order
units. -/
noncomputable def liftUnitalEquiv (hu₁ : Order.IsStrongOrderUnit u₁)
    (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂ :=
  let f := liftUnitalHom hu₁ e.toPseudoMVHom
  let g := liftUnitalHom hu₂ e.symm.toPseudoMVHom
  have hgf : g.comp f = UnitalLatticeAddMonoidHom.id G₁ u₁ :=
    unitalLatticeAddMonoidHom_ext_of_mapHom hu₁ <| by
      rw [mapHom_comp, mapHom_liftUnitalHom, mapHom_liftUnitalHom, mapHom_id]
      exact PseudoMVHom.ext e.symm_apply_apply
  have hfg : f.comp g = UnitalLatticeAddMonoidHom.id G₂ u₂ :=
    unitalLatticeAddMonoidHom_ext_of_mapHom hu₂ <| by
      rw [mapHom_comp, mapHom_liftUnitalHom, mapHom_liftUnitalHom, mapHom_id]
      exact PseudoMVHom.ext e.apply_symm_apply
  { toOrderAddMonoidIso :=
      { toAddEquiv :=
          { toFun := f
            invFun := g
            left_inv x := DFunLike.congr_fun hgf x
            right_inv y := DFunLike.congr_fun hfg y
            map_add' := map_add f }
        map_le_map_iff' {a b} :=
          ⟨fun h ↦ by
            have h' := OrderHomClass.mono g h
            rwa [← UnitalLatticeAddMonoidHom.comp_apply, ← UnitalLatticeAddMonoidHom.comp_apply,
              hgf, UnitalLatticeAddMonoidHom.id_apply, UnitalLatticeAddMonoidHom.id_apply] at h',
           fun h ↦ OrderHomClass.mono f h⟩ }
    map_unit' := f.map_unit }

/-- Evaluation of `liftUnitalEquiv hu₁ hu₂ e` on the unit interval recovers `e`. -/
@[simp, grind =]
lemma liftUnitalEquiv_val (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂))
    (x : UnitIntervalPseudoMV G₁ u₁) :
    liftUnitalEquiv hu₁ hu₂ e x.val = (e x).val :=
  liftUnitalHom_val hu₁ e.toPseudoMVHom x

/-- Inverse evaluation of `liftUnitalEquiv hu₁ hu₂ e` on the codomain unit interval recovers
`e.symm`. -/
@[simp, grind =]
lemma liftUnitalEquiv_symm_val (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂))
    (y : UnitIntervalPseudoMV G₂ u₂) :
    (liftUnitalEquiv hu₁ hu₂ e).symm y.val = (e.symm y).val :=
  liftUnitalHom_val hu₂ e.symm.toPseudoMVHom y

/-- Definitional coercion of `liftUnitalEquiv hu₁ hu₂ e` to
`liftUnitalHom hu₁ e.toPseudoMVHom`. -/
lemma liftUnitalEquiv_def (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    ⇑(liftUnitalEquiv hu₁ hu₂ e) = ⇑(liftUnitalHom hu₁ e.toPseudoMVHom) := rfl

/-- Restricting `liftUnitalEquiv hu₁ hu₂ e` back to the unit interval recovers `e`. -/
@[simp, grind =]
lemma mapEquiv_liftUnitalEquiv (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    mapEquiv (liftUnitalEquiv hu₁ hu₂ e) = e :=
  PseudoMVEquiv.ext fun x ↦ ext (liftUnitalEquiv_val hu₁ hu₂ e x)

/-- Lifting the unit-interval isomorphism `mapEquiv e` recovers `e`. -/
@[simp, grind =]
lemma liftUnitalEquiv_mapEquiv (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    liftUnitalEquiv hu₁ hu₂ (mapEquiv e) = e := by
  ext x
  rw [congr_fun (liftUnitalEquiv_def hu₁ hu₂ (mapEquiv e)) x,
    toPseudoMVHom_mapEquiv, liftUnitalHom_mapHom]
  rfl

/-- Bijection between unital $\ell$-group isomorphisms `(G₁, u₁) ≃ (G₂, u₂)` and pseudo MV-algebra
isomorphisms $\Gamma(G_1, u_1) \simeq \Gamma(G_2, u_2)$ when `u₁` and `u₂` are strong order
units. -/
noncomputable def unitalEquivEquiv (hu₁ : Order.IsStrongOrderUnit u₁)
    (hu₂ : Order.IsStrongOrderUnit u₂) :
    UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂ ≃
      PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂) where
  toFun := mapEquiv
  invFun := liftUnitalEquiv hu₁ hu₂
  left_inv := liftUnitalEquiv_mapEquiv hu₁ hu₂
  right_inv := mapEquiv_liftUnitalEquiv hu₁ hu₂

/-- Forward application of `unitalEquivEquiv hu₁ hu₂` is `mapEquiv`. -/
@[simp, grind =]
lemma unitalEquivEquiv_apply (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : UnitalOrderAddMonoidIso G₁ G₂ u₁ u₂) :
    unitalEquivEquiv hu₁ hu₂ e = mapEquiv e := rfl

/-- Inverse application of `unitalEquivEquiv hu₁ hu₂` is `liftUnitalEquiv hu₁ hu₂`. -/
@[simp, grind =]
lemma unitalEquivEquiv_symm_apply (hu₁ : Order.IsStrongOrderUnit u₁)
    (hu₂ : Order.IsStrongOrderUnit u₂)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV G₁ u₁) (UnitIntervalPseudoMV G₂ u₂)) :
    (unitalEquivEquiv hu₁ hu₂).symm e = liftUnitalEquiv hu₁ hu₂ e := rfl

/-- Definitional coercion of `unitalEquivEquiv hu₁ hu₂` to `mapEquiv`. -/
lemma unitalEquivEquiv_def (hu₁ : Order.IsStrongOrderUnit u₁) (hu₂ : Order.IsStrongOrderUnit u₂) :
    ⇑(unitalEquivEquiv hu₁ hu₂) = mapEquiv := rfl

end UnitIntervalPseudoMV

end EquivLifting
