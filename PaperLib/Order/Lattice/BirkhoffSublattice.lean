module

public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Order.Sublattice

import Mathlib.Tactic.FinCases

/-!
# Birkhoff's Forbidden-Sublattice Theorems and Product Complementation

This module develops Birkhoff's $N_5$ and $M_3$ forbidden-sublattice characterizations of modular
and distributive lattices, together with the componentwise characterization of complementedness in
binary and indexed direct products of bounded lattices:

1. **Birkhoff's $N_5$ characterization of modularity**:
   - `IsModularLattice.not_injective_latticeHom_pentagonN5`,
     `IsModularLattice.isEmpty_latticeHom_pentagonN5`,
     `IsModularLattice.iff_isEmpty_latticeHom_pentagonN5`, and
     `IsModularLattice.iff_not_exists_sublattice_pentagonN5`: a lattice $L$ is modular if and
     only if it admits no injective `LatticeHom PentagonN5 L` (equivalently, no sublattice
     order-isomorphic to $\mathcal{N}_5$).
2. **Birkhoff's $N_5$--$M_3$ characterization of distributivity**:
   - `ModularM.not_distrib_le_sup_inf`: $\mathcal{M}_3$ fails the distributive inequality
     $(x \sqcup y) \sqcap (x \sqcup z) \le x \sqcup (y \sqcap z)$.
   - `Order.birkhoff_distrib_iff_isEmpty_latticeHom` and
     `Order.birkhoff_distrib_iff_not_exists_sublattice`: a lattice $L$ satisfies the distributive
     law if and only if it admits neither an injective `LatticeHom PentagonN5 L` nor an injective
     `LatticeHom (ModularM (Fin 3)) L` (equivalently, no sublattice order-isomorphic to
     $\mathcal{N}_5$ or $\mathcal{M}_3$).
3. **Complementation in direct products**:
   - `Prod.complementedLattice_iff` and `Pi.complementedLattice_iff`: a binary or indexed direct
     product of bounded lattices is complemented if and only if each factor is complemented.
4. **Nontriviality and separation witnesses**:
   - `PentagonN5` embeds into itself and fails modularity; `ModularM (Fin 3)` is modular yet embeds
     into itself and fails distributivity; `Bool × Bool` is distributive and complemented.

## Main declarations

- `IsModularLattice.not_injective_latticeHom_pentagonN5`,
  `IsModularLattice.isEmpty_latticeHom_pentagonN5`,
  `IsModularLattice.exists_latticeHom_pentagonN5`,
  `IsModularLattice.iff_isEmpty_latticeHom_pentagonN5`,
  `IsModularLattice.iff_not_exists_sublattice_pentagonN5`
- `Order.not_injective_latticeHom_modularM_fin_three`,
  `Order.exists_latticeHom_modularM_fin_three_of_not_distrib`,
  `Order.birkhoff_distrib_iff_isEmpty_latticeHom`,
  `Order.birkhoff_distrib_iff_not_exists_sublattice`
- `Prod.complementedLattice_iff`, `Pi.complementedLattice_iff`
- `Order.birkhoff_modular_separation_witness`, `Order.birkhoff_distrib_witness_bool_prod`

## References

* Muneeba Mansha, Sarfraz Ahmad, *On Some Properties of LCM-Lattices of Edge Ideals of k-Uniform
  Hypergraphs*, arXiv:2605.13617 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BirkhoffModularity

private def rangeSublattice {A L : Type*} [Lattice A] [Lattice L] (f : LatticeHom A L) :
    Sublattice L where
  carrier := Set.range f
  supClosed' := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, map_sup f x y⟩
  infClosed' := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, map_inf f x y⟩

private noncomputable def rangeSublatticeOrderIso {A L : Type*} [Lattice A] [Lattice L]
    (f : LatticeHom A L) (hf : Function.Injective f) :
    rangeSublattice f ≃o A where
  toEquiv := (Equiv.ofInjective f hf).symm
  map_rel_iff' {x y} := by
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    have hx : (Equiv.ofInjective f hf).symm ⟨x.val, x.property⟩ = u :=
      (Equiv.ofInjective f hf).injective (Subtype.ext (by simp [hu]))
    have hy : (Equiv.ofInjective f hf).symm ⟨y.val, y.property⟩ = v :=
      (Equiv.ofInjective f hf).injective (Subtype.ext (by simp [hv]))
    change (Equiv.ofInjective f hf).symm ⟨x.val, x.property⟩ ≤
        (Equiv.ofInjective f hf).symm ⟨y.val, y.property⟩ ↔ (x : L) ≤ (y : L)
    rw [hx, hy, ← hu, ← hv]
    exact ⟨fun h ↦ OrderHomClass.mono f h, fun h ↦ by
      rw [← inf_eq_left]
      apply hf
      rw [map_inf, inf_eq_left.mpr h]⟩

private lemma exists_latticeHom_of_sublattice_orderIso {A L : Type*} [Lattice A] [Lattice L]
    (S : Sublattice L) (e : S ≃o A) :
    ∃ f : LatticeHom A L, Function.Injective f :=
  ⟨S.subtype.comp e.symm.toLatticeHom,
    Subtype.coe_injective.comp e.symm.injective⟩

/-- No modular lattice admits an injective lattice homomorphism from `PentagonN5`. -/
theorem IsModularLattice.not_injective_latticeHom_pentagonN5 {L : Type*} [Lattice L]
    [IsModularLattice L] (f : LatticeHom PentagonN5 L) : ¬ Function.Injective f := by
  intro hf
  have hle : (PentagonN5.a : PentagonN5) ≤ PentagonN5.b := rfl
  have hmod : (f PentagonN5.a ⊔ f PentagonN5.c) ⊓ f PentagonN5.b =
      f PentagonN5.a ⊔ (f PentagonN5.c ⊓ f PentagonN5.b) :=
    sup_inf_assoc_of_le (f PentagonN5.c) (OrderHomClass.mono f hle)
  rw [← map_sup, ← map_inf, ← map_inf, ← map_sup] at hmod
  exact PentagonN5.noConfusion (hf hmod).symm

/-- In any modular lattice, `{f : LatticeHom PentagonN5 L // Function.Injective f}` is empty. -/
theorem IsModularLattice.isEmpty_latticeHom_pentagonN5 (L : Type*) [Lattice L]
    [IsModularLattice L] :
    IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f} :=
  ⟨fun ⟨f, hf⟩ ↦ IsModularLattice.not_injective_latticeHom_pentagonN5 f hf⟩

private def pentagonMapFun {L : Type*} (bot₀ a₀ b₀ c₀ top₀ : L) : PentagonN5 → L
  | .bot => bot₀
  | .a => a₀
  | .b => b₀
  | .c => c₀
  | .top => top₀

private lemma pentagonMapFun_inj {L : Type*} [Lattice L] {bot₀ a₀ b₀ c₀ top₀ : L}
    (hba : bot₀ ≤ a₀) (hab : a₀ < b₀) (hbt : b₀ ≤ top₀)
    (hbc : bot₀ ≤ c₀) (hct : c₀ ≤ top₀)
    (hac_sup : a₀ ⊔ c₀ = top₀) (hbc_inf : b₀ ⊓ c₀ = bot₀) :
    Function.Injective (pentagonMapFun bot₀ a₀ b₀ c₀ top₀) := by
  have hac_inf : a₀ ⊓ c₀ = bot₀ :=
    le_antisymm (hbc_inf ▸ inf_le_inf_right c₀ hab.le) (le_inf hba hbc)
  have hbc_sup : b₀ ⊔ c₀ = top₀ :=
    le_antisymm (sup_le hbt hct) (hac_sup ▸ sup_le_sup_right hab.le c₀)
  have h_a_ne_bot : a₀ ≠ bot₀ := fun h ↦ by
    have hc_top : c₀ = top₀ := by
      rw [← hac_sup, h, sup_eq_right.mpr hbc]
    have hb_bot : b₀ = bot₀ := by
      rw [← hbc_inf, hc_top, inf_eq_left.mpr hbt]
    exact hab.ne (h.trans hb_bot.symm)
  have h_b_ne_top : b₀ ≠ top₀ := fun h ↦ by
    have h1 : c₀ ≤ b₀ := hct.trans h.symm.le
    have h2 : bot₀ = c₀ := hbc_inf.symm.trans (inf_eq_right.mpr h1)
    have h3 : top₀ = a₀ := hac_sup.symm.trans (sup_eq_left.mpr (h2 ▸ hba))
    exact hab.ne (h3.symm.trans h.symm)
  have h_c_ne_bot : c₀ ≠ bot₀ := fun h ↦ by
    have h1 : top₀ = a₀ := hac_sup.symm.trans (sup_eq_left.mpr (h ▸ hba))
    exact h_b_ne_top (le_antisymm hbt (h1.symm ▸ hab.le))
  have h_c_ne_top : c₀ ≠ top₀ := fun h ↦ by
    have h1 : bot₀ = b₀ := hbc_inf.symm.trans (inf_eq_left.mpr (h.symm ▸ hbt))
    exact h_a_ne_bot (le_antisymm (hab.le.trans h1.symm.le) hba)
  have h_a_ne_c : a₀ ≠ c₀ := fun h ↦ h_a_ne_bot (hac_inf.symm.trans (h ▸ inf_idem c₀)).symm
  have h_b_ne_c : b₀ ≠ c₀ := fun h ↦ h_b_ne_top (hbc_sup.symm.trans (h ▸ sup_idem c₀)).symm
  have h_bot_ne_top : bot₀ ≠ top₀ := fun h ↦
    hab.ne (le_antisymm hab.le (hbt.trans (h.symm.trans_le hba)))
  intro x y hxy
  cases x <;> cases y <;> simp only [pentagonMapFun] at hxy
  all_goals first
    | rfl
    | exact absurd hxy h_a_ne_bot
    | exact absurd hxy.symm h_a_ne_bot
    | exact absurd hxy (hab.trans_le hbt).ne
    | exact absurd hxy.symm (hab.trans_le hbt).ne
    | exact absurd hxy (hba.trans_lt hab).ne
    | exact absurd hxy.symm (hba.trans_lt hab).ne
    | exact absurd hxy h_b_ne_top
    | exact absurd hxy.symm h_b_ne_top
    | exact absurd hxy h_c_ne_bot
    | exact absurd hxy.symm h_c_ne_bot
    | exact absurd hxy h_c_ne_top
    | exact absurd hxy.symm h_c_ne_top
    | exact absurd hxy hab.ne
    | exact absurd hxy.symm hab.ne
    | exact absurd hxy h_a_ne_c
    | exact absurd hxy.symm h_a_ne_c
    | exact absurd hxy h_b_ne_c
    | exact absurd hxy.symm h_b_ne_c
    | exact absurd hxy h_bot_ne_top
    | exact absurd hxy.symm h_bot_ne_top

private def pentagonLatticeHom {L : Type*} [Lattice L] (bot₀ a₀ b₀ c₀ top₀ : L)
    (hba : bot₀ ≤ a₀) (hab : a₀ ≤ b₀) (hbt : b₀ ≤ top₀)
    (hbc : bot₀ ≤ c₀) (hct : c₀ ≤ top₀)
    (hac_sup : a₀ ⊔ c₀ = top₀) (hbc_inf : b₀ ⊓ c₀ = bot₀) :
    LatticeHom PentagonN5 L where
  toFun := pentagonMapFun bot₀ a₀ b₀ c₀ top₀
  map_sup' u v := by
    have hbc_sup : b₀ ⊔ c₀ = top₀ :=
      le_antisymm (sup_le hbt hct) (hac_sup ▸ sup_le_sup_right hab c₀)
    cases u <;> cases v <;> simp only [pentagonMapFun]
    all_goals first
      | exact (sup_idem _).symm
      | exact (sup_eq_right.mpr hba).symm
      | exact (sup_eq_left.mpr hba).symm
      | exact (sup_eq_right.mpr (hba.trans hab)).symm
      | exact (sup_eq_left.mpr (hba.trans hab)).symm
      | exact (sup_eq_right.mpr hbc).symm
      | exact (sup_eq_left.mpr hbc).symm
      | exact (sup_eq_right.mpr (hbc.trans hct)).symm
      | exact (sup_eq_left.mpr (hbc.trans hct)).symm
      | exact (sup_eq_right.mpr hab).symm
      | exact (sup_eq_left.mpr hab).symm
      | exact (sup_eq_right.mpr (hab.trans hbt)).symm
      | exact (sup_eq_left.mpr (hab.trans hbt)).symm
      | exact (sup_eq_right.mpr hbt).symm
      | exact (sup_eq_left.mpr hbt).symm
      | exact (sup_eq_right.mpr hct).symm
      | exact (sup_eq_left.mpr hct).symm
      | exact hac_sup.symm
      | exact (sup_comm c₀ a₀ ▸ hac_sup.symm)
      | exact hbc_sup.symm
      | exact (sup_comm c₀ b₀ ▸ hbc_sup.symm)
  map_inf' u v := by
    have hac_inf : a₀ ⊓ c₀ = bot₀ :=
      le_antisymm (hbc_inf ▸ inf_le_inf_right c₀ hab) (le_inf hba hbc)
    cases u <;> cases v <;> simp only [pentagonMapFun]
    all_goals first
      | exact (inf_idem _).symm
      | exact (inf_eq_left.mpr hba).symm
      | exact (inf_eq_right.mpr hba).symm
      | exact (inf_eq_left.mpr (hba.trans hab)).symm
      | exact (inf_eq_right.mpr (hba.trans hab)).symm
      | exact (inf_eq_left.mpr hbc).symm
      | exact (inf_eq_right.mpr hbc).symm
      | exact (inf_eq_left.mpr (hbc.trans hct)).symm
      | exact (inf_eq_right.mpr (hbc.trans hct)).symm
      | exact (inf_eq_left.mpr hab).symm
      | exact (inf_eq_right.mpr hab).symm
      | exact (inf_eq_left.mpr (hab.trans hbt)).symm
      | exact (inf_eq_right.mpr (hab.trans hbt)).symm
      | exact (inf_eq_left.mpr hbt).symm
      | exact (inf_eq_right.mpr hbt).symm
      | exact (inf_eq_left.mpr hct).symm
      | exact (inf_eq_right.mpr hct).symm
      | exact hac_inf.symm
      | exact (inf_comm c₀ a₀ ▸ hac_inf.symm)
      | exact hbc_inf.symm
      | exact (inf_comm c₀ b₀ ▸ hbc_inf.symm)

/-- Any non-modular lattice admits an injective lattice homomorphism from `PentagonN5`. -/
theorem IsModularLattice.exists_latticeHom_pentagonN5 {L : Type*} [Lattice L]
    (hL : ¬ IsModularLattice L) :
    ∃ f : LatticeHom PentagonN5 L, Function.Injective f := by
  have hex : ∃ x y z : L, x ≤ z ∧ ¬ (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z) := by
    by_contra! hmod
    exact hL ⟨fun y _ hxz ↦ hmod _ y _ hxz⟩
  obtain ⟨x, y, z, hxz, hnot⟩ := hex
  let bot₀ := y ⊓ z
  let a₀ := x ⊔ (y ⊓ z)
  let b₀ := (x ⊔ y) ⊓ z
  let c₀ := y
  let top₀ := x ⊔ y
  have hle_ab : a₀ ≤ b₀ :=
    le_inf (sup_le le_sup_left (inf_le_of_left_le le_sup_right)) (sup_le hxz inf_le_right)
  have hab : a₀ < b₀ := lt_of_le_of_ne hle_ab fun heq ↦ hnot (heq.symm.le)
  have hba : bot₀ ≤ a₀ := le_sup_right
  have hbt : b₀ ≤ top₀ := inf_le_left
  have hbc : bot₀ ≤ c₀ := inf_le_left
  have hct : c₀ ≤ top₀ := le_sup_right
  have hac_sup : a₀ ⊔ c₀ = top₀ := by
    dsimp only [a₀, c₀, top₀]
    rw [sup_assoc, sup_comm (y ⊓ z) y, sup_eq_left.mpr (inf_le_left : y ⊓ z ≤ y)]
  have hbc_inf : b₀ ⊓ c₀ = bot₀ := by
    refine le_antisymm ?_
      (le_inf (le_inf (inf_le_of_left_le le_sup_right) inf_le_right) inf_le_left)
    exact le_inf inf_le_right (inf_le_of_left_le inf_le_right)
  exact ⟨pentagonLatticeHom bot₀ a₀ b₀ c₀ top₀ hba hle_ab hbt hbc hct hac_sup hbc_inf,
    fun u v huv ↦ pentagonMapFun_inj hba hab hbt hbc hct hac_sup hbc_inf huv⟩

/-- **Birkhoff's $N_5$ modularity characterization** (homomorphism form): a lattice `L` is modular
if and only if it admits no injective lattice homomorphism from `PentagonN5`. -/
theorem IsModularLattice.iff_isEmpty_latticeHom_pentagonN5 (L : Type*) [Lattice L] :
    IsModularLattice L ↔ IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f} := by
  refine ⟨fun h ↦ @IsModularLattice.isEmpty_latticeHom_pentagonN5 L _ h, fun hemp ↦ ?_⟩
  by_contra hnot
  obtain ⟨f, hf⟩ := IsModularLattice.exists_latticeHom_pentagonN5 hnot
  exact hemp.false ⟨f, hf⟩

/-- **Birkhoff's $N_5$ modularity characterization** (sublattice form): a lattice `L` is modular
if and only if it contains no sublattice order-isomorphic to `PentagonN5`. -/
theorem IsModularLattice.iff_not_exists_sublattice_pentagonN5 (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5) := by
  rw [IsModularLattice.iff_isEmpty_latticeHom_pentagonN5]
  constructor
  · rintro hemp ⟨S, ⟨e⟩⟩
    obtain ⟨f, hf⟩ := exists_latticeHom_of_sublattice_orderIso S e
    exact hemp.false ⟨f, hf⟩
  · intro hnot
    refine ⟨fun ⟨f, hf⟩ ↦ hnot ⟨rangeSublattice f, ⟨rangeSublatticeOrderIso f hf⟩⟩⟩

end BirkhoffModularity

section BirkhoffDistributivity

/-- No lattice satisfying the distributive inequality `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)` admits an
injective lattice homomorphism from `ModularM (Fin 3)`. -/
theorem Order.not_injective_latticeHom_modularM_fin_three {L : Type*} [Lattice L]
    (hD : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z))
    (f : LatticeHom (ModularM (Fin 3)) L) : ¬ Function.Injective f := by
  intro hf
  have hle := hD (f (ModularM.atom 0)) (f (ModularM.atom 1)) (f (ModularM.atom 2))
  rw [← map_sup, ← map_sup, ← map_inf, ← map_inf, ← map_sup,
    ModularM.atom_sup_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide),
    ModularM.atom_inf_atom_of_ne (by decide), ModularM.sup_bot, inf_idem] at hle
  have heq := hf (le_antisymm hle (OrderHomClass.mono f le_top))
  cases heq

/-- In any distributive lattice, `{f : LatticeHom (ModularM (Fin 3)) L // Function.Injective f}`
is empty. -/
theorem DistribLattice.isEmpty_latticeHom_modularM_fin_three (L : Type*) [DistribLattice L] :
    IsEmpty {f : LatticeHom (ModularM (Fin 3)) L // Function.Injective f} :=
  ⟨fun ⟨f, hf⟩ ↦ Order.not_injective_latticeHom_modularM_fin_three (fun _ _ _ ↦ le_sup_inf) f hf⟩

private def modularM3MapFun {L : Type*} (bot₀ a₀ b₀ c₀ top₀ : L) : ModularM (Fin 3) → L
  | .bot => bot₀
  | .atom 0 => a₀
  | .atom 1 => b₀
  | .atom 2 => c₀
  | .top => top₀

private lemma modularM3MapFun_inj {L : Type*} [Lattice L] {bot₀ a₀ b₀ c₀ top₀ : L}
    (hlt : bot₀ < top₀)
    (ha_bot : bot₀ ≤ a₀) (hb_bot : bot₀ ≤ b₀) (hc_bot : bot₀ ≤ c₀)
    (ha_top : a₀ ≤ top₀) (hb_top : b₀ ≤ top₀) (hc_top : c₀ ≤ top₀)
    (hab_inf : a₀ ⊓ b₀ = bot₀) (hbc_inf : b₀ ⊓ c₀ = bot₀) (hca_inf : c₀ ⊓ a₀ = bot₀)
    (hab_sup : a₀ ⊔ b₀ = top₀) (hbc_sup : b₀ ⊔ c₀ = top₀) (hca_sup : c₀ ⊔ a₀ = top₀) :
    Function.Injective (modularM3MapFun bot₀ a₀ b₀ c₀ top₀) := by
  have ha_ne_bot : a₀ ≠ bot₀ := fun h ↦ by
    have hb_top' : b₀ = top₀ := by rw [← hab_sup, h, sup_eq_right.mpr hb_bot]
    have hc_bot' : c₀ = bot₀ := by rw [← hbc_inf, hb_top', inf_eq_right.mpr hc_top]
    have htop_bot : top₀ = bot₀ := by rw [← hca_sup, h, hc_bot', sup_idem]
    exact hlt.ne htop_bot.symm
  have hb_ne_bot : b₀ ≠ bot₀ := fun h ↦ by
    have hc_top' : c₀ = top₀ := by rw [← hbc_sup, h, sup_eq_right.mpr hc_bot]
    have ha_bot' : a₀ = bot₀ := by rw [← hca_inf, hc_top', inf_eq_right.mpr ha_top]
    exact ha_ne_bot ha_bot'
  have hc_ne_bot : c₀ ≠ bot₀ := fun h ↦ by
    have ha_top' : a₀ = top₀ := by rw [← hca_sup, h, sup_eq_right.mpr ha_bot]
    have hb_bot' : b₀ = bot₀ := by rw [← hab_inf, ha_top', inf_eq_right.mpr hb_top]
    exact hb_ne_bot hb_bot'
  have ha_ne_top : a₀ ≠ top₀ := fun h ↦
    hb_ne_bot (by rw [← hab_inf, h, inf_eq_right.mpr hb_top])
  have hb_ne_top : b₀ ≠ top₀ := fun h ↦
    hc_ne_bot (by rw [← hbc_inf, h, inf_eq_right.mpr hc_top])
  have hc_ne_top : c₀ ≠ top₀ := fun h ↦
    ha_ne_bot (by rw [← hca_inf, h, inf_eq_right.mpr ha_top])
  have hab_ne : a₀ ≠ b₀ := fun h ↦ ha_ne_bot (hab_inf.symm.trans (h ▸ inf_idem b₀)).symm
  have hbc_ne : b₀ ≠ c₀ := fun h ↦ hb_ne_bot (hbc_inf.symm.trans (h ▸ inf_idem c₀)).symm
  have hca_ne : c₀ ≠ a₀ := fun h ↦ hc_ne_bot (hca_inf.symm.trans (h ▸ inf_idem a₀)).symm
  intro x y hxy
  rcases x with _ | i | _ <;> rcases y with _ | j | _
  · rfl
  · fin_cases j <;> simp only [modularM3MapFun] at hxy
    · exact absurd hxy ha_ne_bot.symm
    · exact absurd hxy hb_ne_bot.symm
    · exact absurd hxy hc_ne_bot.symm
  · exact absurd hxy hlt.ne
  · fin_cases i <;> simp only [modularM3MapFun] at hxy
    · exact absurd hxy ha_ne_bot
    · exact absurd hxy hb_ne_bot
    · exact absurd hxy hc_ne_bot
  · fin_cases i <;> fin_cases j <;> simp only [modularM3MapFun] at hxy
    · rfl
    · exact absurd hxy hab_ne
    · exact absurd hxy hca_ne.symm
    · exact absurd hxy hab_ne.symm
    · rfl
    · exact absurd hxy hbc_ne
    · exact absurd hxy hca_ne
    · exact absurd hxy hbc_ne.symm
    · rfl
  · fin_cases i <;> simp only [modularM3MapFun] at hxy
    · exact absurd hxy ha_ne_top
    · exact absurd hxy hb_ne_top
    · exact absurd hxy hc_ne_top
  · exact absurd hxy hlt.ne.symm
  · fin_cases j <;> simp only [modularM3MapFun] at hxy
    · exact absurd hxy ha_ne_top.symm
    · exact absurd hxy hb_ne_top.symm
    · exact absurd hxy hc_ne_top.symm
  · rfl

private def modularM3LatticeHom {L : Type*} [Lattice L] (bot₀ a₀ b₀ c₀ top₀ : L)
    (ha_bot : bot₀ ≤ a₀) (hb_bot : bot₀ ≤ b₀) (hc_bot : bot₀ ≤ c₀)
    (ha_top : a₀ ≤ top₀) (hb_top : b₀ ≤ top₀) (hc_top : c₀ ≤ top₀)
    (hab_inf : a₀ ⊓ b₀ = bot₀) (hbc_inf : b₀ ⊓ c₀ = bot₀) (hca_inf : c₀ ⊓ a₀ = bot₀)
    (hab_sup : a₀ ⊔ b₀ = top₀) (hbc_sup : b₀ ⊔ c₀ = top₀) (hca_sup : c₀ ⊔ a₀ = top₀) :
    LatticeHom (ModularM (Fin 3)) L where
  toFun := modularM3MapFun bot₀ a₀ b₀ c₀ top₀
  map_sup' u v := by
    have hbot_top : bot₀ ≤ top₀ := ha_bot.trans ha_top
    rcases u with _ | i | _ <;> rcases v with _ | j | _
    · exact (sup_idem bot₀).symm
    · fin_cases j <;> simp only [ModularM.bot_sup, modularM3MapFun]
      · exact (sup_eq_right.mpr ha_bot).symm
      · exact (sup_eq_right.mpr hb_bot).symm
      · exact (sup_eq_right.mpr hc_bot).symm
    · simpa [modularM3MapFun] using (sup_eq_right.mpr hbot_top).symm
    · fin_cases i <;> simp only [ModularM.sup_bot, modularM3MapFun]
      · exact (sup_eq_left.mpr ha_bot).symm
      · exact (sup_eq_left.mpr hb_bot).symm
      · exact (sup_eq_left.mpr hc_bot).symm
    · fin_cases i <;> fin_cases j <;> dsimp only
      · rw [sup_idem]; exact (sup_idem a₀).symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]; exact hab_sup.symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]
        change top₀ = a₀ ⊔ c₀; rw [sup_comm]; exact hca_sup.symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]
        change top₀ = b₀ ⊔ a₀; rw [sup_comm]; exact hab_sup.symm
      · rw [sup_idem]; exact (sup_idem b₀).symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]; exact hbc_sup.symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]; exact hca_sup.symm
      · rw [ModularM.atom_sup_atom_of_ne (by decide)]
        change top₀ = c₀ ⊔ b₀; rw [sup_comm]; exact hbc_sup.symm
      · rw [sup_idem]; exact (sup_idem c₀).symm
    · fin_cases i <;> simp only [ModularM.sup_top, modularM3MapFun]
      · exact (sup_eq_right.mpr ha_top).symm
      · exact (sup_eq_right.mpr hb_top).symm
      · exact (sup_eq_right.mpr hc_top).symm
    · simpa [modularM3MapFun] using (sup_eq_left.mpr hbot_top).symm
    · fin_cases j <;> simp only [ModularM.top_sup, modularM3MapFun]
      · exact (sup_eq_left.mpr ha_top).symm
      · exact (sup_eq_left.mpr hb_top).symm
      · exact (sup_eq_left.mpr hc_top).symm
    · exact (sup_idem top₀).symm
  map_inf' u v := by
    have hbot_top : bot₀ ≤ top₀ := ha_bot.trans ha_top
    rcases u with _ | i | _ <;> rcases v with _ | j | _
    · exact (inf_idem bot₀).symm
    · fin_cases j <;> simp only [ModularM.bot_inf, modularM3MapFun]
      · exact (inf_eq_left.mpr ha_bot).symm
      · exact (inf_eq_left.mpr hb_bot).symm
      · exact (inf_eq_left.mpr hc_bot).symm
    · simpa [modularM3MapFun] using (inf_eq_left.mpr hbot_top).symm
    · fin_cases i <;> simp only [ModularM.inf_bot, modularM3MapFun]
      · exact (inf_eq_right.mpr ha_bot).symm
      · exact (inf_eq_right.mpr hb_bot).symm
      · exact (inf_eq_right.mpr hc_bot).symm
    · fin_cases i <;> fin_cases j <;> dsimp only
      · rw [inf_idem]; exact (inf_idem a₀).symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]; exact hab_inf.symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]
        change bot₀ = a₀ ⊓ c₀; rw [inf_comm]; exact hca_inf.symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]
        change bot₀ = b₀ ⊓ a₀; rw [inf_comm]; exact hab_inf.symm
      · rw [inf_idem]; exact (inf_idem b₀).symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]; exact hbc_inf.symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]; exact hca_inf.symm
      · rw [ModularM.atom_inf_atom_of_ne (by decide)]
        change bot₀ = c₀ ⊓ b₀; rw [inf_comm]; exact hbc_inf.symm
      · rw [inf_idem]; exact (inf_idem c₀).symm
    · fin_cases i <;> simp only [ModularM.inf_top, modularM3MapFun]
      · exact (inf_eq_left.mpr ha_top).symm
      · exact (inf_eq_left.mpr hb_top).symm
      · exact (inf_eq_left.mpr hc_top).symm
    · simpa [modularM3MapFun] using (inf_eq_right.mpr hbot_top).symm
    · fin_cases j <;> simp only [ModularM.top_inf, modularM3MapFun]
      · exact (inf_eq_right.mpr ha_top).symm
      · exact (inf_eq_right.mpr hb_top).symm
      · exact (inf_eq_right.mpr hc_top).symm
    · exact (inf_idem top₀).symm

private lemma diamond_u_le_v {L : Type*} [Lattice L] (x y z : L) :
    (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) ≤ (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact le_inf (le_inf (inf_le_of_left_le le_sup_left) (inf_le_of_right_le le_sup_left))
      (inf_le_of_left_le le_sup_right)
  · exact le_inf (le_inf (inf_le_of_left_le le_sup_right) (inf_le_of_left_le le_sup_left))
      (inf_le_of_right_le le_sup_left)
  · exact le_inf (le_inf (inf_le_of_right_le le_sup_left) (inf_le_of_left_le le_sup_right))
      (inf_le_of_left_le le_sup_left)

private lemma modular_diamond_inf {L : Type*} [Lattice L] [IsModularLattice L] (x y z : L) :
    let u := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    let v := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    ((x ⊓ v) ⊔ u) ⊓ ((y ⊓ v) ⊔ u) = u := by
  intro u v
  have huv : u ≤ v := diamond_u_le_v x y z
  have hu_le_b : u ≤ (y ⊓ v) ⊔ u := le_sup_right
  have hmod1 : ((x ⊓ v) ⊔ u) ⊓ ((y ⊓ v) ⊔ u) = ((x ⊓ v) ⊓ ((y ⊓ v) ⊔ u)) ⊔ u := by
    rw [sup_comm (x ⊓ v) u, sup_inf_assoc_of_le (x ⊓ v) hu_le_b, sup_comm]
  have hyz_le_v : y ⊓ z ≤ v :=
    le_inf (le_inf (inf_le_of_left_le le_sup_right) (inf_le_of_left_le le_sup_left))
      (inf_le_of_right_le le_sup_left)
  have h1 : (y ⊓ v) ⊔ (y ⊓ z) = y ⊓ v := sup_eq_left.mpr (le_inf inf_le_left hyz_le_v)
  let u' := (x ⊓ y) ⊔ (z ⊓ x)
  have hu'_le_x : u' ≤ x := sup_le inf_le_left inf_le_right
  have hu_eq : (y ⊓ v) ⊔ u = ((y ⊓ v) ⊔ (y ⊓ z)) ⊔ u' := by
    dsimp only [u, u']; ac_rfl
  rw [hmod1, inf_assoc]
  have hsub : v ⊓ ((y ⊓ v) ⊔ u) = (y ⊓ v) ⊔ u :=
    inf_eq_right.mpr (sup_le inf_le_right huv)
  rw [hsub, hu_eq, h1]
  have hmod2 : x ⊓ ((y ⊓ v) ⊔ u') = (x ⊓ (y ⊓ v)) ⊔ u' :=
    (inf_sup_assoc_of_le (y ⊓ v) hu'_le_x).symm
  rw [hmod2]
  refine le_antisymm (sup_le (sup_le ?_ ?_) le_rfl) le_sup_right
  · exact (inf_le_inf_left x inf_le_left).trans (le_sup_of_le_left (le_sup_of_le_left le_rfl))
  · exact sup_le (le_sup_of_le_left le_sup_left) le_sup_right

private lemma modular_diamond_sup {L : Type*} [Lattice L] [IsModularLattice L] (x y z : L) :
    let u := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    let v := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    ((x ⊓ v) ⊔ u) ⊔ ((y ⊓ v) ⊔ u) = v := by
  intro u v
  have huv : u ≤ v := diamond_u_le_v x y z
  have hax : (x ⊓ v) ⊔ u = (x ⊔ u) ⊓ v := by
    rw [sup_comm (x ⊓ v) u, ← sup_inf_assoc_of_le x huv, sup_comm u x]
  have hby : (y ⊓ v) ⊔ u = (y ⊔ u) ⊓ v := by
    rw [sup_comm (y ⊓ v) u, ← sup_inf_assoc_of_le y huv, sup_comm u y]
  rw [hax, hby]
  have hdual := @modular_diamond_inf Lᵒᵈ _ _ (OrderDual.toDual x) (OrderDual.toDual y)
    (OrderDual.toDual z)
  have h := congrArg OrderDual.ofDual hdual
  simpa [u, v, sup_assoc, inf_assoc] using h

/-- Any modular non-distributive lattice admits an injective lattice homomorphism from
`ModularM (Fin 3)`. -/
theorem Order.exists_latticeHom_modularM_fin_three_of_not_distrib {L : Type*} [Lattice L]
    [IsModularLattice L] (hnot : ¬ ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    ∃ f : LatticeHom (ModularM (Fin 3)) L, Function.Injective f := by
  push Not at hnot
  obtain ⟨x, y, z, hfail⟩ := hnot
  let u := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
  let v := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
  have huv : u ≤ v := diamond_u_le_v x y z
  have huv_lt : u < v := by
    refine lt_of_le_of_ne huv fun heq ↦ hfail ?_
    have hxz_le : (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ (x ⊔ z)) :=
      sup_inf_le_assoc_of_le y (le_sup_left : x ≤ x ⊔ z)
    have hy_le_v : y ⊓ (x ⊔ z) ≤ v :=
      le_inf (le_inf (inf_le_of_left_le le_sup_right) (inf_le_of_left_le le_sup_left))
        (inf_le_of_right_le (sup_comm x z ▸ le_rfl))
    have hxu : x ⊔ u = x ⊔ (y ⊓ z) := by
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · exact sup_le (sup_le (inf_le_of_left_le le_sup_left) le_sup_right)
          (inf_le_of_right_le le_sup_left)
      · exact le_sup_of_le_right (le_sup_of_le_left le_sup_right)
    calc (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ (x ⊔ z)) := hxz_le
      _ ≤ x ⊔ v := sup_le_sup_left hy_le_v x
      _ = x ⊔ u := by rw [heq]
      _ = x ⊔ (y ⊓ z) := hxu
  let a₀ := (x ⊓ v) ⊔ u
  let b₀ := (y ⊓ v) ⊔ u
  let c₀ := (z ⊓ v) ⊔ u
  have hu_yzx : (y ⊓ z) ⊔ (z ⊓ x) ⊔ (x ⊓ y) = u := by dsimp only [u]; ac_rfl
  have hv_yzx : (y ⊔ z) ⊓ (z ⊔ x) ⊓ (x ⊔ y) = v := by dsimp only [v]; ac_rfl
  have hu_zxy : (z ⊓ x) ⊔ (x ⊓ y) ⊔ (y ⊓ z) = u := by dsimp only [u]; ac_rfl
  have hv_zxy : (z ⊔ x) ⊓ (x ⊔ y) ⊓ (y ⊔ z) = v := by dsimp only [v]; ac_rfl
  have hab_inf : a₀ ⊓ b₀ = u := modular_diamond_inf x y z
  have hbc_inf : b₀ ⊓ c₀ = u := by
    simpa only [hu_yzx, hv_yzx] using modular_diamond_inf y z x
  have hca_inf : c₀ ⊓ a₀ = u := by
    simpa only [hu_zxy, hv_zxy] using modular_diamond_inf z x y
  have hab_sup : a₀ ⊔ b₀ = v := modular_diamond_sup x y z
  have hbc_sup : b₀ ⊔ c₀ = v := by
    simpa only [hu_yzx, hv_yzx] using modular_diamond_sup y z x
  have hca_sup : c₀ ⊔ a₀ = v := by
    simpa only [hu_zxy, hv_zxy] using modular_diamond_sup z x y
  have ha_bot : u ≤ a₀ := le_sup_right
  have hb_bot : u ≤ b₀ := le_sup_right
  have hc_bot : u ≤ c₀ := le_sup_right
  have ha_top : a₀ ≤ v := sup_le inf_le_right huv
  have hb_top : b₀ ≤ v := sup_le inf_le_right huv
  have hc_top : c₀ ≤ v := sup_le inf_le_right huv
  exact ⟨modularM3LatticeHom u a₀ b₀ c₀ v ha_bot hb_bot hc_bot ha_top hb_top hc_top
      hab_inf hbc_inf hca_inf hab_sup hbc_sup hca_sup,
    fun x₁ x₂ hxy ↦ modularM3MapFun_inj huv_lt ha_bot hb_bot hc_bot ha_top hb_top hc_top
      hab_inf hbc_inf hca_inf hab_sup hbc_sup hca_sup hxy⟩

/-- **Birkhoff's $N_5$--$M_3$ distributivity characterization** (homomorphism form): a lattice `L`
satisfies the distributive law `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)` if and only if it admits no
injective lattice homomorphism from `PentagonN5` and no injective lattice homomorphism from
`ModularM (Fin 3)`. -/
theorem Order.birkhoff_distrib_iff_isEmpty_latticeHom (L : Type*) [Lattice L] :
    (∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ↔
      IsEmpty {f : LatticeHom PentagonN5 L // Function.Injective f} ∧
        IsEmpty {f : LatticeHom (ModularM (Fin 3)) L // Function.Injective f} := by
  constructor
  · intro hD
    have hmod : IsModularLattice L := ⟨fun {x} y {z} hxz ↦ by
      have h := hD x y z
      rwa [sup_eq_right.mpr hxz] at h⟩
    exact ⟨IsModularLattice.isEmpty_latticeHom_pentagonN5 L,
      ⟨fun ⟨f, hf⟩ ↦ Order.not_injective_latticeHom_modularM_fin_three hD f hf⟩⟩
  · rintro ⟨hempN5, hempM3⟩
    have hmod : IsModularLattice L :=
      (IsModularLattice.iff_isEmpty_latticeHom_pentagonN5 L).mpr hempN5
    by_contra hnot
    obtain ⟨f, hf⟩ := Order.exists_latticeHom_modularM_fin_three_of_not_distrib hnot
    exact hempM3.false ⟨f, hf⟩

/-- **Birkhoff's $N_5$--$M_3$ distributivity characterization** (sublattice form): a lattice `L`
satisfies the distributive law if and only if it contains no sublattice order-isomorphic to
`PentagonN5` and no sublattice order-isomorphic to `ModularM (Fin 3)`. -/
theorem Order.birkhoff_distrib_iff_not_exists_sublattice (L : Type*) [Lattice L] :
    (∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ↔
      (¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5)) ∧
        (¬ ∃ S : Sublattice L, Nonempty (S ≃o ModularM (Fin 3))) := by
  rw [Order.birkhoff_distrib_iff_isEmpty_latticeHom,
    ← IsModularLattice.iff_isEmpty_latticeHom_pentagonN5,
    IsModularLattice.iff_not_exists_sublattice_pentagonN5]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hemp ⟨S, ⟨e⟩⟩
    obtain ⟨f, hf⟩ := exists_latticeHom_of_sublattice_orderIso S e
    exact hemp.false ⟨f, hf⟩
  · intro hnot
    exact ⟨fun ⟨f, hf⟩ ↦ hnot ⟨rangeSublattice f, ⟨rangeSublatticeOrderIso f hf⟩⟩⟩

end BirkhoffDistributivity

section ProductComplementation

/-- A binary product `L × M` of bounded lattices is complemented if and only if both `L` and `M`
are complemented. -/
theorem Prod.complementedLattice_iff (L M : Type*) [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] :
    ComplementedLattice (L × M) ↔ ComplementedLattice L ∧ ComplementedLattice M := by
  simp only [_root_.complementedLattice_iff]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h (a, ⊥)
      exact ⟨c.1, (Prod.isCompl_iff.mp hc).1⟩
    · obtain ⟨c, hc⟩ := h (⊥, b)
      exact ⟨c.2, (Prod.isCompl_iff.mp hc).2⟩
  · rintro ⟨hL, hM⟩ ⟨a, b⟩
    obtain ⟨a', ha⟩ := hL a
    obtain ⟨b', hb⟩ := hM b
    exact ⟨(a', b'), Prod.isCompl_iff.mpr ⟨ha, hb⟩⟩

/-- An indexed product `∀ i, L i` of bounded lattices is complemented if and only if every factor
`L i` is complemented. -/
theorem Pi.complementedLattice_iff {ι : Type*} (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] :
    ComplementedLattice (∀ i, L i) ↔ ∀ i, ComplementedLattice (L i) := by
  classical
  simp only [_root_.complementedLattice_iff]
  constructor
  · intro h i x
    obtain ⟨g, hg⟩ := h (Function.update (⊥ : ∀ j, L j) i x)
    refine ⟨g i, IsCompl.of_eq ?_ ?_⟩
    · have hinf := congrFun hg.inf_eq_bot i
      simpa using hinf
    · have hsup := congrFun hg.sup_eq_top i
      simpa using hsup
  · intro h f
    choose g hg using fun i ↦ h i (f i)
    refine ⟨g, IsCompl.of_eq ?_ ?_⟩
    · ext i
      exact (hg i).inf_eq_bot
    · ext i
      exact (hg i).sup_eq_top

end ProductComplementation

section Witnesses

/-- Separation witness: `ModularM (Fin 3)` is modular (admitting no injective lattice homomorphism
from `PentagonN5`) yet fails the distributive inequality, whereas `PentagonN5` admits an injective
lattice homomorphism from `PentagonN5` and fails modularity. -/
theorem Order.birkhoff_modular_separation_witness :
    (IsModularLattice (ModularM (Fin 3)) ∧
        IsEmpty {f : LatticeHom PentagonN5 (ModularM (Fin 3)) // Function.Injective f} ∧
        ¬ ∀ x y z : ModularM (Fin 3), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ∧
      (¬ IsModularLattice PentagonN5 ∧
        Nonempty {f : LatticeHom PentagonN5 PentagonN5 // Function.Injective f}) := by
  refine ⟨⟨inferInstance, IsModularLattice.isEmpty_latticeHom_pentagonN5 _, fun hD ↦ ?_⟩,
    ⟨fun h ↦ @IsModularLattice.not_injective_latticeHom_pentagonN5 PentagonN5 _ h
        (LatticeHom.id PentagonN5) Function.injective_id,
      ⟨⟨LatticeHom.id PentagonN5, Function.injective_id⟩⟩⟩⟩
  obtain ⟨x, y, z, hnot⟩ := ModularM.not_distrib_fin_three
  exact hnot (hD x y z)

/-- Positive witness: `Bool × Bool` is a distributive complemented lattice, admitting no injective
lattice homomorphism from `PentagonN5` or `ModularM (Fin 3)`. -/
theorem Order.birkhoff_distrib_witness_bool_prod :
    ComplementedLattice (Bool × Bool) ∧
      IsEmpty {f : LatticeHom PentagonN5 (Bool × Bool) // Function.Injective f} ∧
      IsEmpty {f : LatticeHom (ModularM (Fin 3)) (Bool × Bool) // Function.Injective f} :=
  ⟨(Prod.complementedLattice_iff Bool Bool).mpr ⟨inferInstance, inferInstance⟩,
    IsModularLattice.isEmpty_latticeHom_pentagonN5 (Bool × Bool),
    DistribLattice.isEmpty_latticeHom_modularM_fin_three (Bool × Bool)⟩

end Witnesses
