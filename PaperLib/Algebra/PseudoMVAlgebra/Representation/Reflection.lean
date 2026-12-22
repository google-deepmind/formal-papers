module

public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence

import PaperLib.Algebra.Order.OrderedGroup

/-!
# Structural Reflections, $\ell$-Ideal Quotients, and Bounded-Product Unit Intervals

This module establishes the structural dictionary between a unital $\ell$-group `(G, u)` (with
`Order.IsStrongOrderUnit u`) and its unit-interval pseudo MV-algebra `UnitIntervalPseudoMV G u`,
characterizing centrality, commutativity, linear ordering, representability, unique root
extraction, quotient unit intervals modulo $\ell$-ideals, and bounded-product unit intervals.

## Main declarations

- `UnitIntervalPseudoMV.mem_center_iff_comm_unitInterval`,
  `UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV`,
  `UnitIntervalPseudoMV.add_comm_iff`: reflections of central elements, central strong units
  (symmetry), and group commutativity between `(G, u)` and $\Gamma(G, u)$.
- `UnitIntervalPseudoMV.total_le_iff`,
  `UnitIntervalPseudoMV.nontrivial_and_total_iff_isPseudoMVChain`,
  `UnitIntervalPseudoMV.total_iff_isPseudoMVChain`: equivalence between linear ordering of `G` and
  `IsPseudoMVChain (UnitIntervalPseudoMV G u)`.
- `UnitIntervalPseudoMV.val_pSubL`, `UnitIntervalPseudoMV.val_pSubR`,
  `UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff`: equational characterization of
  `IsRepresentableLatticeGroup G` via `pSubL x y ⊓ pSubR y x = 0` on `UnitIntervalPseudoMV G u`.
- `IsRepresentableLatticeGroup.hasUniqueRoots_unitInterval`,
  `UnitIntervalPseudoMV.nsmul_injective_nonneg_iff_forall_hasUniqueRoots`,
  `ScrimgerLGroup.isStrongOrderUnit_unitOne`,
  `ScrimgerLGroup.hasUniqueRoots_unitInterval_unitOne`,
  `ScrimgerLGroup.not_nsmul_right_injective`: root uniqueness on representable unit intervals,
  multi-interval characterization on $G^+$, and Scrimger's strong-unit counterexample showing that
  single-interval `HasUniqueRoots` does not imply group-wide root uniqueness.
- `QuotientAddGroup.mkUnitalLatticeAddMonoidHom`, `UnitIntervalPseudoMV.quotientMkHom`,
  `UnitIntervalPseudoMV.quotientMkHom_surjective`,
  `UnitIntervalPseudoMV.latticeIdeal_ext_of_unitInterval`,
  `UnitIntervalPseudoMV.isPrimeLatticeIdeal_iff_isPseudoMVChain_quotient`: surjective quotient unit
  interval homomorphisms and $\ell$-ideal correspondence.
- `UnitIntervalPseudoMV.boundedPiEquiv`, `UnitIntervalPseudoMV.boundedPiReconstructionEquiv`:
  canonical isomorphism
  $\Gamma(\prod^{\mathrm{bdd}}_i G_i, (u_i)_i) \simeq \prod_i \Gamma(G_i, u_i)$
  and unital $\ell$-group reconstruction of direct products.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CenterAndCommutativityReflection

namespace UnitIntervalPseudoMV

private lemma mem_center_of_comm_unitInterval {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) {c : G}
    (hc : ∀ x : UnitIntervalPseudoMV G u, c + x.val = x.val + c) :
    c ∈ AddSubgroup.center G := by
  rw [AddSubgroup.mem_center_iff]
  have hcone : ∀ {p : G}, 0 ≤ p → p + c = c + p := fun {p} hp ↦ by
    obtain ⟨l, rfl⟩ := exists_list_map_val_sum_eq hu hp
    clear hp
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, add_assoc, ih, ← add_assoc, ← hc x, add_assoc]
  intro g
  have hp := hcone (posPart_nonneg g)
  have hn := hcone (negPart_nonneg g)
  have hneg : -g⁻ + c = c + -g⁻ := by
    calc -g⁻ + c = -g⁻ + (c + g⁻) + -g⁻ := by simp [add_assoc]
      _ = -g⁻ + (g⁻ + c) + -g⁻ := by rw [hn]
      _ = c + -g⁻ := by simp
  calc g + c = (g⁺ + -g⁻) + c := by rw [← sub_eq_add_neg, posPart_sub_negPart]
    _ = g⁺ + (-g⁻ + c) := add_assoc _ _ _
    _ = (g⁺ + c) + -g⁻ := by rw [hneg, ← add_assoc]
    _ = c + (g⁺ + -g⁻) := by rw [hp, add_assoc]
    _ = c + g := by rw [← sub_eq_add_neg, posPart_sub_negPart]

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- An element `c : UnitIntervalPseudoMV G u` has `c.val ∈ AddSubgroup.center G` (under
`hu : Order.IsStrongOrderUnit u`) iff `c` commutes with every `x : UnitIntervalPseudoMV G u`
under both `+` and `PseudoMVAlgebra.pCarry`. -/
theorem mem_center_iff_comm_unitInterval (hu : Order.IsStrongOrderUnit u)
    (c : UnitIntervalPseudoMV G u) :
    c.val ∈ AddSubgroup.center G ↔
      ∀ x : UnitIntervalPseudoMV G u,
        c + x = x + c ∧ PseudoMVAlgebra.pCarry c x = PseudoMVAlgebra.pCarry x c := by
  refine ⟨fun hc x ↦ ?_, fun h ↦ mem_center_of_comm_unitInterval hu fun x ↦ ?_⟩
  · have hcx : c.val + x.val = x.val + c.val := (AddSubgroup.mem_center_iff.mp hc x.val).symm
    refine ⟨ext (by rw [val_add, val_add, hcx]), ext (by rw [val_pCarry, val_pCarry,
      add_assoc (-u), add_assoc (-u), hcx])⟩
  · rw [← val_add_add_val_pCarry c x, ← val_add_add_val_pCarry x c, (h x).1, (h x).2]

/-- The strong order unit `u` lies in `AddSubgroup.center G` if and only if
`UnitIntervalPseudoMV G u` is symmetric. -/
theorem unit_mem_center_iff_isSymmetricPseudoMV (hu : Order.IsStrongOrderUnit u) :
    u ∈ AddSubgroup.center G ↔ IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) := by
  rw [isSymmetricPseudoMV_iff_comm_unit]
  refine ⟨fun hc x _ _ ↦ AddSubgroup.mem_center_iff.mp hc x, fun h ↦ ?_⟩
  exact mem_center_of_comm_unitInterval hu fun x ↦ (h x.val x.val_nonneg x.val_le_unit).symm

/-- When `UnitIntervalPseudoMV G u` is symmetric (`hu : Order.IsStrongOrderUnit u`), `c` lies
in `AddSubgroup.center G` iff `c` commutes with every element of `UnitIntervalPseudoMV G u` under
both `+` and `pMul`. -/
theorem mem_center_iff_comm_add_and_pMul_of_symmetric (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (c : UnitIntervalPseudoMV G u) :
    c.val ∈ AddSubgroup.center G ↔
      ∀ x : UnitIntervalPseudoMV G u,
        c + x = x + c ∧ PseudoMVAlgebra.pMul c x = PseudoMVAlgebra.pMul x c := by
  rw [mem_center_iff_comm_unitInterval hu]
  exact forall_congr' fun x ↦ by rw [hsym.pCarry_eq_pMul, hsym.pCarry_eq_pMul]

/-- Commutativity reflection between `(G, u)` (`Order.IsStrongOrderUnit u`) and $\Gamma(G, u)$:
`G` is
abelian if and only if truncated addition on `UnitIntervalPseudoMV G u` is commutative. -/
theorem add_comm_iff (hu : Order.IsStrongOrderUnit u) :
    (∀ x y : G, x + y = y + x) ↔ ∀ x y : UnitIntervalPseudoMV G u, x + y = y + x := by
  refine ⟨fun hcomm x y ↦ ext (by rw [val_add, val_add, hcomm x.val y.val]), fun hcomm ↦ ?_⟩
  have hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
    PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm hcomm
  have hmul : ∀ x y : UnitIntervalPseudoMV G u,
      PseudoMVAlgebra.pMul x y = PseudoMVAlgebra.pMul y x :=
    PseudoMVAlgebra.add_comm_iff_pMul_comm.mp hcomm
  intro x y
  have hx_center : ∀ c : UnitIntervalPseudoMV G u, c.val ∈ AddSubgroup.center G := fun c ↦
    (mem_center_iff_comm_add_and_pMul_of_symmetric hu hsym c).mpr fun z ↦ ⟨hcomm c z, hmul c z⟩
  have hy_all : y ∈ AddSubgroup.center G :=
    mem_center_of_comm_unitInterval hu fun c ↦
      AddSubgroup.mem_center_iff.mp (hx_center c) y
  exact AddSubgroup.mem_center_iff.mp hy_all x

end UnitIntervalPseudoMV

end CenterAndCommutativityReflection

section TotalOrderAndChainReflection

namespace UnitIntervalPseudoMV

private lemma eq_zero_of_inf_unit_eq_zero {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u) {a : G}
    (hau : a ⊓ u = 0) : a = 0 := by
  have ha0 : 0 ≤ a := hau ▸ inf_le_left
  obtain ⟨n, hn⟩ := hu.2 a
  have hle : a ≤ n • u := (le_abs_self a).trans hn
  have h0 : (1 • a) ⊓ (n • u) = 0 := nsmul_inf_nsmul_eq_zero hau 1 n
  rw [one_nsmul, inf_eq_left.mpr hle] at h0
  exact h0

/-- Under `hu : Order.IsStrongOrderUnit u`, `G` is totally ordered if and only if
`UnitIntervalPseudoMV G u` is totally ordered. -/
theorem total_le_iff {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} (hu : Order.IsStrongOrderUnit u) :
    Std.Total (α := G) (· ≤ ·) ↔ Std.Total (α := UnitIntervalPseudoMV G u) (· ≤ ·) := by
  refine ⟨fun htot ↦ ⟨fun x y ↦ htot.total x.val y.val⟩, fun htot ↦ ⟨fun a b ↦ ?_⟩⟩
  set d := a - b
  let xp : UnitIntervalPseudoMV G u := ⟨d⁺ ⊓ u, le_inf (posPart_nonneg d) hu.nonneg, inf_le_right⟩
  let xn : UnitIntervalPseudoMV G u := ⟨d⁻ ⊓ u, le_inf (negPart_nonneg d) hu.nonneg, inf_le_right⟩
  have horth : xp.val ⊓ xn.val = 0 := by
    dsimp only [xp, xn]
    calc (d⁺ ⊓ u) ⊓ (d⁻ ⊓ u) = (d⁺ ⊓ d⁻) ⊓ u := by ac_rfl
      _ = 0 ⊓ u := by rw [posPart_inf_negPart_eq_zero]
      _ = 0 := inf_eq_left.mpr hu.nonneg
  rcases htot.total xp xn with hle | hle
  · left
    have hxp0 : d⁺ ⊓ u = 0 := (inf_eq_left.mpr (le_def.mp hle)).symm.trans horth
    have hdp0 : d⁺ = 0 := eq_zero_of_inf_unit_eq_zero hu hxp0
    exact sub_nonpos.mp (posPart_eq_zero.mp hdp0)
  · right
    have hxn0 : d⁻ ⊓ u = 0 := (inf_eq_right.mpr (le_def.mp hle)).symm.trans horth
    have hdn0 : d⁻ = 0 := eq_zero_of_inf_unit_eq_zero hu hxn0
    exact sub_nonneg.mp (negPart_eq_zero.mp hdn0)

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- Under `hu : Order.IsStrongOrderUnit u`, `G` is nontrivial if and only if
`UnitIntervalPseudoMV G u` is nontrivial. -/
theorem nontrivial_iff (hu : Order.IsStrongOrderUnit u) :
    Nontrivial G ↔ Nontrivial (UnitIntervalPseudoMV G u) := by
  refine ⟨fun _ ↦ ?_, fun hM ↦ ?_⟩
  · have hpos : 0 < u := hu.pos
    refine ⟨⟨0, 1, fun h01 ↦ hpos.ne ?_⟩⟩
    exact congr_arg val h01
  · obtain ⟨x, y, hxy⟩ := hM
    exact ⟨⟨x.val, y.val, fun h ↦ hxy (ext h)⟩⟩

/-- Under `hu : Order.IsStrongOrderUnit u`, `G` is a nontrivial totally ordered group if and only if
`UnitIntervalPseudoMV G u` is a pseudo MV-chain. -/
theorem nontrivial_and_total_iff_isPseudoMVChain (hu : Order.IsStrongOrderUnit u) :
    (Nontrivial G ∧ Std.Total (α := G) (· ≤ ·)) ↔
      IsPseudoMVChain (UnitIntervalPseudoMV G u) := by
  rw [PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total, nontrivial_iff hu,
    total_le_iff hu]
  exact ⟨fun ⟨hn, ht⟩ ↦ ⟨hn, ht.total⟩, fun ⟨hn, ht⟩ ↦ ⟨hn, ⟨ht⟩⟩⟩

/-- Over a nontrivial unital $\ell$-group `(G, u)` (`Order.IsStrongOrderUnit u`), `G` is totally
ordered
if and only if `UnitIntervalPseudoMV G u` is a pseudo MV-chain. -/
theorem total_iff_isPseudoMVChain [Nontrivial G] (hu : Order.IsStrongOrderUnit u) :
    Std.Total (α := G) (· ≤ ·) ↔ IsPseudoMVChain (UnitIntervalPseudoMV G u) := by
  rw [← nontrivial_and_total_iff_isPseudoMVChain hu]
  exact ⟨fun h ↦ ⟨‹Nontrivial G›, h⟩, And.right⟩

end UnitIntervalPseudoMV

end TotalOrderAndChainReflection

section RepresentabilityReflection

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- In $\Gamma(G, u)$, left truncated subtraction evaluates to `(x.val - y.val) ⊔ 0`. -/
@[simp, grind =]
theorem val_pSubL (x y : UnitIntervalPseudoMV G u) :
    (PseudoMVAlgebra.pSubL x y).val = (x.val - y.val) ⊔ 0 := by
  rw [PseudoMVAlgebra.pSubL_def, val_pMul, val_pNegL]
  simp [sub_eq_add_neg, add_assoc]

/-- In $\Gamma(G, u)$, right truncated subtraction evaluates to `(-y.val + x.val) ⊔ 0`. -/
@[simp, grind =]
theorem val_pSubR (x y : UnitIntervalPseudoMV G u) :
    (PseudoMVAlgebra.pSubR x y).val = (-y.val + x.val) ⊔ 0 := by
  rw [PseudoMVAlgebra.pSubR_def, val_pMul, val_pNegR]
  simp [sub_eq_add_neg, add_assoc]

private lemma conj_nonneg_of_nonneg (g : G) {x : G} (hx : 0 ≤ x) : 0 ≤ g + x + -g := by
  simpa [add_assoc] using add_le_add_left (add_le_add_right hx g) (-g)

private lemma conj_orth_of_unitInterval_eq (hu : Order.IsStrongOrderUnit u)
    (heq : ∀ x y : UnitIntervalPseudoMV G u,
      PseudoMVAlgebra.pSubL x y ⊓ PseudoMVAlgebra.pSubR y x = 0)
    {a b h : G} (hab : a ⊓ b = 0) (hh0 : 0 ≤ h) (hhu : h ≤ u) :
    (-h + a + h) ⊓ b = 0 := by
  have hb0 : 0 ≤ b := hab ▸ inf_le_right
  have ha0 : 0 ≤ a := hab ▸ inf_le_left
  set w := (-h + a + h) ⊓ b
  have hw0 : 0 ≤ w := le_inf (by simpa using conj_nonneg_of_nonneg (-h) ha0) hb0
  set w₁ := w ⊓ u
  have hw₁0 : 0 ≤ w₁ := le_inf hw0 hu.nonneg
  set v₁ := h + w₁ - h
  have hv₁0 : 0 ≤ v₁ := by
    dsimp only [v₁]; rw [sub_eq_add_neg]
    exact conj_nonneg_of_nonneg h hw₁0
  have hv₁_le_a : v₁ ≤ a := by
    have hw₁_le : w₁ ≤ -h + a + h := inf_le_left.trans inf_le_left
    have h1 := add_le_add_left (add_le_add_right hw₁_le h) (-h)
    simpa [v₁, sub_eq_add_neg, add_assoc] using h1
  have hvw₁ : v₁ ⊓ w₁ = 0 :=
    le_antisymm
      ((inf_le_inf hv₁_le_a (inf_le_left.trans inf_le_right)).trans_eq hab)
      (le_inf hv₁0 hw₁0)
  set w₂ := w₁ ⊓ h
  have hw₂0 : 0 ≤ w₂ := le_inf hw₁0 hh0
  have hw₂h : w₂ ≤ h := inf_le_right
  set v₂ := h + w₂ - h
  have hv₂0 : 0 ≤ v₂ := by
    dsimp only [v₂]; rw [sub_eq_add_neg]
    exact conj_nonneg_of_nonneg h hw₂0
  have hv₂h : v₂ ≤ h := by
    calc h + w₂ - h ≤ h + h - h := sub_le_sub_right (add_le_add_right hw₂h h) h
      _ = h := add_sub_cancel_right h h
  have hv₂_le_v₁ : v₂ ≤ v₁ :=
    sub_le_sub_right (add_le_add_right inf_le_left h) h
  have hvw₂ : v₂ ⊓ w₂ = 0 :=
    le_antisymm ((inf_le_inf hv₂_le_v₁ inf_le_left).trans_eq hvw₁) (le_inf hv₂0 hw₂0)
  let x : UnitIntervalPseudoMV G u :=
    ⟨h - v₂, sub_nonneg.mpr hv₂h, (sub_le_self h hv₂0).trans hhu⟩
  let y : UnitIntervalPseudoMV G u :=
    ⟨h - w₂, sub_nonneg.mpr hw₂h, (sub_le_self h hw₂0).trans hhu⟩
  have hsubR_val : (PseudoMVAlgebra.pSubR y x).val = v₂ := by
    rw [val_pSubR]
    have hdiff : -x.val + y.val = v₂ - w₂ := by
      simp [x, y, sub_eq_add_neg, add_assoc]
    rw [hdiff, ← posPart_def]
    exact (eq_posPart_of_inf_eq_zero_of_eq_sub hvw₂ rfl).symm
  have hsubL_val : (PseudoMVAlgebra.pSubL x y).val = v₂ := by
    rw [val_pSubL]
    have hcomm_vw : AddCommute v₂ (-w₂) :=
      (addCommute_of_inf_eq_zero hvw₂).neg_right
    have hdiff : x.val - y.val = h + (w₂ - v₂) - h := by
      calc (h - v₂) - (h - w₂)
          = h + (-v₂ + w₂) - h := by simp [sub_eq_add_neg, add_assoc]
        _ = h + (w₂ - v₂) - h := by
            have hc : -v₂ + w₂ = w₂ - v₂ := by
              have h1 := (addCommute_of_inf_eq_zero hvw₂).neg_left.eq
              simpa [sub_eq_add_neg] using h1
            rw [hc]
    have hpos_wv : (w₂ - v₂) ⊔ 0 = w₂ := by
      rw [← posPart_def]
      exact (eq_posPart_of_inf_eq_zero_of_eq_sub (inf_comm v₂ w₂ ▸ hvw₂) rfl).symm
    calc (x.val - y.val) ⊔ 0
        = (h + (w₂ - v₂) - h) ⊔ (h + 0 - h) := by rw [hdiff, add_zero, sub_self]
      _ = h + ((w₂ - v₂) ⊔ 0) - h := by
          rw [sub_eq_add_neg _ h, sub_eq_add_neg _ h, sub_eq_add_neg _ h]
          exact (add_sup_add h (w₂ - v₂) 0 (-h)).symm
      _ = v₂ := by rw [hpos_wv]
  have hv₂_eq : v₂ = 0 := by
    have hm := congr_arg val (heq x y)
    rw [val_inf, hsubL_val, hsubR_val, inf_idem, val_zero] at hm
    exact hm
  have hw₂_eq : w₂ = 0 := by
    have h1 : -h + v₂ + h = w₂ := by simp [v₂, sub_eq_add_neg, add_assoc]
    rw [hv₂_eq, add_zero, neg_add_cancel] at h1
    exact h1.symm
  have hcomm_wh : h + w₁ = w₁ + h := (addCommute_of_inf_eq_zero (inf_comm h w₁ ▸ hw₂_eq)).eq
  have hv₁_eq_w₁ : v₁ = w₁ := by
    dsimp only [v₁]
    rw [hcomm_wh, add_sub_cancel_right]
  have hw₁_eq : w₁ = 0 := by
    rw [hv₁_eq_w₁, inf_idem] at hvw₁
    exact hvw₁
  exact eq_zero_of_inf_unit_eq_zero hu hw₁_eq

/-- Equational characterization of representability: a unital $\ell$-group `(G, u)`
(`hu : Order.IsStrongOrderUnit u`) is representable (`IsRepresentableLatticeGroup G`) if and only if
`UnitIntervalPseudoMV G u` satisfies `pSubL x y ⊓ pSubR y x = 0` for all `x, y`. -/
theorem isRepresentableLatticeGroup_iff (hu : Order.IsStrongOrderUnit u) :
    IsRepresentableLatticeGroup G ↔
      ∀ x y : UnitIntervalPseudoMV G u,
        PseudoMVAlgebra.pSubL x y ⊓ PseudoMVAlgebra.pSubR y x = 0 := by
  refine ⟨fun hrep x y ↦ ?_, fun heq ↦ ?_⟩
  · apply ext
    rw [val_inf, val_pSubL, val_pSubR, val_zero]
    apply IsRepresentableLatticeGroup.primeSubdirectPi_injective
    rw [map_inf, map_sup, map_sup, map_zero]
    ext P
    have htot : Std.Total (α := G ⧸ P.val) (· ≤ ·) :=
      (QuotientAddGroup.isTotal_iff P.val).mpr fun _ _ hab ↦ P.property.mem_or_mem_of_inf_eq_zero
          hab
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]
    set f := LatticeAddMonoidHom.primeSubdirectPi G
    have hsub1 : f (x.val - y.val) P = f x.val P - f y.val P := by simp [map_sub]
    have hsub2 : f (-x.val + y.val) P = -f x.val P + f y.val P := by simp [map_add, map_neg]
    rw [hsub1, hsub2]
    rcases htot.total (f x.val P) (f y.val P) with hle | hle
    · have h0 : (f x.val P - f y.val P) ⊔ 0 = 0 := sup_eq_right.mpr (sub_nonpos.mpr hle)
      rw [h0, inf_eq_left.mpr le_sup_right]
    · have h0 : (-f x.val P + f y.val P) ⊔ 0 = 0 :=
        sup_eq_right.mpr (neg_add_le_iff_le_add.mpr (by simpa using hle))
      rw [h0, inf_eq_right.mpr le_sup_right]
  · have hpos_conj : ∀ {a b p : G}, a ⊓ b = 0 → 0 ≤ p →
        (-p + a + p) ⊓ b = 0 ∧ (p + a - p) ⊓ b = 0 := by
      intro a b p hab hp
      obtain ⟨l, rfl⟩ := exists_list_map_val_sum_eq hu hp
      clear hp
      induction l generalizing a b with
      | nil => simp [hab]
      | cons z l ih =>
        rw [List.map_cons, List.sum_cons]
        have hstep1 : (-z.val + a + z.val) ⊓ b = 0 :=
          conj_orth_of_unitInterval_eq hu heq hab z.val_nonneg z.val_le_unit
        have h1 : (-(z.val + (l.map val).sum) + a + (z.val + (l.map val).sum)) ⊓ b = 0 := by
          have heq_neg : -(z.val + (l.map val).sum) + a + (z.val + (l.map val).sum) =
              -(l.map val).sum + (-z.val + a + z.val) + (l.map val).sum := by
            simp [neg_add_rev, add_assoc]
          rw [heq_neg]
          exact (ih hstep1).1
        have h2 : ((z.val + (l.map val).sum) + a - (z.val + (l.map val).sum)) ⊓ b = 0 := by
          have hmid : ((l.map val).sum + a - (l.map val).sum) ⊓ (-z.val + b + z.val) = 0 :=
            (ih (inf_comm (-z.val + b + z.val) a ▸
              conj_orth_of_unitInterval_eq hu heq (inf_comm a b ▸ hab)
                z.val_nonneg z.val_le_unit)).2
          have hconj := conj_inf (-z.val) ((l.map val).sum + a - (l.map val).sum)
            (-z.val + b + z.val)
          have hlhs : -(-z.val) + ((l.map val).sum + a - (l.map val).sum) + (-z.val) =
              (z.val + (l.map val).sum) + a - (z.val + (l.map val).sum) := by
            simp [sub_eq_add_neg, add_assoc]
          have hrhs : -(-z.val) + (-z.val + b + z.val) + (-z.val) = b := by
            simp [add_assoc]
          rw [hmid, add_zero, neg_add_cancel, hlhs, hrhs] at hconj
          exact hconj.symm
        exact ⟨h1, h2⟩
    refine ⟨fun a b hab g ↦ ?_⟩
    have hstep_pos : (-g⁺ + a + g⁺) ⊓ b = 0 := (hpos_conj hab (posPart_nonneg g)).1
    have hstep_neg : (g⁻ + (-g⁺ + a + g⁺) - g⁻) ⊓ b = 0 :=
      (hpos_conj hstep_pos (negPart_nonneg g)).2
    have hdecomp : -g + a + g = g⁻ + (-g⁺ + a + g⁺) - g⁻ := by
      conv_lhs => rw [← posPart_sub_negPart g]
      simp [sub_eq_add_neg, add_assoc]
    rwa [hdecomp]

end UnitIntervalPseudoMV

end RepresentabilityReflection

section UniqueRootsReflection

/-- Every unit-interval pseudo MV-algebra of a representable $\ell$-group enjoys unique extraction
of roots. -/
theorem IsRepresentableLatticeGroup.hasUniqueRoots_unitInterval {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (hrep : IsRepresentableLatticeGroup G) (u : G) [Fact (0 ≤ u)] :
    HasUniqueRoots (UnitIntervalPseudoMV G u) :=
  UnitIntervalPseudoMV.hasUniqueRoots_of_nsmul_right_injective
    fun _ hn _ _ hab ↦ (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff hn).mp hab

/-- Multi-interval characterization of positive-cone root uniqueness in `(G, u)`
(`hu : Order.IsStrongOrderUnit u`): positive scalar multiples are injective on `G⁺` iff every
scaled unit interval `UnitIntervalPseudoMV G (k • u)` (`k ≥ 1`) has unique extraction of roots. -/
theorem UnitIntervalPseudoMV.nsmul_injective_nonneg_iff_forall_hasUniqueRoots {G : Type*}
    [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G}
    (hu : Order.IsStrongOrderUnit u) :
    (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃a b : G⦄, 0 ≤ a → 0 ≤ b → n • a = n • b → a = b) ↔
      ∀ k : ℕ, 1 ≤ k →
        @HasUniqueRoots (UnitIntervalPseudoMV G (k • u))
          (UnitIntervalPseudoMV.instPseudoMVAlgebra (nsmul_nonneg hu.nonneg k)) := by
  refine ⟨fun hinj k _ n hn x y hx hy heq ↦ ?_, fun hall n hn a b ha hb hab ↦ ?_⟩
  · let : Fact (0 ≤ k • u) := ⟨nsmul_nonneg hu.nonneg k⟩
    apply UnitIntervalPseudoMV.ext
    refine hinj hn x.val_nonneg y.val_nonneg ?_
    rw [← UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hx,
      ← UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hy, heq]
  · obtain ⟨k₁, hk₁_pos, hk₁⟩ := (Order.isStrongOrderUnit_iff_exists_pos_nsmul.mp hu).2 (n • a)
    let : Fact (0 ≤ k₁ • u) := ⟨nsmul_nonneg hu.nonneg k₁⟩
    have ha_le : a ≤ k₁ • u := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      calc a = 1 • a + 0 := by simp
        _ ≤ 1 • a + m • a := add_le_add le_rfl (nsmul_nonneg ha m)
        _ = (1 + m) • a := (add_nsmul a 1 m).symm
        _ ≤ k₁ • u := hk₁
    have hb_le : b ≤ k₁ • u := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      calc b = 1 • b + 0 := by simp
        _ ≤ 1 • b + m • b := add_le_add le_rfl (nsmul_nonneg hb m)
        _ = (1 + m) • b := (add_nsmul b 1 m).symm
        _ ≤ k₁ • u := hab ▸ hk₁
    let x : UnitIntervalPseudoMV G (k₁ • u) := ⟨a, ha, ha_le⟩
    let y : UnitIntervalPseudoMV G (k₁ • u) := ⟨b, hb, hb_le⟩
    have hxdef : IsPartialNSMulDefined n x :=
      (UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le n x).mpr hk₁
    have hydef : IsPartialNSMulDefined n y :=
      (UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le n y).mpr (hab ▸ hk₁)
    have hxy_eq : n • x = n • y := UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hxdef,
        UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hydef]
      exact hab
    exact congr_arg UnitIntervalPseudoMV.val (hall k₁ hk₁_pos hn hxdef hydef hxy_eq)

namespace ScrimgerLGroup

/-- Strong order unit `⟨1, (0, 0)⟩` in `ScrimgerLGroup`. -/
def unitOne : ScrimgerLGroup := ⟨1, (0, 0)⟩

/-- The integer coordinate of `ScrimgerLGroup.unitOne` is `1`. -/
@[simp, grind =] lemma unitOne_n : unitOne.n = 1 := rfl

/-- The fiber coordinate of `ScrimgerLGroup.unitOne` is `(0, 0)`. -/
@[simp, grind =] lemma unitOne_v : unitOne.v = (0, 0) := rfl

/-- Definitional unfolding of `ScrimgerLGroup.unitOne`. -/
lemma unitOne_def : unitOne = ⟨1, (0, 0)⟩ := rfl

private lemma nsmul_n (k : ℕ) (x : ScrimgerLGroup) : (k • x).n = k • x.n := by
  induction k with
  | zero => simp
  | succ m ih => rw [succ_nsmul, add_n, ih, succ_nsmul]

private lemma nsmul_fiber_zero (k : ℕ) (q : ℤ × ℤ) :
    k • (⟨0, q⟩ : ScrimgerLGroup) = ⟨0, k • q⟩ := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ m ih =>
    rw [succ_nsmul, ih]
    refine ext (zero_add 0) ?_
    rw [add_v, paritySwap_zero, succ_nsmul]

/-- `unitOne = ⟨1, (0, 0)⟩` is a strong order unit of `ScrimgerLGroup`. -/
theorem isStrongOrderUnit_unitOne : Order.IsStrongOrderUnit unitOne := by
  rw [Order.isStrongOrderUnit_iff_exists_le]
  refine ⟨le_iff.mpr (Or.inl (by decide)), fun x ↦ ⟨x.n.toNat + 1, le_iff.mpr (Or.inl ?_)⟩⟩
  rw [nsmul_n, unitOne_n, nsmul_eq_mul, mul_one]
  omega

/-- `Fact (0 ≤ unitOne)` instance on `ScrimgerLGroup`. -/
instance instFactZeroLeUnitOne : Fact ((0 : ScrimgerLGroup) ≤ unitOne) :=
  ⟨isStrongOrderUnit_unitOne.nonneg⟩

/-- Single-interval `HasUniqueRoots` holds on `UnitIntervalPseudoMV ScrimgerLGroup unitOne`, even
though `ScrimgerLGroup` itself admits distinct elements with equal doubles,
demonstrating that `HasUniqueRoots (UnitIntervalPseudoMV G u)` for a single strong order unit `u`
is strictly weaker than group-wide root uniqueness. -/
theorem hasUniqueRoots_unitInterval_unitOne :
    HasUniqueRoots (UnitIntervalPseudoMV ScrimgerLGroup unitOne) := by
  intro k hk x y hx hy heq
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa only [one_nsmul] using heq
  · have hbound_x : (k • x.val).n ≤ 1 := by
      rcases le_iff.mp ((UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le k x).mp hx) with
        hlt | ⟨he, _⟩
      · exact hlt.le
      · exact he.le
    have hbound_y : (k • y.val).n ≤ 1 := by
      rcases le_iff.mp ((UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le k y).mp hy) with
        hlt | ⟨he, _⟩
      · exact hlt.le
      · exact he.le
    have hx_nonneg : 0 ≤ x.val.n := by
      rcases le_iff.mp x.val_nonneg with hlt | ⟨he, _⟩
      · exact hlt.le
      · exact he.le
    have hy_nonneg : 0 ≤ y.val.n := by
      rcases le_iff.mp y.val_nonneg with hlt | ⟨he, _⟩
      · exact hlt.le
      · exact he.le
    rw [nsmul_n, nsmul_eq_mul] at hbound_x hbound_y
    have hx_n : x.val.n = 0 := by nlinarith
    have hy_n : y.val.n = 0 := by nlinarith
    have hval_eq : k • x.val = k • y.val := by
      rw [← UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hx,
        ← UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hy, heq]
    have hxv : x.val = ⟨0, x.val.v⟩ := ext hx_n rfl
    have hyv : y.val = ⟨0, y.val.v⟩ := ext hy_n rfl
    rw [hxv, hyv, nsmul_fiber_zero, nsmul_fiber_zero] at hval_eq
    have hv_smul : k • x.val.v = k • y.val.v := congr_arg v hval_eq
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    have hp1 : x.val.v.1 = y.val.v.1 := by
      have h1 := congr_arg Prod.fst hv_smul
      simp only [nsmul_eq_mul] at h1
      exact mul_left_cancel₀ hk_ne h1
    have hp2 : x.val.v.2 = y.val.v.2 := by
      have h2 := congr_arg Prod.snd hv_smul
      simp only [nsmul_eq_mul] at h2
      exact mul_left_cancel₀ hk_ne h2
    exact UnitIntervalPseudoMV.ext (ext (hx_n.trans hy_n.symm) (Prod.ext hp1 hp2))

/-- `ScrimgerLGroup` does NOT have unique extraction of positive scalar roots. -/
theorem not_nsmul_right_injective :
    ¬ ∀ ⦃k : ℕ⦄, 1 ≤ k → Function.Injective (fun g : ScrimgerLGroup ↦ k • g) := by
  intro hinj
  obtain ⟨hne, heq⟩ := exists_ne_and_two_nsmul_eq
  exact hne (hinj (by omega) heq)

end ScrimgerLGroup

end UniqueRootsReflection

section QuotientUnitIntervals

namespace QuotientAddGroup

/-- Bundled canonical unital quotient $\ell$-group homomorphism `(G, u) → (G ⧸ I, mk u)` modulo an
$\ell$-ideal `I`. -/
def mkUnitalLatticeAddMonoidHom {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] (u : G) :
    UnitalLatticeAddMonoidHom G (G ⧸ I) u (QuotientAddGroup.mk (s := I) u) where
  toLatticeAddMonoidHom := LatticeAddMonoidHom.mkQ I
  map_unit' := rfl

/-- Evaluation of `mkUnitalLatticeAddMonoidHom I u` at `x : G` is `QuotientAddGroup.mk x`. -/
@[simp, grind =]
lemma mkUnitalLatticeAddMonoidHom_apply {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I]
    (u x : G) :
    mkUnitalLatticeAddMonoidHom I u x = QuotientAddGroup.mk (s := I) x := rfl

/-- Definitional unfolding of `mkUnitalLatticeAddMonoidHom I u`. -/
lemma mkUnitalLatticeAddMonoidHom_def {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] (u : G) :
    mkUnitalLatticeAddMonoidHom I u = ⟨LatticeAddMonoidHom.mkQ I, rfl⟩ := rfl

/-- Nonnegativity fact `0 ≤ mk u` in the quotient $\ell$-group `G ⧸ I` when `0 ≤ u`. -/
instance instFactZeroLeMk {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] {u : G}
    [Fact (0 ≤ u)] :
    Fact ((0 : G ⧸ I) ≤ QuotientAddGroup.mk (s := I) u) :=
  ⟨(QuotientAddGroup.nonneg_iff_negPart_mem I).mpr <| by
    rw [negPart_eq_zero.mpr (Fact.out : 0 ≤ u)]
    exact I.zero_mem⟩

end QuotientAddGroup

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- Canonical pseudo MV-algebra homomorphism
`UnitIntervalPseudoMV G u → UnitIntervalPseudoMV (G ⧸ I) (mk u)` induced by an $\ell$-ideal `I`. -/
def quotientMkHom (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    PseudoMVHom (UnitIntervalPseudoMV G u)
      (UnitIntervalPseudoMV (G ⧸ I) (QuotientAddGroup.mk (s := I) u)) :=
  mapHom (QuotientAddGroup.mkUnitalLatticeAddMonoidHom I u)

/-- Underlying quotient value of `quotientMkHom I x`. -/
@[simp, grind =]
lemma val_quotientMkHom_apply (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I]
    (x : UnitIntervalPseudoMV G u) :
    (quotientMkHom I x).val = QuotientAddGroup.mk (s := I) x.val := rfl

/-- Definitional unfolding of `quotientMkHom I` via `mapHom`. -/
lemma quotientMkHom_def (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    (quotientMkHom I : PseudoMVHom (UnitIntervalPseudoMV G u) _) =
      mapHom (QuotientAddGroup.mkUnitalLatticeAddMonoidHom I u) := rfl

/-- The quotient unit-interval homomorphism `quotientMkHom I` is surjective for every $\ell$-ideal
`I` of `G`. -/
theorem quotientMkHom_surjective (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    Function.Surjective (quotientMkHom (u := u) I) := by
  intro q
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective q.val
  refine ⟨⟨(g ⊔ 0) ⊓ u, le_inf le_sup_right Fact.out, inf_le_right⟩, ext ?_⟩
  rw [val_quotientMkHom_apply, QuotientAddGroup.mk_inf, QuotientAddGroup.mk_sup,
    QuotientAddGroup.mk_zero, hg, sup_eq_left.mpr q.val_nonneg, inf_eq_left.mpr q.val_le_unit]

/-- `quotientMkHom I x = 0` if and only if `x.val ∈ I`. -/
@[simp, grind =]
lemma quotientMkHom_eq_zero_iff (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I]
    (x : UnitIntervalPseudoMV G u) :
    quotientMkHom I x = 0 ↔ x.val ∈ I := by
  rw [UnitIntervalPseudoMV.ext_iff, val_quotientMkHom_apply, val_zero,
    QuotientAddGroup.eq_zero_iff]

/-- Two elements of `UnitIntervalPseudoMV G u` have equal images in
`UnitIntervalPseudoMV (G ⧸ I) (mk u)` iff both truncated differences `pSubL x y` and `pSubL y x`
lie in `I`. -/
theorem quotientMkHom_eq_iff (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I]
    (x y : UnitIntervalPseudoMV G u) :
    quotientMkHom I x = quotientMkHom I y ↔
      (PseudoMVAlgebra.pSubL x y).val ∈ I ∧ (PseudoMVAlgebra.pSubL y x).val ∈ I := by
  rw [UnitIntervalPseudoMV.ext_iff, val_quotientMkHom_apply, val_quotientMkHom_apply,
    QuotientAddGroup.eq, val_pSubL, val_pSubL]
  refine ⟨fun hmem ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hsub : x.val - y.val ∈ I := by
      have hc : x.val + -(-x.val + y.val) + -x.val ∈ I :=
        (inferInstance : I.Normal).conj_mem _ (I.neg_mem hmem) x.val
      simpa [sub_eq_add_neg, add_assoc] using hc
    have hp : (x.val - y.val)⁺ ∈ I := AddSubgroup.IsConvexLatticeSubgroup.posPart_mem hsub
    have hn : (x.val - y.val)⁻ ∈ I := AddSubgroup.IsConvexLatticeSubgroup.negPart_mem hsub
    have hn_eq : (y.val - x.val) ⊔ 0 = (x.val - y.val)⁻ := by
      rw [negPart_def, neg_sub]
    exact ⟨hp, hn_eq ▸ hn⟩
  · have hn_eq : (x.val - y.val)⁻ = (y.val - x.val) ⊔ 0 := by
      rw [negPart_def, neg_sub]
    have hsub : x.val - y.val ∈ I := by
      rw [← posPart_sub_negPart (x.val - y.val), hn_eq]
      exact I.sub_mem h1 h2
    have hc : -x.val + (x.val - y.val) + x.val ∈ I :=
      AddSubgroup.IsLatticeIdeal.conj_neg_add_mem x.val hsub
    have hneg : -y.val + x.val ∈ I := by simpa [sub_eq_add_neg, add_assoc] using hc
    simpa [neg_add_rev] using I.neg_mem hneg

/-- Under `hu : Order.IsStrongOrderUnit u`, an $\ell$-ideal `I` of `G` is prime iff the quotient
unit interval `UnitIntervalPseudoMV (G ⧸ I) (mk u)` is a pseudo MV-chain. -/
theorem isPrimeLatticeIdeal_iff_isPseudoMVChain_quotient (hu : Order.IsStrongOrderUnit u)
    (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    AddSubgroup.IsPrimeLatticeIdeal G I ↔
      IsPseudoMVChain (UnitIntervalPseudoMV (G ⧸ I) (QuotientAddGroup.mk (s := I) u)) := by
  have hu_quot : Order.IsStrongOrderUnit (QuotientAddGroup.mk (s := I) u) :=
    hu.map_surjective (LatticeAddMonoidHom.mkQ I)
      (LatticeAddMonoidHom.mkQ_surjective I)
  rw [← nontrivial_and_total_iff_isPseudoMVChain hu_quot, QuotientAddGroup.isTotal_iff,
    AddSubgroup.isPrimeLatticeIdeal_iff]
  have hnt : Nontrivial (G ⧸ I) ↔ I ≠ ⊤ := by
    rw [QuotientAddGroup.nontrivial_iff]
  exact ⟨fun ⟨_, hne, hp⟩ ↦ ⟨hnt.mpr hne, hp⟩, fun ⟨hnt', hp⟩ ↦ ⟨inferInstance, hnt.mp hnt', hp⟩⟩

end UnitIntervalPseudoMV

end QuotientUnitIntervals

section LIdealTraceUniqueness

namespace UnitIntervalPseudoMV

/-- Under `hu : Order.IsStrongOrderUnit u`, every $\ell$-ideal `I` of `G` is uniquely determined by
its trace on `UnitIntervalPseudoMV G u`. -/
theorem latticeIdeal_ext_of_unitInterval {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} (hu : Order.IsStrongOrderUnit u)
    {I₁ I₂ : AddSubgroup G} [AddSubgroup.IsLatticeIdeal G I₁] [AddSubgroup.IsLatticeIdeal G I₂]
    (htrace : ∀ x : UnitIntervalPseudoMV G u, x.val ∈ I₁ ↔ x.val ∈ I₂) :
    I₁ = I₂ := by
  have hsub : ∀ {J₁ J₂ : AddSubgroup G}
      [AddSubgroup.IsLatticeIdeal G J₁] [AddSubgroup.IsLatticeIdeal G J₂],
      (∀ x : UnitIntervalPseudoMV G u, x.val ∈ J₁ → x.val ∈ J₂) → J₁ ≤ J₂ := by
    intro J₁ J₂ _ _ h g hg
    have habs : |g| ∈ J₁ := AddSubgroup.IsConvexLatticeSubgroup.abs_mem hg
    obtain ⟨l, hl⟩ := exists_list_map_val_sum_eq hu (abs_nonneg g)
    have hmem_all : ∀ x ∈ l, x.val ∈ J₂ := fun x hx ↦ by
      have hx_le : x.val ≤ |g| := by
        rw [← hl]
        have hle_sum : ∀ {ys : List (UnitIntervalPseudoMV G u)},
            x ∈ ys → x.val ≤ (ys.map val).sum := by
          intro ys hmem
          induction ys with
          | nil => simp at hmem
          | cons y ys ih =>
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact le_add_of_nonneg_right (List.sum_nonneg fun z hz ↦ by
                obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact w.val_nonneg)
            · exact (ih hmem').trans (le_add_of_nonneg_left y.val_nonneg)
        exact hle_sum hx
      exact h x (AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le x.val_nonneg hx_le habs)
    have habs2 : |g| ∈ J₂ := by
      rw [← hl]
      exact J₂.list_sum_mem fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact hmem_all x hx
    exact (AddSubgroup.IsConvexLatticeSubgroup.abs_mem_iff (H := J₂)).mp habs2
  exact le_antisymm (hsub fun x ↦ (htrace x).mp) (hsub fun x ↦ (htrace x).mpr)

end UnitIntervalPseudoMV

end LIdealTraceUniqueness

section BoundedProductUnitIntervals

namespace UnitIntervalPseudoMV

variable {ι : Type*} {G : ι → Type*}
  [∀ i, AddGroup (G i)] [∀ i, Lattice (G i)] [∀ i, AddLeftMono (G i)] [∀ i, AddRightMono (G i)]
  {u : ∀ i, G i} [∀ i, Fact (0 ≤ u i)]

/-- Fact `0 ≤ AddSubgroup.boundedPiUnit` equipping the unit interval of `AddSubgroup.boundedPi u`
with its `PseudoMVAlgebra` structure. -/
instance instFactZeroLeBoundedPiUnit :
    Fact ((0 : AddSubgroup.boundedPi u) ≤
      AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i))) :=
  ⟨(AddSubgroup.isStrongOrderUnit_boundedPiUnit
    (fun i : ι ↦ (Fact.out : 0 ≤ u i))).nonneg⟩

/-- Canonical isomorphism identifying the unit interval of the bounded product $\ell$-group
`(AddSubgroup.boundedPi u, AddSubgroup.boundedPiUnit ...)` with the full direct product
`∀ i, UnitIntervalPseudoMV (G i) (u i)`. -/
def boundedPiEquiv :
    PseudoMVEquiv
      (UnitIntervalPseudoMV (AddSubgroup.boundedPi u)
        (AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i))))
      (∀ i, UnitIntervalPseudoMV (G i) (u i)) where
  toFun x i := ⟨x.val.val i, x.val_nonneg i, x.val_le_unit i⟩
  invFun y :=
    ⟨⟨fun i ↦ (y i).val, 1, fun i ↦ by
        rw [one_nsmul, abs_of_nonneg (y i).val_nonneg]
        exact (y i).val_le_unit⟩,
     fun i ↦ (y i).val_nonneg,
     fun i ↦ (y i).val_le_unit⟩
  left_inv x := ext (Subtype.ext rfl)
  right_inv y := funext fun _ ↦ ext rfl
  map_add' _ _ := funext fun _ ↦ ext rfl
  map_pNegL' _ := funext fun _ ↦ ext rfl
  map_pNegR' _ := funext fun _ ↦ ext rfl

/-- Underlying `i`-th coordinate value of `boundedPiEquiv x`. -/
@[simp, grind =]
lemma val_boundedPiEquiv_apply
    (x : UnitIntervalPseudoMV (AddSubgroup.boundedPi u)
      (AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i))))
    (i : ι) :
    (boundedPiEquiv x i).val = x.val.val i := rfl

/-- Underlying `i`-th coordinate value of `boundedPiEquiv.symm y`. -/
@[simp, grind =]
lemma coe_val_boundedPiEquiv_symm_apply (y : ∀ i, UnitIntervalPseudoMV (G i) (u i)) (i : ι) :
    ((boundedPiEquiv.symm y).val : ∀ j, G j) i = (y i).val := rfl

/-- Definitional unfolding of `boundedPiEquiv x i`. -/
lemma boundedPiEquiv_def
    (x : UnitIntervalPseudoMV (AddSubgroup.boundedPi u)
      (AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i))))
    (i : ι) :
    boundedPiEquiv x i = ⟨x.val.val i, x.val_nonneg i, x.val_le_unit i⟩ := rfl

/-- Unital $\ell$-group reconstruction for direct products: if `(K, v)` is a unital $\ell$-group
(`hv : Order.IsStrongOrderUnit v`) whose unit interval `UnitIntervalPseudoMV K v` is isomorphic to
`∀ i, UnitIntervalPseudoMV (G i) (u i)`, then `(K, v)` is isomorphic as a unital $\ell$-group to
`(AddSubgroup.boundedPi u, AddSubgroup.boundedPiUnit ...)`. -/
noncomputable def boundedPiReconstructionEquiv
    {K : Type*} [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K] {v : K}
    [Fact (0 ≤ v)] (hv : Order.IsStrongOrderUnit v)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV K v) (∀ i, UnitIntervalPseudoMV (G i) (u i))) :
    UnitalOrderAddMonoidIso K (AddSubgroup.boundedPi u) v
      (AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i))) :=
  liftUnitalEquiv hv
    (AddSubgroup.isStrongOrderUnit_boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i)))
    (e.trans boundedPiEquiv.symm)

/-- Coordinate evaluation of `boundedPiReconstructionEquiv hv e` on elements of
`UnitIntervalPseudoMV K v`. -/
@[simp, grind =]
lemma coe_boundedPiReconstructionEquiv_val
    {K : Type*} [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K] {v : K}
    [Fact (0 ≤ v)] (hv : Order.IsStrongOrderUnit v)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV K v) (∀ i, UnitIntervalPseudoMV (G i) (u i)))
    (x : UnitIntervalPseudoMV K v) (i : ι) :
    ((boundedPiReconstructionEquiv hv e x.val : AddSubgroup.boundedPi u) : ∀ j, G j) i =
      (e x i).val := by
  rw [boundedPiReconstructionEquiv, liftUnitalEquiv_val, PseudoMVEquiv.trans_apply,
    coe_val_boundedPiEquiv_symm_apply]

/-- Evaluation of `(boundedPiReconstructionEquiv hv e).symm` on elements of the bounded-product unit
interval. -/
@[simp, grind =]
lemma boundedPiReconstructionEquiv_symm_val
    {K : Type*} [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K] {v : K}
    [Fact (0 ≤ v)] (hv : Order.IsStrongOrderUnit v)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV K v) (∀ i, UnitIntervalPseudoMV (G i) (u i)))
    (y : UnitIntervalPseudoMV (AddSubgroup.boundedPi u)
      (AddSubgroup.boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i)))) :
    (boundedPiReconstructionEquiv hv e).symm y.val =
      (e.symm (boundedPiEquiv y)).val := by
  rw [boundedPiReconstructionEquiv, liftUnitalEquiv_symm_val]
  rfl

/-- Definitional unfolding of `boundedPiReconstructionEquiv hv e` via `liftUnitalEquiv`. -/
lemma boundedPiReconstructionEquiv_def
    {K : Type*} [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K] {v : K}
    [Fact (0 ≤ v)] (hv : Order.IsStrongOrderUnit v)
    (e : PseudoMVEquiv (UnitIntervalPseudoMV K v) (∀ i, UnitIntervalPseudoMV (G i) (u i))) :
    boundedPiReconstructionEquiv hv e =
      liftUnitalEquiv hv
        (AddSubgroup.isStrongOrderUnit_boundedPiUnit (fun i : ι ↦ (Fact.out : 0 ≤ u i)))
        (e.trans boundedPiEquiv.symm) := rfl

end UnitIntervalPseudoMV

end BoundedProductUnitIntervals
