module

public import PaperLib.Order.Lattice.InvolutionKleeneLattice
public import PaperLib.Order.Lattice.ModularHeightTwo

/-!
# Involution and Orthomodular Structures on Horizontal Sums and $\mathcal{M}_{\kappa + \kappa}$

Building on `HorizontalSum`, `ModularM`, and `OrthomodularLattice`, this module equips horizontal
sums of bounded involution lattices and height-two modular lattices over paired index types with
their canonical involution, pseudo-Kleene, and orthomodular structures:

1. **Horizontal sums (`HorizontalSum.inv`, `HorizontalSum.instOrthomodularLattice`)**:
   - Componentwise involution `HorizontalSum.inv` swapping `bot` and `top` and acting via
     `InvolutionLattice.inv` inside each summand `L i`, cross-summand pseudo-Kleene constructor
     `HorizontalSum.pseudoKleeneAlgebraOfCrossCond`, componentwise orthomodular lattice instance
     `HorizontalSum.instOrthomodularLattice`, and an explicit nontrivial example
     (`HorizontalSum.exists_nontrivial_orthomodular`).
2. **Pair-swapping orthocomplementation on $\mathcal{M}_{\kappa + \kappa}$ (`ModularM.pairInv`)**:
   - Pair-swapping involution `ModularM.pairInv` exchanging `atom (Sum.inl i)` and
     `atom (Sum.inr i)`, inducing `ModularM.instOrthomodularLatticeSum` and
     `ModularM.invConOrderIsoSum` unconditionally for every index type `κ`, with congruence
     simplicity for `[Nontrivial κ]` (`ModularM.instIsSimpleOrderInvLatticeConSum`) and failure at
     `κ = Unit` (`ModularM.not_isSimpleOrder_invLatticeCon_unit_sum_unit`).

## Main declarations

- `HorizontalSum.inv`, `HorizontalSum.instBoundedInvolutionLattice`, `HorizontalSum.involution_inl`,
  `HorizontalSum.pseudoKleeneAlgebraOfCrossCond`, `HorizontalSum.instOrthomodularLattice`,
  `HorizontalSum.instPseudoKleeneAlgebra`: componentwise involution, pseudo-Kleene, and orthomodular
  structures on $\boxplus_{i \in I} L_i$.
- `ModularM.pairInv`, `ModularM.instBoundedInvolutionLatticeSum`,
  `ModularM.instOrthomodularLatticeSum`, `ModularM.instPseudoKleeneAlgebraSum`,
  `ModularM.invConOrderIsoSum`: pair-swapping orthocomplementation and Bruns–Harding congruence
  isomorphism $\mathrm{Con}_{\mathbb{IL}}(\mathcal{M}_{\kappa + \kappa}) \simeq_o
  \mathrm{Con}(\mathcal{M}_{\kappa + \kappa})$.
- `ModularM.isSimpleLattice_sum`, `ModularM.instIsSimpleOrderInvLatticeConSum`,
  `ModularM.card_invLatticeCon_sum`, `ModularM.isSimpleOrder_invLatticeCon_fin_two`,
  `ModularM.not_isSimpleOrder_invLatticeCon_unit_sum_unit`: involution congruence simplicity for
  $|\kappa| \ge 2$ and failure at $|\kappa| = 1$.

## References

* Dominika Burešová, *A countable Boolean algebra that is Reichenbach's common cause complete*,
  arXiv:2501.14567 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section HorizontalSumInvolution

namespace HorizontalSum

variable {I : Type*} {L : I → Type*} [∀ i, BoundedInvolutionLattice (L i)]

/-- Componentwise involution on `HorizontalSum L` swapping `bot` and `top` and applying
`InvolutionLattice.inv` inside each summand `L i`. -/
def inv : HorizontalSum L → HorizontalSum L
  | bot => top
  | mid i x hbot htop =>
    mid i (InvolutionLattice.inv x)
      (mt InvolutionLattice.inv_eq_bot_iff.mp htop)
      (mt InvolutionLattice.inv_eq_top_iff.mp hbot)
  | top => bot

/-- `HorizontalSum.inv` sends $\bot$ to $\top$. -/
@[simp, grind =] lemma inv_bot_eq : inv (⊥ : HorizontalSum L) = ⊤ := rfl

/-- `HorizontalSum.inv` sends $\top$ to $\bot$. -/
@[simp, grind =] lemma inv_top_eq : inv (⊤ : HorizontalSum L) = ⊥ := rfl

/-- Evaluation of `HorizontalSum.inv` on an interior element `HorizontalSum.mid`. -/
@[simp, grind =]
lemma inv_mid (i : I) (x : L i) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    inv (mid i x hbot htop : HorizontalSum L) = mid i (InvolutionLattice.inv x)
      (mt InvolutionLattice.inv_eq_bot_iff.mp htop)
      (mt InvolutionLattice.inv_eq_top_iff.mp hbot) := rfl

/-- The componentwise involution `HorizontalSum.inv` on `HorizontalSum L` is involutive. -/
@[simp, grind =]
lemma inv_inv (z : HorizontalSum L) : inv (inv z) = z := by
  rcases z with _ | ⟨i, x, hbot, htop⟩ | _ <;> simp [inv]

/-- The componentwise involution `HorizontalSum.inv` on `HorizontalSum L` is order-reversing. -/
lemma inv_antitone ⦃z w : HorizontalSum L⦄ (hzw : z ≤ w) : inv w ≤ inv z := by
  rcases z with _ | ⟨i, x, hx₁, hx₂⟩ | _ <;> rcases w with _ | ⟨j, y, hy₁, hy₂⟩ | _
  all_goals try exact le_def.mpr trivial
  all_goals try exact False.elim (le_def.mp hzw)
  rcases mid_le_mid_iff.mp hzw with ⟨rfl, hxy⟩
  exact mid_le_mid_iff.mpr ⟨rfl, InvolutionLattice.inv_antitone hxy⟩

/- Safe global instance: canonical componentwise bounded involution on `HorizontalSum L`. -/
/-- Bounded involution lattice structure on `HorizontalSum L` induced by a family of bounded
involution lattices `L i`. -/
noncomputable instance instBoundedInvolutionLattice :
    BoundedInvolutionLattice (HorizontalSum L) where
  inv := inv
  inv_antitone := inv_antitone
  inv_inv := inv_inv

/-- Involution lattice structure on `HorizontalSum L`. -/
noncomputable instance instInvolutionLattice : InvolutionLattice (HorizontalSum L) :=
  instBoundedInvolutionLattice.toInvolutionLattice

/-- `InvolutionLattice.inv` sends $\bot$ to $\top$ in `HorizontalSum L`. -/
@[simp, grind =]
lemma involution_bot : InvolutionLattice.inv (⊥ : HorizontalSum L) = ⊤ := rfl

/-- `InvolutionLattice.inv` sends $\top$ to $\bot$ in `HorizontalSum L`. -/
@[simp, grind =]
lemma involution_top : InvolutionLattice.inv (⊤ : HorizontalSum L) = ⊥ := rfl

/-- Evaluation of `InvolutionLattice.inv` on an interior element `HorizontalSum.mid`. -/
@[simp, grind =]
lemma involution_mid (i : I) (x : L i) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    InvolutionLattice.inv (mid i x hbot htop : HorizontalSum L) = mid i (InvolutionLattice.inv x)
      (mt InvolutionLattice.inv_eq_bot_iff.mp htop)
      (mt InvolutionLattice.inv_eq_top_iff.mp hbot) := rfl

/-- For any nontrivial summand `L i`, the canonical inclusion `HorizontalSum.inl i` intertwines
`InvolutionLattice.inv`. -/
@[simp, grind =]
lemma involution_inl (i : I) [Nontrivial (L i)] (x : L i) :
    InvolutionLattice.inv (inl i x : HorizontalSum L) = inl i (InvolutionLattice.inv x) := by
  by_cases hbot : x = ⊥
  · subst hbot; rw [inl_bot, involution_bot, InvolutionLattice.inv_bot, inl_top]
  · by_cases htop : x = ⊤
    · subst htop; rw [inl_top, involution_top, InvolutionLattice.inv_top, inl_bot]
    · have hbot' : InvolutionLattice.inv x ≠ ⊥ := mt InvolutionLattice.inv_eq_bot_iff.mp htop
      have htop' : InvolutionLattice.inv x ≠ ⊤ := mt InvolutionLattice.inv_eq_top_iff.mp hbot
      rw [inl_of_ne_bot_of_ne_top i hbot htop, inl_of_ne_bot_of_ne_top i hbot' htop',
        involution_mid]

/-- For any interior element `HorizontalSum.mid i x hx₁ hx₂` of `HorizontalSum L`, its meet with
its involution equals `HorizontalSum.inl i (x ⊓ InvolutionLattice.inv x)`. -/
lemma mid_inf_inv_mid (i : I) (x : L i) (hx₁ : x ≠ ⊥) (hx₂ : x ≠ ⊤) :
    (mid i x hx₁ hx₂ : HorizontalSum L) ⊓
      InvolutionLattice.inv (mid i x hx₁ hx₂ : HorizontalSum L) =
      inl i (x ⊓ InvolutionLattice.inv x) := by
  have h₁ := inl_of_ne_bot_of_ne_top (L := L) i hx₁ hx₂
  have h₂ := inl_of_ne_bot_of_ne_top (L := L) i (mt InvolutionLattice.inv_eq_bot_iff.mp hx₂)
    (mt InvolutionLattice.inv_eq_top_iff.mp hx₁)
  rw [involution_mid, ← h₁, ← h₂, inl_inf_inl_same]

/-- For any interior element `HorizontalSum.mid i x hx₁ hx₂` of `HorizontalSum L`, its join with
its involution equals `HorizontalSum.inl i (x ⊔ InvolutionLattice.inv x)`. -/
lemma mid_sup_inv_mid (i : I) (x : L i) (hx₁ : x ≠ ⊥) (hx₂ : x ≠ ⊤) :
    (mid i x hx₁ hx₂ : HorizontalSum L) ⊔
      InvolutionLattice.inv (mid i x hx₁ hx₂ : HorizontalSum L) =
      inl i (x ⊔ InvolutionLattice.inv x) := by
  have h₁ := inl_of_ne_bot_of_ne_top (L := L) i hx₁ hx₂
  have h₂ := inl_of_ne_bot_of_ne_top (L := L) i (mt InvolutionLattice.inv_eq_bot_iff.mp hx₂)
    (mt InvolutionLattice.inv_eq_top_iff.mp hx₁)
  rw [involution_mid, ← h₁, ← h₂, inl_sup_inl_same]

end HorizontalSum

end HorizontalSumInvolution

section HorizontalSumOrthomodular

namespace HorizontalSum

variable {I : Type*} {L : I → Type*}

/-- Construct a `PseudoKleeneAlgebra` on `HorizontalSum L` when each summand is a pseudo-Kleene
algebra and interior elements of distinct summands satisfy $x \wedge x' = \bot$ or
$y \vee y' = \top$. -/
@[instance_reducible]
noncomputable def pseudoKleeneAlgebraOfCrossCond [∀ i, PseudoKleeneAlgebra (L i)]
    (hcross : ∀ ⦃i j : I⦄, i ≠ j → ∀ (x : L i) (y : L j), x ≠ ⊥ → x ≠ ⊤ → y ≠ ⊥ → y ≠ ⊤ →
      x ⊓ InvolutionLattice.inv x = ⊥ ∨ y ⊔ InvolutionLattice.inv y = ⊤) :
    PseudoKleeneAlgebra (HorizontalSum L) where
  kleene_cond z w := by
    classical
    rcases z with _ | ⟨i, x, hx₁, hx₂⟩ | _
    · exact bot_le
    · rcases w with _ | ⟨j, y, hy₁, hy₂⟩ | _
      · exact le_top
      · rw [mid_inf_inv_mid, mid_sup_inv_mid]
        by_cases hij : i = j
        · subst hij; exact (inl i).monotone (PseudoKleeneAlgebra.inf_inv_le_sup_inv x y)
        · rcases hcross hij x y hx₁ hx₂ hy₁ hy₂ with hinf | hsup
          · rw [hinf, inl_bot]; exact bot_le
          · have htop_ne_bot : (⊤ : L j) ≠ ⊥ := fun h ↦ hy₁ (le_bot_iff.mp (h ▸ le_top))
            rw [hsup, inl_top_of_ne_bot htop_ne_bot]; exact le_top
      · exact le_top
    · exact bot_le

/- Safe global instance: horizontal sums preserve orthomodular structure componentwise. -/
/-- If every summand `L i` is an orthomodular lattice, then `HorizontalSum L` is an orthomodular
lattice. -/
noncomputable instance instOrthomodularLattice [∀ i, OrthomodularLattice (L i)] :
    OrthomodularLattice (HorizontalSum L) where
  inf_inv_self z := by
    rcases z with _ | ⟨i, x, hx₁, hx₂⟩ | _ <;>
      first | rfl | rw [mid_inf_inv_mid, OrthomodularLattice.inf_inv_self, inl_bot]
  orthomodular z w hzw := by
    rcases z with _ | ⟨i, x, hx₁, hx₂⟩ | _
    · rw [bot_eq_bot, involution_bot, bot_sup_eq, inf_top_eq]
    · rcases w with _ | ⟨j, y, hy₁, hy₂⟩ | _
      · exact False.elim (le_def.mp hzw)
      · obtain ⟨rfl, hxy⟩ := mid_le_mid_iff.mp hzw
        have hxy' : x ≤ y := hxy
        have h₁ := inl_of_ne_bot_of_ne_top (L := L) i hx₁ hx₂
        have h₂ := inl_of_ne_bot_of_ne_top (L := L) i hy₁ hy₂
        have h₃ := inl_of_ne_bot_of_ne_top (L := L) i (mt InvolutionLattice.inv_eq_bot_iff.mp hx₂)
          (mt InvolutionLattice.inv_eq_top_iff.mp hx₁)
        rw [involution_mid, ← h₁, ← h₂, ← h₃, inl_inf_inl_same, inl_sup_inl_same,
          ← OrthomodularLattice.orthomodular hxy']
      · have htop_ne_bot : (⊤ : L i) ≠ ⊥ := fun h ↦ hx₁ (le_bot_iff.mp (h ▸ le_top))
        rw [top_eq_top, top_inf_eq, ← top_eq_top, mid_sup_inv_mid,
          OrthomodularLattice.sup_inv_self, inl_top_of_ne_bot htop_ne_bot]
        rfl
    · rcases w with _ | ⟨j, y, hy₁, hy₂⟩ | _
      · exact False.elim (le_def.mp hzw)
      · exact False.elim (le_def.mp hzw)
      · rw [top_eq_top, top_sup_eq]

/-- If every summand `L i` is an orthomodular lattice, then `HorizontalSum L` is a pseudo-Kleene
algebra. -/
noncomputable instance instPseudoKleeneAlgebra [∀ i, OrthomodularLattice (L i)] :
    PseudoKleeneAlgebra (HorizontalSum L) :=
  OrthomodularLattice.toPseudoKleeneAlgebra

/-- Non-vacuity witness: the horizontal sum of two copies of `Bool × Bool` is a nontrivial
orthomodular lattice with interior elements satisfying orthocomplementation. -/
theorem exists_nontrivial_orthomodular :
    ∃ (I : Type) (_ : Nontrivial I) (L : I → Type) (_ : ∀ i, OrthomodularLattice (L i))
      (_ : ∀ i, Nontrivial (L i)) (u : HorizontalSum L),
      u ≠ ⊥ ∧ u ≠ ⊤ ∧ u ⊓ InvolutionLattice.inv u = ⊥ ∧ u ⊔ InvolutionLattice.inv u = ⊤ :=
  ⟨Bool, inferInstance, fun _ ↦ Bool × Bool, inferInstance, inferInstance,
    mid false (true, false) (by decide) (by decide),
    mid_ne_bot _ _ _ _, mid_ne_top _ _ _ _,
    OrthomodularLattice.inf_inv_self _, OrthomodularLattice.sup_inv_self _⟩

end HorizontalSum

end HorizontalSumOrthomodular

section ModularMInvolution

open Cardinal

namespace ModularM

variable {κ : Type*}

/-- Pair-swapping involution on `ModularM (κ ⊕ κ)` ($\mathcal{M}_{\kappa+\kappa}$) swapping `bot`
and `top` and swapping `atom (Sum.inl i)` with `atom (Sum.inr i)`. -/
def pairInv : ModularM (κ ⊕ κ) → ModularM (κ ⊕ κ)
  | bot => top
  | atom (Sum.inl i) => atom (Sum.inr i)
  | atom (Sum.inr i) => atom (Sum.inl i)
  | top => bot

/-- `ModularM.pairInv` sends `bot` to `top`. -/
@[simp, grind =] lemma pairInv_bot : pairInv (bot : ModularM (κ ⊕ κ)) = top := rfl

/-- `ModularM.pairInv` sends `top` to `bot`. -/
@[simp, grind =] lemma pairInv_top : pairInv (top : ModularM (κ ⊕ κ)) = bot := rfl

/-- `ModularM.pairInv` sends a left-indexed atom `atom (Sum.inl i)` to `atom (Sum.inr i)`. -/
@[simp, grind =]
lemma pairInv_atom_inl (i : κ) :
    pairInv (atom (Sum.inl i) : ModularM (κ ⊕ κ)) = atom (Sum.inr i) := rfl

/-- `ModularM.pairInv` sends a right-indexed atom `atom (Sum.inr i)` to `atom (Sum.inl i)`. -/
@[simp, grind =]
lemma pairInv_atom_inr (i : κ) :
    pairInv (atom (Sum.inr i) : ModularM (κ ⊕ κ)) = atom (Sum.inl i) := rfl

/-- The pair-swapping involution `ModularM.pairInv` on `ModularM (κ ⊕ κ)` is involutive. -/
@[simp, grind =]
lemma pairInv_pairInv (x : ModularM (κ ⊕ κ)) : pairInv (pairInv x) = x := by
  rcases x with _ | (i | i) | _ <;> rfl

/-- The pair-swapping involution `ModularM.pairInv` on `ModularM (κ ⊕ κ)` is order-reversing. -/
lemma pairInv_antitone ⦃x y : ModularM (κ ⊕ κ)⦄ (hxy : x ≤ y) : pairInv y ≤ pairInv x := by
  rcases le_def.mp hxy with rfl | rfl | rfl <;>
    first | exact le_top | exact bot_le | exact le_rfl

/- Safe global instance: canonical pair-swapping involution on `ModularM (κ ⊕ κ)`. -/
/-- Bounded involution lattice structure on `ModularM (κ ⊕ κ)` ($\mathcal{M}_{\kappa+\kappa}$). -/
noncomputable instance instBoundedInvolutionLatticeSum :
    BoundedInvolutionLattice (ModularM (κ ⊕ κ)) where
  inv := pairInv
  inv_antitone := pairInv_antitone
  inv_inv := pairInv_pairInv

/-- Involution lattice structure on `ModularM (κ ⊕ κ)`. -/
noncomputable instance instInvolutionLatticeSum : InvolutionLattice (ModularM (κ ⊕ κ)) :=
  instBoundedInvolutionLatticeSum.toInvolutionLattice

/-- `InvolutionLattice.inv` sends `bot` to `top` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =]
lemma involution_bot_sum : InvolutionLattice.inv (bot : ModularM (κ ⊕ κ)) = top := rfl

/-- `InvolutionLattice.inv` sends `top` to `bot` in `ModularM (κ ⊕ κ)`. -/
@[simp, grind =]
lemma involution_top_sum : InvolutionLattice.inv (top : ModularM (κ ⊕ κ)) = bot := rfl

/-- `InvolutionLattice.inv` sends `atom (Sum.inl i)` to `atom (Sum.inr i)` in
`ModularM (κ ⊕ κ)`. -/
@[simp, grind =]
lemma involution_atom_inl (i : κ) :
    InvolutionLattice.inv (atom (Sum.inl i) : ModularM (κ ⊕ κ)) = atom (Sum.inr i) := rfl

/-- `InvolutionLattice.inv` sends `atom (Sum.inr i)` to `atom (Sum.inl i)` in
`ModularM (κ ⊕ κ)`. -/
@[simp, grind =]
lemma involution_atom_inr (i : κ) :
    InvolutionLattice.inv (atom (Sum.inr i) : ModularM (κ ⊕ κ)) = atom (Sum.inl i) := rfl

/- Safe global instance: for every index type `κ`, the pair-swapping involution makes
`ModularM (κ ⊕ κ)` an orthomodular lattice unconditionally. -/
/-- `ModularM (κ ⊕ κ)` ($\mathcal{M}_{\kappa+\kappa}$) with the pair-swapping involution is an
orthomodular lattice for arbitrary `κ`. -/
noncomputable instance instOrthomodularLatticeSum : OrthomodularLattice (ModularM (κ ⊕ κ)) where
  inf_inv_self x := by
    rcases x with _ | (i | i) | _
    exacts [bot_inf top, atom_inf_atom_of_ne Sum.inl_ne_inr,
      atom_inf_atom_of_ne Sum.inr_ne_inl, top_inf bot]
  orthomodular x y hxy := by
    rcases le_def.mp hxy with rfl | rfl | rfl
    · have hinv : InvolutionLattice.inv (bot : ModularM (κ ⊕ κ)) = top := rfl
      rw [hinv, bot_sup, inf_top]
    · rw [top_inf]
      rcases x with _ | (i | i) | _
      exacts [(bot_sup top).symm, (atom_sup_atom_of_ne Sum.inl_ne_inr).symm,
        (atom_sup_atom_of_ne Sum.inr_ne_inl).symm, (top_sup bot).symm]
    · have hbot : x ⊓ InvolutionLattice.inv x = bot := by
        rcases x with _ | (i | i) | _
        exacts [bot_inf top, atom_inf_atom_of_ne Sum.inl_ne_inr,
          atom_inf_atom_of_ne Sum.inr_ne_inl, top_inf bot]
      rw [hbot, sup_bot]

/-- `ModularM (κ ⊕ κ)` ($\mathcal{M}_{\kappa+\kappa}$) is a pseudo-Kleene algebra for arbitrary
`κ`. -/
noncomputable instance instPseudoKleeneAlgebraSum : PseudoKleeneAlgebra (ModularM (κ ⊕ κ)) :=
  OrthomodularLattice.toPseudoKleeneAlgebra

variable (κ) in
/-- Canonical order isomorphism $\mathrm{Con}_{\mathbb{IL}}(\mathcal{M}_{\kappa+\kappa}) \simeq_o
\mathrm{Con}(\mathcal{M}_{\kappa+\kappa})$ on `ModularM (κ ⊕ κ)` for arbitrary `κ`. -/
noncomputable def invConOrderIsoSum :
    InvLatticeCon (ModularM (κ ⊕ κ)) ≃o LatticeCon (ModularM (κ ⊕ κ)) :=
  OrthomodularLattice.invLatticeConOrderIso (ModularM (κ ⊕ κ))

variable (κ) in
/-- Definitional unfolding of `ModularM.invConOrderIsoSum`. -/
lemma invConOrderIsoSum_def :
    invConOrderIsoSum κ = OrthomodularLattice.invLatticeConOrderIso (ModularM (κ ⊕ κ)) := rfl

/-- Evaluation of `ModularM.invConOrderIsoSum` on an involution congruence. -/
@[simp, grind =]
lemma invConOrderIsoSum_apply (c : InvLatticeCon (ModularM (κ ⊕ κ))) :
    invConOrderIsoSum κ c = c.toLatticeCon := rfl

/-- Evaluation of the inverse of `ModularM.invConOrderIsoSum` on a lattice congruence. -/
@[simp, grind =]
lemma invConOrderIsoSum_symm_apply (c : LatticeCon (ModularM (κ ⊕ κ))) :
    (invConOrderIsoSum κ).symm c = OrthomodularLattice.invLatticeConOfLatticeCon c := rfl

/-- Whenever `κ` is nontrivial (has at least two distinct elements), `ModularM (κ ⊕ κ)` is a simple
lattice. -/
theorem isSimpleLattice_sum [Nontrivial κ] : IsSimpleLattice (ModularM (κ ⊕ κ)) := by
  obtain ⟨i₁, i₂, h₁₂⟩ := exists_pair_ne κ
  exact isSimpleLattice_of_exists_three (i₁ := Sum.inl i₁) (i₂ := Sum.inr i₁) (i₃ := Sum.inl i₂)
    Sum.inl_ne_inr (fun h ↦ h₁₂ (Sum.inl.inj h)) Sum.inr_ne_inl

/- Safe global instance: `InvLatticeCon (ModularM (κ ⊕ κ))` is a simple order whenever `κ` is
nontrivial, transferred from `LatticeCon.isSimpleOrder_iff` via `invConOrderIsoSum`. -/
/-- Whenever `κ` is nontrivial, the involution congruence lattice
`InvLatticeCon (ModularM (κ ⊕ κ))` is a simple order. -/
instance instIsSimpleOrderInvLatticeConSum [Nontrivial κ] :
    IsSimpleOrder (InvLatticeCon (ModularM (κ ⊕ κ))) := by
  have hS : IsSimpleOrder (LatticeCon (ModularM (κ ⊕ κ))) :=
    (LatticeCon.isSimpleOrder_iff (L := ModularM (κ ⊕ κ))).mpr isSimpleLattice_sum
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦
        hS.bot_ne_top (by simpa using congr_arg (invConOrderIsoSum κ) h)⟩
      eq_bot_or_eq_top := fun c ↦
        (hS.eq_bot_or_eq_top c.toLatticeCon).imp
          (fun h ↦ InvLatticeCon.toLatticeCon_injective h)
          (fun h ↦ InvLatticeCon.toLatticeCon_injective h) }

/-- Whenever `κ` is nontrivial, `#(InvLatticeCon (ModularM (κ ⊕ κ))) = 2`. -/
theorem card_invLatticeCon_sum (κ : Type*) [Nontrivial κ] :
    #(InvLatticeCon (ModularM (κ ⊕ κ))) = 2 := by
  rw [Cardinal.mk_congr (invConOrderIsoSum κ).toEquiv]
  exact (isSimpleLattice_iff_card_eq_two (ModularM (κ ⊕ κ))).mp isSimpleLattice_sum

/-- Positive concrete witness at $|\kappa| = 2$: `InvLatticeCon (ModularM (Fin 2 ⊕ Fin 2))` is a
simple order. -/
theorem isSimpleOrder_invLatticeCon_fin_two :
    IsSimpleOrder (InvLatticeCon (ModularM (Fin 2 ⊕ Fin 2))) := inferInstance

/-- Negative concrete witness at $|\kappa| = 1$: `InvLatticeCon (ModularM (Unit ⊕ Unit))` is not a
simple order, because `invConOrderIsoSum Unit` identifies it with
`LatticeCon (ModularM (Unit ⊕ Unit))` which contains the proper nontrivial congruence `fstCon`. -/
theorem not_isSimpleOrder_invLatticeCon_unit_sum_unit :
    ¬ IsSimpleOrder (InvLatticeCon (ModularM (Unit ⊕ Unit))) := by
  intro hS
  apply not_isSimpleOrder_latticeCon_unit_sum_unit
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦
        hS.bot_ne_top (by simpa using congr_arg (invConOrderIsoSum Unit).symm h)⟩
      eq_bot_or_eq_top := fun c ↦ by
        rcases hS.eq_bot_or_eq_top ((invConOrderIsoSum Unit).symm c) with h | h
        · left; simpa using congr_arg (invConOrderIsoSum Unit) h
        · right; simpa using congr_arg (invConOrderIsoSum Unit) h }

/-- Satisfiability witness on a nontrivial index type (`Fin 2`) for simplicity of
`InvLatticeCon (ModularM (κ ⊕ κ))`. -/
theorem exists_isSimpleOrder_invLatticeCon_sum :
    ∃ (κ : Type) (_ : Nontrivial κ) (_ : Nontrivial (ModularM (κ ⊕ κ))),
      IsSimpleOrder (InvLatticeCon (ModularM (κ ⊕ κ))) :=
  ⟨Fin 2, inferInstance, inferInstance, isSimpleOrder_invLatticeCon_fin_two⟩

/-- Non-tautology witness on the nontrivial lattice `ModularM (Unit ⊕ Unit)` showing that
`InvLatticeCon (ModularM (κ ⊕ κ))` need not be a simple order when `κ` is not nontrivial. -/
theorem exists_not_isSimpleOrder_invLatticeCon_sum :
    ∃ (κ : Type) (_ : Nontrivial (ModularM (κ ⊕ κ))),
      ¬ IsSimpleOrder (InvLatticeCon (ModularM (κ ⊕ κ))) :=
  ⟨Unit, inferInstance, not_isSimpleOrder_invLatticeCon_unit_sum_unit⟩

end ModularM

end ModularMInvolution
