module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Order.Cover

import Mathlib.Tactic.Group

/-!
# Linear Extensions, Bender–Knuth Involutions, Promotion, and Evacuation

This module develops bundled linear extensions of finite partially ordered sets, Stanley's
Bender–Knuth involutions, jeu-de-taquin (sliding-chain) and algebraic promotion, and prefix and
interval evacuation:
1. **Bundled linear extensions (`PaperLib.Order.LinearExtension`)**: order-reflecting enumerations
   `Fin (Nat.card P) ≃ P`, $0$-indexed ranks (`PaperLib.Order.LinearExtension.rank`), $1$-indexed
   bijective labelings (`PaperLib.Order.LinearExtension.label`), equivalence with strictly
   order-preserving bijections onto `{1, ..., Nat.card P}`
   (`PaperLib.Order.LinearExtension.labelingEquiv`), cardinality bridge to
   `Order.linearExtensionCount`, and functorial transport
   (`PaperLib.Order.OrderIso.linearExtensionCongr`).
2. **Bender–Knuth involutions (`PaperLib.Order.LinearExtension.benderKnuth`)**: adjacent-rank swaps
   at incomparable pairs in `Equiv.Perm (LinearExtension P)`, involutive laws
   (`PaperLib.Order.LinearExtension.benderKnuth_mul_self`), distant commutation
   (`PaperLib.Order.LinearExtension.benderKnuth_comm_of_lt`,
   `PaperLib.Order.LinearExtension.benderKnuth_comm_of_dist`), and `OrderIso` equivariance.
3. **Algebraic and sliding-chain promotion (`PaperLib.Order.LinearExtension.promotion`,
   `PaperLib.Order.LinearExtension.promotionChain`,
   `PaperLib.Order.LinearExtension.jdtPromotion`)**: greedy saturated minimum-label promotion
   chains, sliding-chain labelings, and Stanley's Promotion Theorem
   (`PaperLib.Order.LinearExtension.jdtPromotion_eq_promotion`).
4. **Prefix and interval evacuation (`PaperLib.Order.LinearExtension.evacuation`,
   `PaperLib.Order.LinearExtension.intervalEvacuation`)**: dual sweep factorization
   (`PaperLib.Order.LinearExtension.evacuation_succ_eq_inv_promotion_mul`), Stanley's involution
   theorem (`PaperLib.Order.LinearExtension.evacuation_mul_self`), and interval evacuation
   involutions (`PaperLib.Order.LinearExtension.intervalEvacuation_mul_self`).

## Main definitions

- `PaperLib.Order.LinearExtension`, `PaperLib.Order.LinearExtension.rank`,
  `PaperLib.Order.LinearExtension.label`, `PaperLib.Order.LinearExtension.ofLabeling`,
  `PaperLib.Order.LinearExtension.labelingEquiv`, `PaperLib.Order.OrderIso.linearExtensionCongr`
- `PaperLib.Order.LinearExtension.benderKnuth`: Stanley's Bender–Knuth involutions.
- `PaperLib.Order.LinearExtension.promotion`, `PaperLib.Order.LinearExtension.nextPromotionElem`,
  `PaperLib.Order.LinearExtension.promotionChain`, `PaperLib.Order.LinearExtension.jdtLabel`,
  `PaperLib.Order.LinearExtension.jdtPromotion`: algebraic and sliding-chain promotion.
- `PaperLib.Order.LinearExtension.evacuation`, `PaperLib.Order.LinearExtension.intervalEvacuation`:
  prefix and interval evacuation operators.

## Main results

- `PaperLib.Order.LinearExtension.benderKnuth_mul_self`,
  `PaperLib.Order.LinearExtension.benderKnuth_comm_of_lt`,
  `PaperLib.Order.LinearExtension.benderKnuth_comm_of_dist`: involution and distant commutation
  relations.
- `PaperLib.Order.LinearExtension.jdtPromotion_eq_promotion`: Stanley's Promotion Theorem.
- `PaperLib.Order.LinearExtension.evacuation_succ_eq_inv_promotion_mul`,
  `PaperLib.Order.LinearExtension.evacuation_mul_self`,
  `PaperLib.Order.LinearExtension.intervalEvacuation_mul_self`: dual factorization and evacuation
  involution theorems.

## References

- E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*, J. Combin. Theory Ser. A **13**
  (1972), no. 1, 40–54. DOI: `10.1016/0097-3165(72)90007-6`.
- M.-P. Schützenberger, *Promotion des morphismes d'ensembles ordonnés*, Discrete Math. **2**
  (1972), no. 1, 73–94. DOI: `10.1016/0012-365x(72)90062-3`.
- M. D. Haiman, *Dual equivalence with applications, including a conjecture of Proctor*, Discrete
  Math. **99** (1992), no. 1–3, 79–113. DOI: `10.1016/0012-365x(92)90368-p`.
- R. P. Stanley, *Promotion and Evacuation*, Electron. J. Combin. **16** (2009), no. 2.
  DOI: `10.37236/75`.
- R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012. ISBN: `978-1-107-60262-5`.
* Son Nguyen, *The Cactus Group Property for Ordinal Sums of Disjoint Unions of Chains*,
  arXiv:2308.07240 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

/-! ### 1. Bundled Linear Extensions, Ranks, and 1-Indexed Labelings -/

/-- A bundled linear extension of a type `P` equipped with `≤`: an order-reflecting bijection
`Fin (Nat.card P) ≃ P`. -/
@[ext] structure LinearExtension (P : Type*) [LE P] where
  /-- Order-reflecting bijection from `Fin (Nat.card P)` onto `P`. -/
  toEquiv : Fin (Nat.card P) ≃ P
  /-- Proof that `toEquiv` is a linear extension of `P`. -/
  isLinearExtension : toEquiv.IsLinearExtension

namespace LinearExtension

section Basic

variable {P : Type*} [LE P]

/-- Canonical equivalence between `PaperLib.Order.LinearExtension P` and the subtype of bijections
`Fin (Nat.card P) ≃ P` satisfying `Equiv.IsLinearExtension`. -/
@[expose] def subtypeEquiv (P : Type*) [LE P] :
    LinearExtension P ≃ { e : Fin (Nat.card P) ≃ P // e.IsLinearExtension } where
  toFun f := ⟨f.toEquiv, f.isLinearExtension⟩
  invFun e := ⟨e.val, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma subtypeEquiv_def (P : Type*) [LE P] :
    subtypeEquiv P = ⟨fun f ↦ ⟨f.toEquiv, f.isLinearExtension⟩, fun e ↦ ⟨e.val, e.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma coe_subtypeEquiv_apply (f : LinearExtension P) :
    (subtypeEquiv P f).val = f.toEquiv := rfl

@[simp, grind =] lemma subtypeEquiv_symm_toEquiv
    (e : { e : Fin (Nat.card P) ≃ P // e.IsLinearExtension }) :
    ((subtypeEquiv P).symm e).toEquiv = e.val := rfl

/-- `toEquiv` is injective on `PaperLib.Order.LinearExtension P`. -/
lemma toEquiv_injective : Function.Injective (toEquiv (P := P)) := fun _ _ h ↦ LinearExtension.ext h

/-- Pointwise extensionality for `PaperLib.Order.LinearExtension P` on `Fin (Nat.card P)`. -/
lemma ext_toEquiv {f g : LinearExtension P}
    (h : ∀ u : Fin (Nat.card P), f.toEquiv u = g.toEquiv u) : f = g :=
  LinearExtension.ext (Equiv.ext h)

/-- `PaperLib.Order.LinearExtension P` is always a finite type. -/
instance instFinite : Finite (LinearExtension P) := by
  by_cases hne : Nonempty (Fin (Nat.card P) ≃ P)
  · obtain ⟨e₀⟩ := hne
    have : Finite P := Finite.of_equiv _ e₀
    exact Finite.of_equiv _ (subtypeEquiv P).symm
  · have : IsEmpty (LinearExtension P) := ⟨fun f ↦ hne ⟨f.toEquiv⟩⟩
    infer_instance

/-- Every finite partial order admits at least one bundled linear extension. -/
instance instNonempty {Q : Type*} [PartialOrder Q] [Finite Q] : Nonempty (LinearExtension Q) :=
  let ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard Q; ⟨⟨e, he⟩⟩

/-- Every subsingleton preorder has a unique bundled linear extension. -/
noncomputable instance instUniqueOfSubsingleton {Q : Type*} [Preorder Q] [Subsingleton Q] :
    Unique (LinearExtension Q) where
  default :=
    let _ : Fintype Q := Fintype.ofFinite Q
    let e : Fin (Nat.card Q) ≃ Q :=
      (finCongr Nat.card_eq_fintype_card).trans (Fintype.equivFin Q).symm
    ⟨e, Equiv.isLinearExtension_of_subsingleton e⟩
  uniq f := LinearExtension.ext (Subsingleton.elim f.toEquiv _)

/-- Every finite linear order has a unique bundled linear extension. -/
noncomputable instance instUniqueOfLinearOrder {Q : Type*} [LinearOrder Q] [Finite Q] :
    Unique (LinearExtension Q) :=
  let _ : Fintype Q := Fintype.ofFinite Q
  have hc : Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
  let e₀ : Fin (Nat.card Q) ≃ Q :=
    (finCongr hc).trans (Fintype.orderIsoFinOfCardEq Q rfl).toEquiv
  { default := ⟨e₀, fun _ _ h ↦ (Fintype.orderIsoFinOfCardEq Q rfl).isLinearExtension h⟩
    uniq := fun f ↦ LinearExtension.ext <| by
      let f' : Fin (Fintype.card Q) ≃ Q := (finCongr hc.symm).trans f.toEquiv
      have heq := (Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq f').mp
        (fun _ _ h ↦ f.isLinearExtension h)
      ext u
      simpa [f', e₀] using congr_arg (fun g : Fin (Fintype.card Q) ≃ Q ↦ g (finCongr hc u)) heq }

/-- The $0$-indexed rank bijection `P ≃ Fin (Nat.card P)` (`f.toEquiv.symm`). -/
@[expose] def rank (f : LinearExtension P) : P ≃ Fin (Nat.card P) := f.toEquiv.symm

lemma rank_def (f : LinearExtension P) : f.rank = f.toEquiv.symm := rfl

@[simp, grind =] lemma rank_toEquiv (f : LinearExtension P) (u : Fin (Nat.card P)) :
    f.rank (f.toEquiv u) = u := f.toEquiv.symm_apply_apply u

@[simp, grind =] lemma toEquiv_rank (f : LinearExtension P) (x : P) :
    f.toEquiv (f.rank x) = x := f.toEquiv.apply_symm_apply x

@[simp, grind =] lemma rank_symm (f : LinearExtension P) : f.rank.symm = f.toEquiv := rfl

/-- Two linear extensions with equal rank bijections are equal. -/
lemma ext_rank {f g : LinearExtension P} (h : ∀ x : P, f.rank x = g.rank x) : f = g :=
  ext_toEquiv fun u ↦ g.rank.injective (by rw [rank_toEquiv, ← h, rank_toEquiv])

/-- The $1$-indexed label `f.label x ∈ {1, ..., Nat.card P}` of `x : P` under `f`. -/
@[expose] def label (f : LinearExtension P) (x : P) : ℕ := (f.rank x).val + 1

lemma label_def (f : LinearExtension P) (x : P) : f.label x = (f.rank x).val + 1 := rfl

@[simp, grind =] lemma label_toEquiv (f : LinearExtension P) (u : Fin (Nat.card P)) :
    f.label (f.toEquiv u) = u.val + 1 := by simp [label]

/-- Every $1$-indexed label is at least `1`. -/
lemma one_le_label (f : LinearExtension P) (x : P) : 1 ≤ f.label x :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every $1$-indexed label is strictly positive. -/
lemma label_pos (f : LinearExtension P) (x : P) : 0 < f.label x := f.one_le_label x

/-- Every $1$-indexed label is at most `Nat.card P`. -/
lemma label_le_card (f : LinearExtension P) (x : P) : f.label x ≤ Nat.card P :=
  Nat.succ_le_of_lt (f.rank x).isLt

/-- Combined range bounds `1 ≤ f.label x ∧ f.label x ≤ Nat.card P`. -/
lemma label_bounds (f : LinearExtension P) (x : P) : 1 ≤ f.label x ∧ f.label x ≤ Nat.card P :=
  ⟨f.one_le_label x, f.label_le_card x⟩

/-- `f.label x` belongs to `Set.Icc 1 (Nat.card P)`. -/
lemma mem_Icc_label (f : LinearExtension P) (x : P) : f.label x ∈ Set.Icc 1 (Nat.card P) :=
  f.label_bounds x

@[simp, grind =] lemma label_sub_one_eq_val_rank (f : LinearExtension P) (x : P) :
    f.label x - 1 = (f.rank x).val := Nat.add_sub_cancel _ _

/-- Evaluating `f.toEquiv` at `f.label x - 1` recovers `x`. -/
@[grind =] lemma toEquiv_label_sub_one (f : LinearExtension P) (x : P) :
    f.toEquiv ⟨f.label x - 1, Nat.sub_lt_right_of_lt_add (f.one_le_label x)
      (Nat.lt_succ_of_le (f.label_le_card x))⟩ = x := by
  have hfin : (⟨f.label x - 1, Nat.sub_lt_right_of_lt_add (f.one_le_label x)
      (Nat.lt_succ_of_le (f.label_le_card x))⟩ : Fin (Nat.card P)) = f.rank x :=
    Fin.ext (f.label_sub_one_eq_val_rank x)
  rw [hfin, toEquiv_rank]

/-- `f.label` is injective. -/
lemma label_injective (f : LinearExtension P) : Function.Injective f.label :=
  fun _ _ h ↦ f.rank.injective (Fin.ext (Nat.add_right_cancel h))

@[simp, grind =] lemma label_inj {x y : P} (f : LinearExtension P) :
    f.label x = f.label y ↔ x = y := f.label_injective.eq_iff

/-- Two linear extensions with equal $1$-indexed labelings are equal. -/
lemma ext_label {f g : LinearExtension P} (h : ∀ x : P, f.label x = g.label x) : f = g :=
  ext_rank fun x ↦ Fin.ext (by have := h x; simp only [label_def] at this; omega)

/-- `f.label` maps `Set.univ` bijectively onto `Set.Icc 1 (Nat.card P)`. -/
theorem bijOn_label (f : LinearExtension P) :
    Set.BijOn f.label Set.univ (Set.Icc 1 (Nat.card P)) := by
  refine ⟨fun x _ ↦ f.mem_Icc_label x, fun x _ y _ h ↦ f.label_injective h, ?_⟩
  rintro k ⟨hk1, hkn⟩
  refine ⟨f.toEquiv ⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
  rw [label_toEquiv]; dsimp only; omega

end Basic

section OrderProperties

/-- In a preorder, `f.rank` is monotone. -/
lemma rank_monotone {P : Type*} [Preorder P] (f : LinearExtension P) : Monotone f.rank :=
  Equiv.isLinearExtension_iff_monotone_symm.mp f.isLinearExtension

/-- In a preorder, `x ≤ y` implies `f.label x ≤ f.label y`. -/
lemma label_le_label_of_le {P : Type*} [Preorder P] (f : LinearExtension P) {x y : P}
    (hxy : x ≤ y) : f.label x ≤ f.label y :=
  Nat.add_le_add_right (Fin.le_def.mp (f.rank_monotone hxy)) 1

/-- If `f.toEquiv u ≤ f.toEquiv v`, then `u ≤ v`. -/
lemma le_of_toEquiv_le {P : Type*} [LE P] (f : LinearExtension P) {u v : Fin (Nat.card P)}
    (h : f.toEquiv u ≤ f.toEquiv v) : u ≤ v := f.isLinearExtension h

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In a partial order, `f.rank` is strictly monotone. -/
lemma rank_strictMono (f : LinearExtension P) : StrictMono f.rank :=
  Equiv.isLinearExtension_iff_strictMono_symm.mp f.isLinearExtension

/-- In a partial order, `x < y` implies `f.label x < f.label y`. -/
theorem label_lt_label_of_lt (f : LinearExtension P) {x y : P} (hxy : x < y) :
    f.label x < f.label y :=
  Nat.add_lt_add_right (Fin.lt_def.mp (f.rank_strictMono hxy)) 1

/-- If `f.label y ≤ f.label x`, then `¬ (x < y)`. -/
lemma not_lt_of_label_le (f : LinearExtension P) {x y : P} (h : f.label y ≤ f.label x) :
    ¬ (x < y) := fun hlt ↦ (f.label_lt_label_of_lt hlt).not_ge h

/-- If `f.label y < f.label x`, then `¬ (x ≤ y)`. -/
lemma not_le_of_label_lt (f : LinearExtension P) {x y : P} (h : f.label y < f.label x) :
    ¬ (x ≤ y) := fun hle ↦ (f.label_le_label_of_le hle).not_gt h

/-- If `f.toEquiv u < f.toEquiv v`, then `u < v`. -/
lemma lt_of_toEquiv_lt (f : LinearExtension P) {u v : Fin (Nat.card P)}
    (h : f.toEquiv u < f.toEquiv v) : u < v := f.isLinearExtension.lt_of_lt h

/-- Constructs a bundled linear extension from a strictly order-preserving bijection
`g : P → ℕ` onto `Set.Icc 1 (Nat.card P)`. -/
noncomputable def ofLabeling (g : P → ℕ)
    (hbij : Set.BijOn g Set.univ (Set.Icc 1 (Nat.card P)))
    (hmono : ∀ ⦃x y : P⦄, x < y → g x < g y) : LinearExtension P := by
  let rFun : P → Fin (Nat.card P) := fun x ↦
    have hx := hbij.mapsTo (Set.mem_univ x); ⟨g x - 1, by rw [Set.mem_Icc] at hx; omega⟩
  have hr_bij : Function.Bijective rFun := by
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · have hx := hbij.mapsTo (Set.mem_univ x); have hy := hbij.mapsTo (Set.mem_univ y)
      rw [Set.mem_Icc] at hx hy
      have hval := congr_arg Fin.val hxy; dsimp only [rFun] at hval
      exact hbij.injOn (Set.mem_univ x) (Set.mem_univ y) (by omega)
    · obtain ⟨x, -, hgx⟩ := hbij.surjOn ⟨Nat.le_add_left 1 u.val, Nat.succ_le_of_lt u.isLt⟩
      exact ⟨x, Fin.ext (by dsimp only [rFun]; omega)⟩
  refine ⟨(Equiv.ofBijective rFun hr_bij).symm, Equiv.isLinearExtension_iff_strictMono_symm.mpr ?_⟩
  intro x y hxy
  have hlt := hmono hxy
  have hx := hbij.mapsTo (Set.mem_univ x); have hy := hbij.mapsTo (Set.mem_univ y)
  rw [Set.mem_Icc] at hx hy
  change rFun x < rFun y; rw [Fin.lt_def]; dsimp only [rFun]; omega

@[simp, grind =] lemma label_ofLabeling (g : P → ℕ)
    (hbij : Set.BijOn g Set.univ (Set.Icc 1 (Nat.card P)))
    (hmono : ∀ ⦃x y : P⦄, x < y → g x < g y) (x : P) :
    (ofLabeling g hbij hmono).label x = g x := by
  have hx := hbij.mapsTo (Set.mem_univ x); rw [Set.mem_Icc] at hx
  dsimp only [label, rank, ofLabeling]; rw [Equiv.symm_symm]
  change (g x - 1) + 1 = g x; omega

/-- Canonical equivalence between `PaperLib.Order.LinearExtension P` and strictly
order-preserving bijections `P → ℕ` onto `Set.Icc 1 (Nat.card P)`. -/
@[expose] noncomputable def labelingEquiv (Q : Type*) [PartialOrder Q] :
    LinearExtension Q ≃
      { g : Q → ℕ //
        Set.BijOn g Set.univ (Set.Icc 1 (Nat.card Q)) ∧ ∀ ⦃x y : Q⦄, x < y → g x < g y } where
  toFun f := ⟨f.label, f.bijOn_label, fun _ _ h ↦ f.label_lt_label_of_lt h⟩
  invFun g := ofLabeling g.val g.property.1 g.property.2
  left_inv := fun _ ↦ ext_label fun x ↦ label_ofLabeling _ _ _ x
  right_inv g := Subtype.ext (funext fun x ↦ label_ofLabeling g.val g.property.1 g.property.2 x)

@[simp, grind =] lemma coe_labelingEquiv_apply (f : LinearExtension P) :
    (labelingEquiv P f).val = f.label := rfl

@[simp, grind =] lemma labelingEquiv_symm_label
    (g : { g : P → ℕ //
      Set.BijOn g Set.univ (Set.Icc 1 (Nat.card P)) ∧ ∀ ⦃x y : P⦄, x < y → g x < g y })
    (x : P) : ((labelingEquiv P).symm g).label x = g.val x :=
  label_ofLabeling g.val g.property.1 g.property.2 x

/-- Swapping two adjacent ranks `i - 1` and `i` whose images in `P` are incomparable preserves
`Equiv.IsLinearExtension`. -/
lemma isLinearExtension_swap_adj (f : LinearExtension P) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (hinc : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩)) :
    ((Equiv.swap (⟨i - 1, by omega⟩ : Fin (Nat.card P)) ⟨i, hi2⟩).trans
      f.toEquiv).IsLinearExtension := by
  let u₀ : Fin (Nat.card P) := ⟨i - 1, by omega⟩
  let u₁ : Fin (Nat.card P) := ⟨i, hi2⟩
  let σ : Equiv.Perm (Fin (Nat.card P)) := Equiv.swap u₀ u₁
  intro u v huv
  have hσle : σ u ≤ σ v := f.isLinearExtension huv
  rcases eq_or_lt_of_le hσle with heq | hlt
  · exact (σ.injective heq).le
  · by_cases hu : u = u₀ ∨ u = u₁ <;> by_cases hv : v = u₀ ∨ v = u₁
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact le_rfl
      · exact Fin.le_def.mpr (by dsimp [u₀, u₁]; omega)
      · exfalso
        change f.toEquiv (σ u₁) ≤ f.toEquiv (σ u₀) at huv
        rw [Equiv.swap_apply_right u₀ u₁, Equiv.swap_apply_left u₀ u₁] at huv
        exact hinc huv
      · exact le_rfl
    · push Not at hv
      rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2] at hlt
      rcases hu with rfl | rfl
      · rw [Equiv.swap_apply_left] at hlt
        exact (lt_trans (Fin.lt_def.mpr (by dsimp [u₀, u₁]; omega)) hlt).le
      · rw [Equiv.swap_apply_right] at hlt
        exact Fin.le_def.mpr (by
          rw [Fin.lt_def] at hlt
          have hne_val : i ≠ v.val := fun h ↦ hv.2.symm (Fin.ext h)
          dsimp [u₀, u₁] at hlt ⊢; omega)
    · push Not at hu
      rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2] at hlt
      rcases hv with rfl | rfl
      · rw [Equiv.swap_apply_left] at hlt
        exact Fin.le_def.mpr (by
          rw [Fin.lt_def] at hlt
          have : u.val ≠ i - 1 := fun h ↦ hu.1 (Fin.ext h)
          dsimp [u₀, u₁] at hlt ⊢; omega)
      · rw [Equiv.swap_apply_right] at hlt
        exact (lt_trans hlt (Fin.lt_def.mpr (by dsimp [u₀, u₁]; omega))).le
    · push Not at hu hv
      rwa [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2,
        Equiv.swap_apply_of_ne_of_ne hv.1 hv.2] at hσle

end PartialOrder

end OrderProperties

end LinearExtension

/-- `Nat.card (LinearExtension P)` equals `_root_.Order.linearExtensionCount P`. -/
@[simp, grind =] theorem natCard_linearExtension (P : Type*) [Preorder P] [Finite P] :
    Nat.card (LinearExtension P) = _root_.Order.linearExtensionCount P :=
  (_root_.Order.linearExtensionCount_def P) ▸ Nat.card_congr (LinearExtension.subtypeEquiv P)

/-- An order isomorphism `e : P ≃o Q` induces a canonical equivalence
`LinearExtension P ≃ LinearExtension Q`. -/
@[expose] noncomputable def OrderIso.linearExtensionCongr {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) : LinearExtension P ≃ LinearExtension Q where
  toFun f :=
    ⟨(finCongr (Nat.card_congr e.toEquiv).symm).trans (f.toEquiv.trans e.toEquiv),
      fun _ _ hij ↦ f.isLinearExtension (e.le_iff_le.mp hij)⟩
  invFun g :=
    ⟨(finCongr (Nat.card_congr e.toEquiv)).trans (g.toEquiv.trans e.symm.toEquiv),
      fun _ _ hij ↦ g.isLinearExtension (e.symm.le_iff_le.mp hij)⟩
  left_inv f := by ext u; simp
  right_inv g := by ext u; simp

lemma OrderIso.linearExtensionCongr_toEquiv {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q)
    (f : LinearExtension P) :
    (OrderIso.linearExtensionCongr e f).toEquiv =
      (finCongr (Nat.card_congr e.toEquiv).symm).trans (f.toEquiv.trans e.toEquiv) := rfl

@[simp, grind =] lemma OrderIso.linearExtensionCongr_apply {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) (f : LinearExtension P) (u : Fin (Nat.card Q)) :
    (OrderIso.linearExtensionCongr e f).toEquiv u =
      e (f.toEquiv (finCongr (Nat.card_congr e.toEquiv).symm u)) := rfl

@[simp, grind =] lemma OrderIso.linearExtensionCongr_symm_apply {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) (g : LinearExtension Q) (u : Fin (Nat.card P)) :
    ((OrderIso.linearExtensionCongr e).symm g).toEquiv u =
      e.symm (g.toEquiv (finCongr (Nat.card_congr e.toEquiv) u)) := rfl

lemma OrderIso.linearExtensionCongr_symm {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    (OrderIso.linearExtensionCongr e).symm = OrderIso.linearExtensionCongr e.symm := by
  ext g u; rfl

@[simp, grind =] lemma OrderIso.linearExtensionCongr_refl (P : Type*) [LE P] :
    OrderIso.linearExtensionCongr (_root_.OrderIso.refl P) = Equiv.refl (LinearExtension P) := by
  ext f u; simp

lemma OrderIso.linearExtensionCongr_trans {P Q R : Type*} [LE P] [LE Q] [LE R]
    (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    OrderIso.linearExtensionCongr (e₁.trans e₂) =
      (OrderIso.linearExtensionCongr e₁).trans (OrderIso.linearExtensionCongr e₂) := by
  ext f u; simp

@[simp, grind =] lemma OrderIso.linearExtensionCongr_label {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) (f : LinearExtension P) (y : Q) :
    (OrderIso.linearExtensionCongr e f).label y = f.label (e.symm y) := by
  simp [LinearExtension.label, LinearExtension.rank, OrderIso.linearExtensionCongr_toEquiv]

lemma OrderIso.linearExtensionCongr_label_apply {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q)
    (f : LinearExtension P) (x : P) :
    (OrderIso.linearExtensionCongr e f).label (e x) = f.label x := by simp

/-! ### 2. Bender–Knuth Involutions -/

namespace LinearExtension

section BenderKnuth

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Underlying function of Stanley's $i$-th Bender–Knuth operator on
`PaperLib.Order.LinearExtension P`. -/
noncomputable def benderKnuthAux (i : ℕ) (f : LinearExtension P) : LinearExtension P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcard : Fintype.card P = Nat.card P := Nat.card_eq_fintype_card.symm
  exact if hi : 1 ≤ i ∧ i < Fintype.card P then
    if hinc : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hcard ▸ hi.2⟩) then
      ⟨(Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hcard ▸ hi.2⟩).trans f.toEquiv,
        isLinearExtension_swap_adj f hi.1 (hcard ▸ hi.2) hinc⟩
    else f
  else f

private lemma benderKnuthAux_of_not_range {i : ℕ} (hi : ¬ (1 ≤ i ∧ i < Nat.card P))
    (f : LinearExtension P) : benderKnuthAux i f = f := by
  let _ : Fintype P := Fintype.ofFinite P
  have hcard : Fintype.card P = Nat.card P := Nat.card_eq_fintype_card.symm
  have hi' : ¬ (1 ≤ i ∧ i < Fintype.card P) := by omega
  simp [benderKnuthAux, hi']

private lemma benderKnuthAux_of_comp {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (f : LinearExtension P) (hcomp : f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩) :
    benderKnuthAux i f = f := by
  let _ : Fintype P := Fintype.ofFinite P
  have hcard : Fintype.card P = Nat.card P := Nat.card_eq_fintype_card.symm
  have hi : 1 ≤ i ∧ i < Fintype.card P := ⟨hi1, by omega⟩
  simp [benderKnuthAux, hi, hcomp]

private lemma benderKnuthAux_toEquiv_of_incomp {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (f : LinearExtension P) (hinc : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩)) :
    (benderKnuthAux i f).toEquiv =
      (Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hi2⟩).trans f.toEquiv := by
  let _ : Fintype P := Fintype.ofFinite P
  have hcard : Fintype.card P = Nat.card P := Nat.card_eq_fintype_card.symm
  have hi : 1 ≤ i ∧ i < Fintype.card P := ⟨hi1, by omega⟩
  simp [benderKnuthAux, hi, hinc]

/-- `benderKnuthAux i` is involutive for every `i : ℕ`. -/
lemma benderKnuthAux_involutive (i : ℕ) :
    Function.Involutive (benderKnuthAux (P := P) i) := by
  intro f
  by_cases hi : 1 ≤ i ∧ i < Nat.card P
  · by_cases hcomp : f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi.2⟩
    · rw [benderKnuthAux_of_comp hi.1 hi.2 f hcomp, benderKnuthAux_of_comp hi.1 hi.2 f hcomp]
    · have hswap1 := benderKnuthAux_toEquiv_of_incomp hi.1 hi.2 f hcomp
      have hba : ¬ (f.toEquiv ⟨i, hi.2⟩ ≤ f.toEquiv ⟨i - 1, by omega⟩) := fun hle ↦ by
        have hfin := Fin.le_def.mp (f.isLinearExtension hle); dsimp only at hfin; omega
      have hinc2 : ¬ ((benderKnuthAux i f).toEquiv ⟨i - 1, by omega⟩ ≤
          (benderKnuthAux i f).toEquiv ⟨i, hi.2⟩) := by
        rw [hswap1]; simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hba
      have hswap2 := benderKnuthAux_toEquiv_of_incomp hi.1 hi.2 (benderKnuthAux i f) hinc2
      ext u; rw [hswap2, hswap1]; simp
  · rw [benderKnuthAux_of_not_range hi, benderKnuthAux_of_not_range hi]

/-- Stanley's $i$-th Bender–Knuth involution $t_i \in \mathrm{Perm}(\mathcal{L}(P))$: when
`1 ≤ i < Nat.card P` and the elements at $1$-indexed labels `i` and `i + 1` are incomparable,
swaps their positions; otherwise fixes the linear extension. -/
@[expose] noncomputable def benderKnuth (i : ℕ) : Equiv.Perm (LinearExtension P) where
  toFun := benderKnuthAux i
  invFun := benderKnuthAux i
  left_inv := benderKnuthAux_involutive i
  right_inv := benderKnuthAux_involutive i

lemma benderKnuth_def (i : ℕ) (f : LinearExtension P) : benderKnuth i f = benderKnuthAux i f := rfl

/-- At `i = 0`, `benderKnuth 0` is the identity permutation. -/
@[simp, grind =] theorem benderKnuth_of_zero : benderKnuth (P := P) 0 = 1 := by
  ext f u
  have hnot : ¬ (1 ≤ 0 ∧ 0 < Nat.card P) := by omega
  exact congr_arg (fun g : LinearExtension P ↦ g.toEquiv u) (benderKnuthAux_of_not_range hnot f)

/-- When `Nat.card P ≤ i`, `benderKnuth i` is the identity permutation. -/
theorem benderKnuth_of_card_le {i : ℕ} (hi : Nat.card P ≤ i) : benderKnuth (P := P) i = 1 := by
  ext f u
  exact congr_arg (fun g : LinearExtension P ↦ g.toEquiv u)
    (benderKnuthAux_of_not_range (by omega) f)

/-- When `f.toEquiv ⟨i - 1, _⟩ ≤ f.toEquiv ⟨i, _⟩`, `benderKnuth i` fixes `f`. -/
theorem benderKnuth_apply_of_comparable {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (f : LinearExtension P) (hcomp : f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩) :
    benderKnuth i f = f := benderKnuthAux_of_comp hi1 hi2 f hcomp

/-- When `¬ (f.toEquiv ⟨i - 1, _⟩ ≤ f.toEquiv ⟨i, _⟩)`, `benderKnuth i f` swaps ranks `i - 1`
and `i` in `f.toEquiv`. -/
theorem benderKnuth_apply_of_incomparable {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (f : LinearExtension P) (hinc : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩)) :
    (benderKnuth i f).toEquiv = (Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hi2⟩).trans f.toEquiv :=
  benderKnuthAux_toEquiv_of_incomp hi1 hi2 f hinc

/-- When the elements at labels `i` and `i + 1` are incomparable, `benderKnuth i` swaps their
$1$-indexed labels. -/
lemma label_benderKnuth_swap {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P)
    (f : LinearExtension P) (hinc : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩)) :
    (benderKnuth i f).label (f.toEquiv ⟨i - 1, by omega⟩) = i + 1 ∧
      (benderKnuth i f).label (f.toEquiv ⟨i, hi2⟩) = i := by
  have hswap := benderKnuth_apply_of_incomparable hi1 hi2 f hinc
  have h1 : (benderKnuth i f).toEquiv ⟨i, hi2⟩ = f.toEquiv ⟨i - 1, by omega⟩ := by
    rw [hswap, Equiv.trans_apply, Equiv.swap_apply_right]
  have h2 : (benderKnuth i f).toEquiv ⟨i - 1, by omega⟩ = f.toEquiv ⟨i, hi2⟩ := by
    rw [hswap, Equiv.trans_apply, Equiv.swap_apply_left]
  exact ⟨by rw [← h1, label_toEquiv], by rw [← h2, label_toEquiv]; dsimp only; omega⟩

/-- `benderKnuth i` preserves the $0$-indexed element at any rank `u` outside `{i - 1, i}`. -/
lemma toEquiv_benderKnuth_of_ne {i : ℕ} (f : LinearExtension P) (u : Fin (Nat.card P))
    (hu1 : i = 0 ∨ u.val ≠ i - 1) (hu2 : u.val ≠ i) :
    (benderKnuth i f).toEquiv u = f.toEquiv u := by
  by_cases hi : 1 ≤ i ∧ i < Nat.card P
  · by_cases hcomp : f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi.2⟩
    · rw [benderKnuth_apply_of_comparable hi.1 hi.2 f hcomp]
    · rw [benderKnuth_apply_of_incomparable hi.1 hi.2 f hcomp, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ (hu1.resolve_left (by omega)) (congr_arg Fin.val h))
          (fun h ↦ hu2 (congr_arg Fin.val h))]
  · exact congr_arg (fun g : LinearExtension P ↦ g.toEquiv u) (benderKnuthAux_of_not_range hi f)

/-- `benderKnuth i` preserves every $1$-indexed label outside `{i, i + 1}`. -/
theorem label_benderKnuth_of_ne {i : ℕ} (f : LinearExtension P) {x : P}
    (h1 : f.label x ≠ i) (h2 : f.label x ≠ i + 1) :
    (benderKnuth i f).label x = f.label x := by
  rcases eq_zero_or_pos i with rfl | hi0
  · simp
  · have hu1 : (f.rank x).val ≠ i - 1 := fun h ↦ h1 (by rw [label_def, h]; omega)
    have hu2 : (f.rank x).val ≠ i := fun h ↦ h2 (by rw [label_def, h])
    have heq := toEquiv_benderKnuth_of_ne f (f.rank x) (Or.inr hu1) hu2
    rw [toEquiv_rank] at heq
    nth_rw 1 [← heq]; rw [label_toEquiv, label_def]

/-- Every Bender–Knuth operator is an involution in `Equiv.Perm (LinearExtension P)`. -/
@[simp, grind =] theorem benderKnuth_mul_self (i : ℕ) :
    benderKnuth (P := P) i * benderKnuth i = 1 := by
  ext f u; exact congr_arg (fun g : LinearExtension P ↦ g.toEquiv u) (benderKnuthAux_involutive i f)

@[simp, grind =] theorem benderKnuth_sq (i : ℕ) : (benderKnuth (P := P) i) ^ 2 = 1 := by
  rw [sq, benderKnuth_mul_self]

@[simp, grind =] theorem benderKnuth_inv (i : ℕ) : (benderKnuth (P := P) i)⁻¹ = benderKnuth i :=
  inv_eq_iff_mul_eq_one.mpr (benderKnuth_mul_self i)

@[simp, grind =] theorem benderKnuth_apply_apply (i : ℕ) (f : LinearExtension P) :
    benderKnuth i (benderKnuth i f) = f := benderKnuthAux_involutive i f

@[simp, grind =] theorem benderKnuth_symm (i : ℕ) : (benderKnuth (P := P) i).symm = benderKnuth i :=
  benderKnuth_inv i

private lemma swap_comm_disjoint_apply {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (u : Fin n) :
    Equiv.swap c d (Equiv.swap a b u) = Equiv.swap a b (Equiv.swap c d u) := by
  by_cases hua : u = a
  · subst hua
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd,
      Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · by_cases hub : u = b
    · subst hub
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac had,
        Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases huc : u = c
      · subst huc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases hud : u = d
        · subst hud; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne huc hud, Equiv.swap_apply_of_ne_of_ne hua hub]

/-- Distant commutation: whenever `i + 1 < j`, `benderKnuth i` and `benderKnuth j` commute. -/
theorem benderKnuth_comm_of_lt {i j : ℕ} (h : i + 1 < j) :
    benderKnuth (P := P) i * benderKnuth j = benderKnuth j * benderKnuth i := by
  rcases eq_zero_or_pos i with rfl | hi1
  · simp
  · by_cases hj2 : j < Nat.card P
    · have hi2 : i < Nat.card P := by omega
      ext f u
      change ((benderKnuth i) (benderKnuth j f)).toEquiv u =
        ((benderKnuth j) (benderKnuth i f)).toEquiv u
      let ui0 : Fin (Nat.card P) := ⟨i - 1, by omega⟩
      let ui1 : Fin (Nat.card P) := ⟨i, hi2⟩
      let uj0 : Fin (Nat.card P) := ⟨j - 1, by omega⟩
      let uj1 : Fin (Nat.card P) := ⟨j, hj2⟩
      have h_ji0 : (benderKnuth j f).toEquiv ui0 = f.toEquiv ui0 :=
        toEquiv_benderKnuth_of_ne f ui0 (Or.inr (by dsimp [ui0]; omega)) (by dsimp [ui0]; omega)
      have h_ji1 : (benderKnuth j f).toEquiv ui1 = f.toEquiv ui1 :=
        toEquiv_benderKnuth_of_ne f ui1 (Or.inr (by dsimp [ui1]; omega)) (by dsimp [ui1]; omega)
      have h_ij0 : (benderKnuth i f).toEquiv uj0 = f.toEquiv uj0 :=
        toEquiv_benderKnuth_of_ne f uj0 (Or.inr (by dsimp [uj0]; omega)) (by dsimp [uj0]; omega)
      have h_ij1 : (benderKnuth i f).toEquiv uj1 = f.toEquiv uj1 :=
        toEquiv_benderKnuth_of_ne f uj1 (Or.inr (by dsimp [uj1]; omega)) (by dsimp [uj1]; omega)
      by_cases hci : f.toEquiv ui0 ≤ f.toEquiv ui1 <;>
        by_cases hcj : f.toEquiv uj0 ≤ f.toEquiv uj1
      · have h1 := benderKnuth_apply_of_comparable (by omega) hj2 f hcj
        have h2 := benderKnuth_apply_of_comparable hi1 hi2 f hci
        rw [h1, h2, h1]
      · rw [benderKnuth_apply_of_comparable hi1 hi2 (benderKnuth j f) (by rwa [h_ji0, h_ji1]),
          benderKnuth_apply_of_comparable hi1 hi2 f hci]
      · rw [benderKnuth_apply_of_comparable (by omega) hj2 f hcj,
          benderKnuth_apply_of_comparable (by omega) hj2 (benderKnuth i f) (by rwa [h_ij0, h_ij1])]
      · rw [benderKnuth_apply_of_incomparable hi1 hi2 (benderKnuth j f) (by rwa [h_ji0, h_ji1]),
          benderKnuth_apply_of_incomparable (by omega) hj2 f hcj,
          benderKnuth_apply_of_incomparable (by omega) hj2 (benderKnuth i f)
            (by rwa [h_ij0, h_ij1]),
          benderKnuth_apply_of_incomparable hi1 hi2 f hci]
        simp only [Equiv.trans_apply]
        congr 1
        refine swap_comm_disjoint_apply ?_ ?_ ?_ ?_ u
        all_goals intro heq; have hval := congr_arg Fin.val heq; dsimp only at hval; omega
    · rw [benderKnuth_of_card_le (Nat.le_of_not_lt hj2), mul_one, one_mul]

/-- Distant commutation stated via integer distance `1 < |(i : ℤ) - j|`. -/
theorem benderKnuth_comm_of_dist {i j : ℕ} (h : 1 < |(i : ℤ) - (j : ℤ)|) :
    benderKnuth (P := P) i * benderKnuth j = benderKnuth j * benderKnuth i := by
  rcases lt_or_ge i j with hij | hij
  · rw [abs_of_neg (by omega)] at h; exact benderKnuth_comm_of_lt (by omega)
  · rw [abs_of_nonneg (by omega)] at h; exact (benderKnuth_comm_of_lt (by omega)).symm

/-- Order-isomorphism equivariance of `benderKnuth`. -/
@[simp, grind =] theorem linearExtensionCongr_benderKnuth {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (i : ℕ) (f : LinearExtension P) :
    OrderIso.linearExtensionCongr e (benderKnuth i f) =
      benderKnuth i (OrderIso.linearExtensionCongr e f) := by
  have hcard : Nat.card P = Nat.card Q := Nat.card_congr e.toEquiv
  ext u
  rw [OrderIso.linearExtensionCongr_apply]
  by_cases hi : 1 ≤ i ∧ i < Nat.card P
  · have hiQ : 1 ≤ i ∧ i < Nat.card Q := ⟨hi.1, hcard ▸ hi.2⟩
    have hcomp_iff :
        (OrderIso.linearExtensionCongr e f).toEquiv ⟨i - 1, by omega⟩ ≤
          (OrderIso.linearExtensionCongr e f).toEquiv ⟨i, hiQ.2⟩ ↔
          f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi.2⟩ := by
      simp [OrderIso.linearExtensionCongr_apply]
    by_cases hcomp : f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi.2⟩
    · rw [benderKnuth_apply_of_comparable hi.1 hi.2 f hcomp,
        benderKnuth_apply_of_comparable hiQ.1 hiQ.2 (OrderIso.linearExtensionCongr e f)
          (hcomp_iff.mpr hcomp), OrderIso.linearExtensionCongr_apply]
    · rw [benderKnuth_apply_of_incomparable hi.1 hi.2 f hcomp,
        benderKnuth_apply_of_incomparable hiQ.1 hiQ.2 (OrderIso.linearExtensionCongr e f)
          (mt hcomp_iff.mp hcomp)]
      simp only [Equiv.trans_apply, OrderIso.linearExtensionCongr_apply]
      congr 2; apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]
      have hiQ1 : i - 1 < Nat.card Q := by omega
      by_cases hu1 : u.val = i - 1
      · have hleft : Fin.cast hcard.symm u = ⟨i - 1, by omega⟩ := Fin.ext hu1
        have hright : Equiv.swap (⟨i - 1, hiQ1⟩ : Fin (Nat.card Q)) ⟨i, hiQ.2⟩ u = ⟨i, hiQ.2⟩ :=
          (congr_arg _ (Fin.ext hu1 : u = ⟨i - 1, hiQ1⟩)).trans (Equiv.swap_apply_left _ _)
        rw [hleft, Equiv.swap_apply_left, hright]
      · by_cases hu2 : u.val = i
        · have hleft : Fin.cast hcard.symm u = ⟨i, hi.2⟩ := Fin.ext hu2
          have hright : Equiv.swap (⟨i - 1, hiQ1⟩ : Fin (Nat.card Q)) ⟨i, hiQ.2⟩ u =
              ⟨i - 1, hiQ1⟩ :=
            (congr_arg _ (Fin.ext hu2 : u = ⟨i, hiQ.2⟩)).trans (Equiv.swap_apply_right _ _)
          rw [hleft, Equiv.swap_apply_right, hright]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu1 (congr_arg Fin.val h))
            (fun h ↦ hu2 (congr_arg Fin.val h)),
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu1 (congr_arg Fin.val h))
            (fun h ↦ hu2 (congr_arg Fin.val h)), Fin.val_cast]
  · have hiQ : ¬ (1 ≤ i ∧ i < Nat.card Q) := by omega
    rw [benderKnuth_def, benderKnuth_def, benderKnuthAux_of_not_range hi f,
      benderKnuthAux_of_not_range hiQ (OrderIso.linearExtensionCongr e f),
      OrderIso.linearExtensionCongr_apply]

end BenderKnuth

/-! ### 3. Algebraic Promotion, Sliding-Chain Promotion, and Stanley's Theorem -/

section Promotion

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Algebraic promotion $\partial_i \in \mathrm{Perm}(\mathcal{L}(P))$:
$\partial_0 = \partial_1 = 1$ and $\partial_{m+2} = t_{m+1} \partial_{m+1} = t_{m+1} \cdots t_1$. -/
@[expose] noncomputable def promotion : ℕ → Equiv.Perm (LinearExtension P)
  | 0 => 1
  | 1 => 1
  | m + 2 => benderKnuth (m + 1) * promotion (m + 1)

@[simp, grind =] lemma promotion_zero : promotion (P := P) 0 = 1 := by
  let _ : Fintype P := Fintype.ofFinite P; rfl

@[simp, grind =] lemma promotion_one : promotion (P := P) 1 = 1 := by
  let _ : Fintype P := Fintype.ofFinite P; rfl

lemma promotion_add_two (m : ℕ) :
    promotion (P := P) (m + 2) = benderKnuth (m + 1) * promotion (m + 1) := rfl

lemma promotion_succ_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    promotion (P := P) (i + 1) = benderKnuth i * promotion i := by
  rcases i with _ | m; · omega
  · rfl

lemma promotion_two : promotion (P := P) 2 = benderKnuth 1 := by simp [promotion_add_two]

lemma inv_promotion_zero : (promotion (P := P) 0)⁻¹ = 1 := by simp

lemma inv_promotion_one : (promotion (P := P) 1)⁻¹ = 1 := by simp

lemma inv_promotion_add_two (m : ℕ) :
    (promotion (P := P) (m + 2))⁻¹ = (promotion (m + 1))⁻¹ * benderKnuth (m + 1) := by
  rw [promotion_add_two, mul_inv_rev, benderKnuth_inv]

/-- `promotion k` commutes with `benderKnuth r` whenever `k < r`. -/
theorem promotion_comm_benderKnuth {k r : ℕ} (hkr : k < r) :
    promotion (P := P) k * benderKnuth r = benderKnuth r * promotion k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases m with _ | d; · simp
    · rw [promotion_add_two, mul_assoc, ih (by omega), ← mul_assoc,
        benderKnuth_comm_of_lt (by omega), mul_assoc]

/-- Order-isomorphism equivariance of `promotion`. -/
@[simp, grind =] theorem linearExtensionCongr_promotion {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (i : ℕ) (f : LinearExtension P) :
    OrderIso.linearExtensionCongr e (promotion i f) =
      promotion i (OrderIso.linearExtensionCongr e f) := by
  induction i with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | d; · rfl
    · change OrderIso.linearExtensionCongr e (benderKnuth (d + 1) (promotion (d + 1) f)) =
        benderKnuth (d + 1) (promotion (d + 1) (OrderIso.linearExtensionCongr e f))
      rw [linearExtensionCongr_benderKnuth, ih]

private lemma exists_covBy_le_of_lt_aux (f : LinearExtension P) {x y : P} (hxy : x < y) :
    ∃ w : P, x ⋖ w ∧ w ≤ y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let s : Finset P := Finset.univ.filter fun z ↦ x < z ∧ z ≤ y
  have hy_s : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy, le_rfl⟩
  have hs : (s.image f.label).Nonempty := ⟨f.label y, Finset.mem_image_of_mem f.label hy_s⟩
  obtain ⟨w, hw_s, hw_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f.label) hs)
  obtain ⟨-, hxw, hwy⟩ := Finset.mem_filter.mp hw_s
  refine ⟨w, ⟨hxw, fun z hxz hzw ↦ ?_⟩, hwy⟩
  have hz_s : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz, hzw.le.trans hwy⟩
  have hle : f.label w ≤ f.label z :=
    hw_eq ▸ Finset.min'_le (s.image f.label) (f.label z) (Finset.mem_image_of_mem f.label hz_s)
  exact (f.label_lt_label_of_lt hzw).not_ge hle

/-- Among covers of `curr` with $1$-indexed label `≤ i`, there exists one minimizing `f.label`. -/
lemma exists_minCover (i : ℕ) (f : LinearExtension P) (curr : P)
    (h : ∃ y : P, curr ⋖ y ∧ f.label y ≤ i) :
    ∃ y : P, (curr ⋖ y ∧ f.label y ≤ i) ∧
      ∀ z : P, curr ⋖ z → f.label z ≤ i → f.label y ≤ f.label z := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let s : Finset P := Finset.univ.filter fun z ↦ curr ⋖ z ∧ f.label z ≤ i
  obtain ⟨y₀, hy₀⟩ := h
  have hy₀_s : y₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩
  have hs : (s.image f.label).Nonempty := ⟨f.label y₀, Finset.mem_image_of_mem f.label hy₀_s⟩
  obtain ⟨y, hy_s, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f.label) hs)
  obtain ⟨-, hcy⟩ := Finset.mem_filter.mp hy_s
  refine ⟨y, hcy, fun z hcz hzi ↦ ?_⟩
  have hz_s : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcz, hzi⟩
  exact hy_eq ▸ Finset.min'_le (s.image f.label) (f.label z) (Finset.mem_image_of_mem f.label hz_s)

/-- The next element after `curr` in Stanley's sliding-chain promotion up to threshold `i`: the
unique cover `y` of `curr` with `f.label y ≤ i` minimizing `f.label`, or `none` if none exists. -/
noncomputable def nextPromotionElem (i : ℕ) (f : LinearExtension P) (curr : P) : Option P := by
  classical
  exact if h : ∃ y : P, curr ⋖ y ∧ f.label y ≤ i then
    some (exists_minCover i f curr h).choose
  else none

/-- Characterization of `nextPromotionElem i f curr = some y`. -/
lemma nextPromotionElem_eq_some_iff {i : ℕ} {f : LinearExtension P} {curr y : P} :
    nextPromotionElem i f curr = some y ↔
      (curr ⋖ y ∧ f.label y ≤ i) ∧
        ∀ z : P, curr ⋖ z → f.label z ≤ i → f.label y ≤ f.label z := by
  classical
  dsimp only [nextPromotionElem]; split_ifs with h
  · obtain ⟨⟨hcy, hyi⟩, hmin⟩ := (exists_minCover i f curr h).choose_spec
    refine ⟨fun heq ↦ ?_, fun ⟨⟨hcy', hyi'⟩, hmin'⟩ ↦ ?_⟩
    · injection heq with heq'; subst heq'; exact ⟨⟨hcy, hyi⟩, hmin⟩
    · congr 1; exact f.label_injective (le_antisymm (hmin y hcy' hyi') (hmin' _ hcy hyi))
  · exact ⟨(by rintro ⟨⟩), fun ⟨hy, _⟩ ↦ (h ⟨y, hy⟩).elim⟩

/-- Characterization of `nextPromotionElem i f curr = none`. -/
lemma nextPromotionElem_eq_none_iff {i : ℕ} {f : LinearExtension P} {curr : P} :
    nextPromotionElem i f curr = none ↔ ∀ z : P, curr ⋖ z → i < f.label z := by
  classical
  dsimp only [nextPromotionElem]; split_ifs with h
  · refine ⟨(by rintro ⟨⟩), fun hall ↦ ?_⟩
    obtain ⟨y, hcy, hyi⟩ := h; exact ((hall y hcy).not_ge hyi).elim
  · exact ⟨fun _ z hcz ↦ lt_of_not_ge fun hzi ↦ h ⟨z, hcz, hzi⟩, fun _ ↦ rfl⟩

/-- Fuel-bounded builder for Stanley's greedy promotion chain starting from `curr`. -/
noncomputable def promotionChainAux : ℕ → ℕ → LinearExtension P → P → List P
  | 0, _, _, curr => [curr]
  | fuel + 1, i, f, curr =>
    match nextPromotionElem i f curr with
    | none => [curr]
    | some y => curr :: promotionChainAux fuel i f y

private lemma promotionChainAux_eq_of_le :
    ∀ {m n i : ℕ} {f : LinearExtension P} {curr : P},
      i - f.label curr ≤ m → i - f.label curr ≤ n →
      promotionChainAux m i f curr = promotionChainAux n i f curr
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, i, f, curr, _, _ => by
    have hnone : nextPromotionElem i f curr = none :=
      nextPromotionElem_eq_none_iff.mpr fun z hcz ↦ by
        have := f.label_lt_label_of_lt hcz.lt; omega
    simp [promotionChainAux, hnone]
  | _ + 1, 0, i, f, curr, _, _ => by
    have hnone : nextPromotionElem i f curr = none :=
      nextPromotionElem_eq_none_iff.mpr fun z hcz ↦ by
        have := f.label_lt_label_of_lt hcz.lt; omega
    simp [promotionChainAux, hnone]
  | m + 1, n + 1, i, f, curr, _, _ => by
    dsimp only [promotionChainAux]
    rcases hnext : nextPromotionElem i f curr with _ | y
    · rfl
    · dsimp only
      obtain ⟨⟨hcy, _⟩, _⟩ := nextPromotionElem_eq_some_iff.mp hnext
      have := f.label_lt_label_of_lt hcy.lt
      congr 1; exact promotionChainAux_eq_of_le (by omega) (by omega)

private lemma promotionChainAux_step_none {fuel i : ℕ} {f : LinearExtension P} {curr : P}
    (hnone : nextPromotionElem i f curr = none) :
    promotionChainAux fuel i f curr = [curr] := by
  cases fuel <;> simp [promotionChainAux, hnone]

private lemma promotionChainAux_step_some {fuel i : ℕ} {f : LinearExtension P} {curr y : P}
    (hfuel : i - f.label curr ≤ fuel) (hsome : nextPromotionElem i f curr = some y) :
    promotionChainAux fuel i f curr = curr :: promotionChainAux (i - f.label y) i f y := by
  obtain ⟨⟨hcy, _⟩, _⟩ := nextPromotionElem_eq_some_iff.mp hsome
  have := f.label_lt_label_of_lt hcy.lt
  rcases fuel with _ | k; · omega
  · dsimp only [promotionChainAux]; rw [hsome]; dsimp only; congr 1
    exact promotionChainAux_eq_of_le (by omega) le_rfl

/-- Stanley's greedy saturated promotion chain $C_i(f)$ up to label threshold `i`: starts at
`f.toEquiv ⟨0, _⟩` when `1 ≤ i` and `0 < Nat.card P`, repeatedly advancing to the minimum-label
cover of label `≤ i`. -/
noncomputable def promotionChain (i : ℕ) (f : LinearExtension P) : List P :=
  let ft : Fintype P := Fintype.ofFinite P
  if h : 1 ≤ i ∧ 0 < @Fintype.card P ft then
    promotionChainAux i i f
      (f.toEquiv ⟨0, (@Nat.card_eq_fintype_card P ft).symm ▸ h.2⟩)
  else []

lemma promotionChain_eq_of_pos {i : ℕ} (hi : 1 ≤ i) (hP : 0 < Nat.card P)
    (f : LinearExtension P) :
    promotionChain i f = promotionChainAux i i f (f.toEquiv ⟨0, hP⟩) := by
  let ft : Fintype P := Fintype.ofFinite P
  have hcard : @Fintype.card P ft = Nat.card P := (@Nat.card_eq_fintype_card P ft).symm
  have h : 1 ≤ i ∧ 0 < @Fintype.card P ft := ⟨hi, by omega⟩
  simp [promotionChain, h]

private lemma promotionChainAux_ne_nil (fuel i : ℕ) (f : LinearExtension P) (curr : P) :
    promotionChainAux fuel i f curr ≠ [] := by
  cases fuel with
  | zero => simp [promotionChainAux]
  | succ k => dsimp only [promotionChainAux]; cases nextPromotionElem i f curr <;> simp

/-- When `1 ≤ i` and `0 < Nat.card P`, `promotionChain i f` is nonempty. -/
theorem promotionChain_ne_nil {i : ℕ} (hi : 1 ≤ i) (hP : 0 < Nat.card P)
    (f : LinearExtension P) : promotionChain i f ≠ [] := by
  rw [promotionChain_eq_of_pos hi hP f]; exact promotionChainAux_ne_nil i i f _

private lemma isChain_covBy_promotionChainAux (fuel i : ℕ) (f : LinearExtension P) (curr : P) :
    (promotionChainAux fuel i f curr).IsChain (· ⋖ ·) := by
  induction fuel generalizing curr with
  | zero => simp [promotionChainAux]
  | succ k ih =>
    dsimp only [promotionChainAux]
    rcases hnext : nextPromotionElem i f curr with _ | y
    · simp
    · dsimp only
      obtain ⟨⟨hcy, _⟩, _⟩ := nextPromotionElem_eq_some_iff.mp hnext
      have hih := ih y
      rcases hgo : promotionChainAux k i f y with _ | ⟨z, zs⟩
      · exact (promotionChainAux_ne_nil k i f y hgo).elim
      · have hz : z = y := by
          cases k with
          | zero => simp only [promotionChainAux, List.cons.injEq] at hgo; exact hgo.1.symm
          | succ m =>
            dsimp only [promotionChainAux] at hgo
            rcases hny : nextPromotionElem i f y with _ | w <;>
              rw [hny] at hgo <;> simp only [List.cons.injEq] at hgo <;> exact hgo.1.symm
        rw [hgo] at hih; subst hz; exact List.IsChain.cons_cons hcy hih

/-- Adjacent elements of `promotionChain i f` form a saturated chain of covering relations. -/
theorem isChain_covBy_promotionChain (i : ℕ) (f : LinearExtension P) :
    (promotionChain i f).IsChain (· ⋖ ·) := by
  by_cases h : 1 ≤ i ∧ 0 < Nat.card P
  · rw [promotionChain_eq_of_pos h.1 h.2 f]; exact isChain_covBy_promotionChainAux i i f _
  · let ft : Fintype P := Fintype.ofFinite P
    have hcard : @Fintype.card P ft = Nat.card P := (@Nat.card_eq_fintype_card P ft).symm
    have h' : ¬ (1 ≤ i ∧ 0 < @Fintype.card P ft) := by omega
    simp [promotionChain, h']

private lemma promotionChainAux_props {fuel i : ℕ} {f : LinearExtension P} {curr : P}
    (hfuel : i - f.label curr ≤ fuel) (hcurr : f.label curr ≤ i) :
    ∃ u : P, (promotionChainAux fuel i f curr).getLast? = some u ∧
      u ∈ promotionChainAux fuel i f curr ∧ nextPromotionElem i f u = none ∧
      (∀ z ∈ promotionChainAux fuel i f curr, f.label curr ≤ f.label z ∧ f.label z ≤ i) ∧
      ∀ x ∈ promotionChainAux fuel i f curr, (x = u ↔ nextPromotionElem i f x = none) := by
  induction fuel generalizing curr with
  | zero =>
    have hnone : nextPromotionElem i f curr = none :=
      nextPromotionElem_eq_none_iff.mpr fun z hcz ↦
        lt_of_le_of_lt (by omega) (f.label_lt_label_of_lt hcz.lt)
    refine ⟨curr, by simp [promotionChainAux], by simp [promotionChainAux], hnone, ?_, ?_⟩
    · intro z hz; simp only [promotionChainAux, List.mem_singleton] at hz
      subst hz; exact ⟨le_rfl, hcurr⟩
    · intro x hx; simp only [promotionChainAux, List.mem_singleton] at hx
      subst hx; simp [hnone]
  | succ k ih =>
    rcases hnext : nextPromotionElem i f curr with _ | y
    · have hgo : promotionChainAux (k + 1) i f curr = [curr] := by simp [promotionChainAux, hnext]
      rw [hgo]; refine ⟨curr, by simp, by simp, hnext, ?_, ?_⟩
      · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨le_rfl, hcurr⟩
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [hnext]
    · have hgo : promotionChainAux (k + 1) i f curr = curr :: promotionChainAux k i f y := by
        simp [promotionChainAux, hnext]
      rw [hgo]
      obtain ⟨⟨hcy, hyi⟩, _⟩ := nextPromotionElem_eq_some_iff.mp hnext
      have hlt := f.label_lt_label_of_lt hcy.lt
      obtain ⟨u, hlast, hu_mem, hu_none, hbds, hiff⟩ := ih (curr := y) (by omega) hyi
      have hlast_cons : (curr :: promotionChainAux k i f y).getLast? = some u := by
        rcases htl : promotionChainAux k i f y with _ | ⟨z, zs⟩
        · exact (promotionChainAux_ne_nil k i f y htl).elim
        · rw [List.getLast?_cons_cons, ← htl, hlast]
      refine ⟨u, hlast_cons, List.mem_cons_of_mem curr hu_mem, hu_none, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hztail
        · exact ⟨le_rfl, hcurr⟩
        · exact ⟨hlt.le.trans (hbds z hztail).1, (hbds z hztail).2⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hxtail
        · have hne_u : x ≠ u := fun heq ↦ by
            have hy_le := (hbds u hu_mem).1; rw [← heq] at hy_le; omega
          simp [hne_u, hnext]
        · exact hiff x hxtail

private lemma promotionChainAux_succ_terminal {fuel2 i : ℕ} {f : LinearExtension P} {curr : P}
    (hi : i < Nat.card P) (hf2 : i + 1 - f.label curr ≤ fuel2)
    (hnone : nextPromotionElem i f curr = none) :
    let y := f.toEquiv ⟨i, hi⟩
    (curr < y → promotionChainAux fuel2 (i + 1) f curr = [curr, y] ∧
      nextPromotionElem (i + 1) f curr = some y ∧ nextPromotionElem (i + 1) f y = none ∧
      ∀ x ∈ ([curr] : List P), x ≠ curr → nextPromotionElem (i + 1) f x = nextPromotionElem i f x) ∧
    (¬ (curr < y) → promotionChainAux fuel2 (i + 1) f curr = [curr] ∧
      ∀ x ∈ ([curr] : List P), nextPromotionElem (i + 1) f x = nextPromotionElem i f x) := by
  let y := f.toEquiv ⟨i, hi⟩
  have hly : f.label y = i + 1 := label_toEquiv f ⟨i, hi⟩
  have hy_none : nextPromotionElem (i + 1) f y = none :=
    nextPromotionElem_eq_none_iff.mpr fun z hcz ↦ by have := f.label_lt_label_of_lt hcz.lt; omega
  refine ⟨fun hlt ↦ ?_, fun hnlt ↦ ?_⟩
  · obtain ⟨w, hcw, hwy⟩ := exists_covBy_le_of_lt_aux f hlt
    have hwy_eq : w = y := by
      rcases eq_or_lt_of_le hwy with rfl | hwlt; · rfl
      · have := hly ▸ f.label_lt_label_of_lt hwlt
        have := nextPromotionElem_eq_none_iff.mp hnone w hcw; omega
    subst hwy_eq
    have hnext_u : nextPromotionElem (i + 1) f curr = some y := by
      refine nextPromotionElem_eq_some_iff.mpr ⟨⟨hcw, by omega⟩, fun z hcz _ ↦ ?_⟩
      have := nextPromotionElem_eq_none_iff.mp hnone z hcz; omega
    refine ⟨by rw [promotionChainAux_step_some hf2 hnext_u, promotionChainAux_step_none hy_none],
      hnext_u, hy_none, fun x hx hne ↦ (hne (List.mem_singleton.mp hx)).elim⟩
  · have hnext_u : nextPromotionElem (i + 1) f curr = none := by
      refine nextPromotionElem_eq_none_iff.mpr fun z hcz ↦ ?_
      have := nextPromotionElem_eq_none_iff.mp hnone z hcz
      have hzy : z ≠ y := by rintro rfl; exact hnlt hcz.lt
      have : f.label z ≠ i + 1 := fun hl ↦ hzy (f.label_injective (hl.trans hly.symm)); omega
    refine ⟨promotionChainAux_step_none hnext_u, fun x hx ↦ ?_⟩
    rw [List.mem_singleton.mp hx, hnext_u, hnone]

private lemma promotionChainAux_succ_step {fuel1 fuel2 i : ℕ} {f : LinearExtension P}
    {curr u : P} (hi : i < Nat.card P) (hcurr : f.label curr ≤ i)
    (hf1 : i - f.label curr ≤ fuel1) (hf2 : i + 1 - f.label curr ≤ fuel2)
    (hlast : (promotionChainAux fuel1 i f curr).getLast? = some u) :
    let c := promotionChainAux fuel1 i f curr
    let y := f.toEquiv ⟨i, hi⟩
    (u < y → promotionChainAux fuel2 (i + 1) f curr = c ++ [y] ∧
      nextPromotionElem (i + 1) f u = some y ∧ nextPromotionElem (i + 1) f y = none ∧
      ∀ x ∈ c, x ≠ u → nextPromotionElem (i + 1) f x = nextPromotionElem i f x) ∧
    (¬ (u < y) → promotionChainAux fuel2 (i + 1) f curr = c ∧
      ∀ x ∈ c, nextPromotionElem (i + 1) f x = nextPromotionElem i f x) := by
  induction fuel1 generalizing fuel2 curr with
  | zero =>
    have hnone_i : nextPromotionElem i f curr = none :=
      nextPromotionElem_eq_none_iff.mpr fun z hcz ↦
        lt_of_le_of_lt (by omega) (f.label_lt_label_of_lt hcz.lt)
    have hu_eq : curr = u := by simpa [promotionChainAux] using hlast
    subst hu_eq; dsimp only [promotionChainAux]
    exact promotionChainAux_succ_terminal hi hf2 hnone_i
  | succ k ih =>
    rcases hnext : nextPromotionElem i f curr with _ | w
    · have hgo1 : promotionChainAux (k + 1) i f curr = [curr] := by simp [promotionChainAux, hnext]
      rw [hgo1] at hlast ⊢
      have hu_eq : curr = u := by simpa using hlast
      subst hu_eq; exact promotionChainAux_succ_terminal hi hf2 hnext
    · have hgo1 : promotionChainAux (k + 1) i f curr = curr :: promotionChainAux k i f w := by
        simp [promotionChainAux, hnext]
      rw [hgo1] at hlast ⊢
      have hlast' : (promotionChainAux k i f w).getLast? = some u := by
        rcases htl : promotionChainAux k i f w with _ | ⟨z, zs⟩
        · exact (promotionChainAux_ne_nil k i f w htl).elim
        · rw [htl] at hlast
          rwa [List.getLast?_cons_cons] at hlast
      obtain ⟨⟨hcw, hwi⟩, hmin⟩ := nextPromotionElem_eq_some_iff.mp hnext
      have := f.label_lt_label_of_lt hcw.lt
      have hnext_i1 : nextPromotionElem (i + 1) f curr = some w := by
        refine nextPromotionElem_eq_some_iff.mpr ⟨⟨hcw, by omega⟩, fun z hcz _ ↦ ?_⟩
        rcases le_or_gt (f.label z) i with hzi' | _; · exact hmin z hcz hzi'
        · omega
      obtain ⟨ih_lt, ih_nlt⟩ := ih (fuel2 := i + 1 - f.label w) hwi (by omega) le_rfl hlast'
      refine ⟨fun hlt ↦ ?_, fun hnlt ↦ ?_⟩
      · obtain ⟨hgo_w, hu_next, hy_next, hrest⟩ := ih_lt hlt
        refine ⟨by rw [promotionChainAux_step_some hf2 hnext_i1, hgo_w, List.cons_append],
          hu_next, hy_next, fun x hx hne ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtail; · rw [hnext_i1, hnext]
        · exact hrest x hxtail hne
      · obtain ⟨hgo_w, hrest⟩ := ih_nlt hnlt
        refine ⟨by rw [promotionChainAux_step_some hf2 hnext_i1, hgo_w], fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxtail; · rw [hnext_i1, hnext]
        · exact hrest x hxtail

/-- The $1$-indexed sliding-chain labeling $\ell'_i(f) : P \to \mathbb{N}$ produced by Stanley's
jeu-de-taquin procedure at threshold `i`. -/
noncomputable def jdtLabel (i : ℕ) (f : LinearExtension P) (x : P) : ℕ := by
  classical
  exact if x ∈ promotionChain i f then
    match nextPromotionElem i f x with
    | some w => f.label w - 1
    | none => i
  else if f.label x ≤ i then f.label x - 1 else f.label x

/-- Pointwise identity between Stanley's sliding-chain labeling `jdtLabel i f` and
`(promotion i f).label` for `1 ≤ i ≤ Nat.card P`. -/
theorem jdtLabel_eq_label_promotion {i : ℕ} (hi : 1 ≤ i ∧ i ≤ Nat.card P)
    (f : LinearExtension P) (x : P) :
    jdtLabel i f x = (promotion i f).label x := by
  have hP : 0 < Nat.card P := by omega
  suffices hall : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.card P → ∀ z : P,
      jdtLabel m f z = (promotion m f).label z from hall i hi.1 hi.2 x
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _ z
    let c₀ := f.toEquiv ⟨0, hP⟩
    have hlc₀ : f.label c₀ = 1 := label_toEquiv f ⟨0, hP⟩
    have hc₀_none : nextPromotionElem 1 f c₀ = none :=
      nextPromotionElem_eq_none_iff.mpr fun w hcw ↦ by have := f.label_lt_label_of_lt hcw.lt; omega
    have hchain1 : promotionChain 1 f = [c₀] := by
      rw [promotionChain_eq_of_pos le_rfl hP f]; dsimp only [promotionChainAux]; rw [hc₀_none]
    dsimp only [jdtLabel]; rw [hchain1, promotion_one]
    by_cases hzc : z = c₀
    · subst hzc; simp [hc₀_none, hlc₀]
    · have h1 := f.one_le_label z
      have hne : f.label z ≠ 1 := fun hl ↦ hzc (f.label_injective (hl.trans hlc₀.symm))
      have hnle : ¬ (f.label z ≤ 1) := by omega
      simp [hzc, hnle]
  | succ i hi1 ih =>
    intro hi_succ x
    have hi_lt : i < Nat.card P := by omega
    let g := promotion i f
    have ih' : ∀ z : P, jdtLabel i f z = g.label z := ih (by omega)
    let c₀ := f.toEquiv ⟨0, hP⟩
    have hlc₀ : f.label c₀ = 1 := label_toEquiv f ⟨0, hP⟩
    have hchain_i : promotionChain i f = promotionChainAux i i f c₀ :=
      promotionChain_eq_of_pos hi1 hP f
    have hchain_i1 : promotionChain (i + 1) f = promotionChainAux (i + 1) (i + 1) f c₀ :=
      promotionChain_eq_of_pos (by omega) hP f
    obtain ⟨u, hlast_u, hu_mem, hu_none, hbds, hlast_iff⟩ :=
      promotionChainAux_props (fuel := i) (i := i) (f := f) (curr := c₀) (by omega) (by omega)
    obtain ⟨hstep_lt, hstep_nlt⟩ :=
      promotionChainAux_succ_step (fuel1 := i) (fuel2 := i + 1) (i := i) (f := f) (curr := c₀)
        hi_lt (by omega) (by omega) (by omega) hlast_u
    set c := promotionChainAux i i f c₀
    set y := f.toEquiv ⟨i, hi_lt⟩
    have hly : f.label y = i + 1 := label_toEquiv f ⟨i, hi_lt⟩
    have hy_not_c : y ∉ c := fun hmem ↦ by have := (hbds y hmem).2; omega
    have hlu_g : g.label u = i := by
      rw [← ih' u]; dsimp only [jdtLabel]; rw [hchain_i]
      simp only [hu_mem, ↓reduceIte, hu_none]
    have hly_g : g.label y = i + 1 := by
      rw [← ih' y]; dsimp only [jdtLabel]; rw [hchain_i]
      simp only [hy_not_c, ↓reduceIte, hly]
      split_ifs <;> omega
    have hg_u : g.toEquiv ⟨i - 1, by omega⟩ = u :=
      g.label_injective (by rw [label_toEquiv, hlu_g]; dsimp only; omega)
    have hg_y : g.toEquiv ⟨i, hi_lt⟩ = y := g.label_injective (by rw [label_toEquiv, hly_g])
    have huy_ne : u ≠ y := fun heq ↦ by have := congr_arg g.label heq; omega
    rw [promotion_succ_of_one_le hi1]
    change jdtLabel (i + 1) f x = (benderKnuth i g).label x
    by_cases hlt_uy : u < y
    · obtain ⟨hgo_eq, hu_next1, hy_next1, hrest_next⟩ := hstep_lt hlt_uy
      have hcomp : g.toEquiv ⟨i - 1, by omega⟩ ≤ g.toEquiv ⟨i, hi_lt⟩ := by
        rw [hg_u, hg_y]; exact hlt_uy.le
      rw [benderKnuth_apply_of_comparable hi1 hi_lt g hcomp, ← ih' x]
      dsimp only [jdtLabel]; rw [hchain_i1, hchain_i, hgo_eq]
      by_cases hxy : x = y
      · rw [hxy]
        simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte, hy_next1,
          hy_not_c, hly]
        split_ifs <;> omega
      · by_cases hxu : x = u
        · rw [hxu]
          simp only [List.mem_append, List.mem_singleton, hu_mem, true_or, ↓reduceIte,
            hu_next1, hu_none, hly]
          omega
        · by_cases hxc : x ∈ c
          · have hnx_ne : nextPromotionElem i f x ≠ none :=
              fun hn ↦ hxu ((hlast_iff x hxc).mpr hn)
            simp only [List.mem_append, List.mem_singleton, hxc, true_or, ↓reduceIte,
              hrest_next x hxc hxu]
            rcases hnx : nextPromotionElem i f x with _ | w
            · exact (hnx_ne hnx).elim
            · rfl
          · have : f.label x ≠ i + 1 := fun hl ↦ hxy (f.label_injective (hl.trans hly.symm))
            by_cases hlxi : f.label x ≤ i
            · have hlxi1 : f.label x ≤ i + 1 := by omega
              simp only [List.mem_append, List.mem_singleton, hxc, hxy, or_self, ↓reduceIte,
                hlxi, hlxi1]
            · have hlxi1 : ¬ (f.label x ≤ i + 1) := by omega
              simp only [List.mem_append, List.mem_singleton, hxc, hxy, or_self, ↓reduceIte,
                hlxi, hlxi1]
    · obtain ⟨hgo_eq, hrest_next⟩ := hstep_nlt hlt_uy
      have hinc : ¬ (g.toEquiv ⟨i - 1, by omega⟩ ≤ g.toEquiv ⟨i, hi_lt⟩) := by
        rw [hg_u, hg_y]; exact fun hle ↦ hlt_uy (lt_of_le_of_ne hle huy_ne)
      obtain ⟨hl_swap_u, hl_swap_y⟩ := label_benderKnuth_swap hi1 hi_lt g hinc
      rw [hg_u] at hl_swap_u; rw [hg_y] at hl_swap_y
      by_cases hxu : x = u
      · rw [hxu, hl_swap_u]; dsimp only [jdtLabel]; rw [hchain_i1, hgo_eq]
        simp only [hu_mem, ↓reduceIte, hrest_next u hu_mem, hu_none]
      · by_cases hxy : x = y
        · rw [hxy, hl_swap_y]; dsimp only [jdtLabel]; rw [hchain_i1, hgo_eq]
          simp only [hy_not_c, ↓reduceIte, hly, le_refl]
          omega
        · have hgx_ne_i : g.label x ≠ i := fun hl ↦ hxu (g.label_injective (hl.trans hlu_g.symm))
          have hgx_ne_i1 : g.label x ≠ i + 1 := fun hl ↦
            hxy (g.label_injective (hl.trans hly_g.symm))
          rw [label_benderKnuth_of_ne g hgx_ne_i hgx_ne_i1, ← ih' x]
          dsimp only [jdtLabel]; rw [hchain_i1, hchain_i, hgo_eq]
          by_cases hxc : x ∈ c
          · have hnx_ne : nextPromotionElem i f x ≠ none :=
              fun hn ↦ hxu ((hlast_iff x hxc).mpr hn)
            simp only [hxc, ↓reduceIte, hrest_next x hxc]
            rcases hnx : nextPromotionElem i f x with _ | w
            · exact (hnx_ne hnx).elim
            · rfl
          · have : f.label x ≠ i + 1 := fun hl ↦ hxy (f.label_injective (hl.trans hly.symm))
            by_cases hlxi : f.label x ≤ i
            · have hlxi1 : f.label x ≤ i + 1 := by omega
              simp only [hxc, ↓reduceIte, hlxi, hlxi1]
            · have hlxi1 : ¬ (f.label x ≤ i + 1) := by omega
              simp only [hxc, ↓reduceIte, hlxi, hlxi1]

/-- `jdtLabel i f` maps `Set.univ` bijectively onto `Set.Icc 1 (Nat.card P)` when
`1 ≤ i ≤ Nat.card P`. -/
lemma jdtLabel_bijOn {i : ℕ} (hi : 1 ≤ i ∧ i ≤ Nat.card P) (f : LinearExtension P) :
    Set.BijOn (jdtLabel i f) Set.univ (Set.Icc 1 (Nat.card P)) :=
  funext (jdtLabel_eq_label_promotion hi f) ▸ (promotion i f).bijOn_label

/-- `jdtLabel i f` is strictly order-preserving when `1 ≤ i ≤ Nat.card P`. -/
lemma jdtLabel_lt_of_lt {i : ℕ} (hi : 1 ≤ i ∧ i ≤ Nat.card P) (f : LinearExtension P)
    {x y : P} (hxy : x < y) : jdtLabel i f x < jdtLabel i f y := by
  rw [jdtLabel_eq_label_promotion hi f x, jdtLabel_eq_label_promotion hi f y]
  exact (promotion i f).label_lt_label_of_lt hxy

/-- Stanley's sliding-chain (jeu-de-taquin) promotion $\partial_i^{\mathrm{jdt}}(f)$ for
`1 ≤ i ≤ Nat.card P`. -/
noncomputable def jdtPromotion (i : ℕ) (hi : 1 ≤ i ∧ i ≤ Nat.card P)
    (f : LinearExtension P) : LinearExtension P :=
  ofLabeling (jdtLabel i f) (jdtLabel_bijOn hi f) (fun _ _ h ↦ jdtLabel_lt_of_lt hi f h)

@[simp, grind =] lemma label_jdtPromotion (i : ℕ) (hi : 1 ≤ i ∧ i ≤ Nat.card P)
    (f : LinearExtension P) (x : P) : (jdtPromotion i hi f).label x = jdtLabel i f x :=
  label_ofLabeling _ _ _ x

/-- **Stanley's Promotion Theorem**: for every `1 ≤ i ≤ Nat.card P` and every linear extension
`f : LinearExtension P`, jeu-de-taquin sliding-chain promotion coincides with algebraic promotion
$\partial_i = t_{i-1} t_{i-2} \cdots t_1$. -/
theorem jdtPromotion_eq_promotion {i : ℕ} (hi : 1 ≤ i ∧ i ≤ Nat.card P)
    (f : LinearExtension P) : jdtPromotion i hi f = promotion i f :=
  ext_label fun x ↦ (label_jdtPromotion i hi f x).trans (jdtLabel_eq_label_promotion hi f x)

end Promotion

/-! ### 4. Evacuation and Interval Evacuation -/

section Evacuation

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Prefix evacuation $q_i \in \mathrm{Perm}(\mathcal{L}(P))$: $q_0 = 1$ and
$q_{m+1} = q_m \partial_{m+2} = t_1 (t_2 t_1) \cdots (t_{m+1} \cdots t_1)$. -/
@[expose] noncomputable def evacuation : ℕ → Equiv.Perm (LinearExtension P)
  | 0 => 1
  | m + 1 => evacuation m * promotion (m + 2)

@[simp, grind =] lemma evacuation_zero : evacuation (P := P) 0 = 1 := by
  let _ : Fintype P := Fintype.ofFinite P; rfl

lemma evacuation_succ (m : ℕ) :
    evacuation (P := P) (m + 1) = evacuation m * promotion (m + 2) := rfl

lemma evacuation_one : evacuation (P := P) 1 = benderKnuth 1 := by
  simp [evacuation_succ, promotion_two]

/-- `evacuation m` commutes with `benderKnuth r` whenever `m + 1 < r`. -/
theorem evacuation_comm_benderKnuth {m r : ℕ} (hmr : m + 1 < r) :
    evacuation (P := P) m * benderKnuth r = benderKnuth r * evacuation m := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [evacuation_succ, mul_assoc, promotion_comm_benderKnuth (by omega),
      ← mul_assoc, ih (by omega), mul_assoc]

/-- Dual ascending-sweep factorization: $q_{m+1} = \partial_{m+2}^{-1}\, q_m$. -/
theorem evacuation_succ_eq_inv_promotion_mul (m : ℕ) :
    evacuation (P := P) (m + 1) = (promotion (m + 2))⁻¹ * evacuation m := by
  induction m with
  | zero => simp [evacuation_one, promotion_two]
  | succ d ih =>
    calc
      evacuation (P := P) (d + 2) = evacuation (d + 1) * promotion (d + 3) := rfl
      _ = ((promotion (d + 2))⁻¹ * evacuation d) *
            (benderKnuth (d + 2) * promotion (d + 2)) := by rw [ih, promotion_add_two (d + 1)]
      _ = (promotion (d + 2))⁻¹ * (evacuation d * benderKnuth (d + 2)) *
            promotion (d + 2) := by group
      _ = ((promotion (d + 2))⁻¹ * benderKnuth (d + 2)) *
            (evacuation d * promotion (d + 2)) := by
            rw [evacuation_comm_benderKnuth (by omega)]; group
      _ = (promotion (d + 3))⁻¹ * evacuation (d + 1) := by
            rw [← inv_promotion_add_two (d + 1), ← evacuation_succ]

/-- **Stanley's Evacuation Involution Theorem**: $q_i^2 = 1$ for every $i \in \mathbb{N}$. -/
@[simp, grind =] theorem evacuation_mul_self (i : ℕ) :
    evacuation (P := P) i * evacuation i = 1 := by
  induction i with
  | zero => simp
  | succ m ih =>
    have h1 : evacuation (P := P) (m + 1) = evacuation m * promotion (m + 2) := rfl
    have h2 := evacuation_succ_eq_inv_promotion_mul (P := P) m
    calc
      evacuation (P := P) (m + 1) * evacuation (m + 1)
        = (evacuation m * promotion (m + 2)) * ((promotion (m + 2))⁻¹ * evacuation m) :=
            congr_arg₂ (· * ·) h1 h2
      _ = evacuation m * (promotion (m + 2) * (promotion (m + 2))⁻¹) * evacuation m := by group
      _ = evacuation m * evacuation m := by simp
      _ = 1 := ih

@[simp, grind =] theorem evacuation_sq (i : ℕ) : (evacuation (P := P) i) ^ 2 = 1 := by
  rw [sq, evacuation_mul_self]

@[simp, grind =] theorem evacuation_inv (i : ℕ) : (evacuation (P := P) i)⁻¹ = evacuation i :=
  inv_eq_iff_mul_eq_one.mpr (evacuation_mul_self i)

@[simp, grind =] theorem evacuation_apply_apply (i : ℕ) (f : LinearExtension P) :
    evacuation i (evacuation i f) = f :=
  congr_arg (fun σ : Equiv.Perm (LinearExtension P) ↦ σ f) (evacuation_mul_self i)

@[simp, grind =] theorem evacuation_symm (i : ℕ) : (evacuation (P := P) i).symm = evacuation i :=
  evacuation_inv i

/-- Order-isomorphism equivariance of `evacuation`. -/
@[simp, grind =] theorem linearExtensionCongr_evacuation {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (i : ℕ) (f : LinearExtension P) :
    OrderIso.linearExtensionCongr e (evacuation i f) =
      evacuation i (OrderIso.linearExtensionCongr e f) := by
  induction i generalizing f with
  | zero => rfl
  | succ m ih =>
    change OrderIso.linearExtensionCongr e (evacuation m (promotion (m + 2) f)) =
      evacuation m (promotion (m + 2) (OrderIso.linearExtensionCongr e f))
    rw [ih (promotion (m + 2) f), linearExtensionCongr_promotion]

/-- Interval evacuation $q_{j,k} = q_{k-1} q_{k-j} q_{k-1} \in \mathrm{Perm}(\mathcal{L}(P))$. -/
@[expose] noncomputable def intervalEvacuation (j k : ℕ) : Equiv.Perm (LinearExtension P) :=
  evacuation (k - 1) * evacuation (k - j) * evacuation (k - 1)

lemma intervalEvacuation_def (j k : ℕ) :
    intervalEvacuation (P := P) j k =
      evacuation (k - 1) * evacuation (k - j) * evacuation (k - 1) := rfl

/-- Every interval evacuation operator $q_{j,k}$ is an involution. -/
@[simp, grind =] theorem intervalEvacuation_mul_self (j k : ℕ) :
    intervalEvacuation (P := P) j k * intervalEvacuation j k = 1 := by
  calc
    intervalEvacuation (P := P) j k * intervalEvacuation j k
      = evacuation (k - 1) * evacuation (k - j) * (evacuation (k - 1) * evacuation (k - 1)) *
          evacuation (k - j) * evacuation (k - 1) := by simp only [intervalEvacuation_def]; group
    _ = evacuation (k - 1) * (evacuation (k - j) * evacuation (k - j)) * evacuation (k - 1) := by
          rw [evacuation_mul_self]; group
    _ = evacuation (k - 1) * evacuation (k - 1) := by rw [evacuation_mul_self]; group
    _ = 1 := evacuation_mul_self (k - 1)

@[simp, grind =] theorem intervalEvacuation_sq (j k : ℕ) :
    (intervalEvacuation (P := P) j k) ^ 2 = 1 := by rw [sq, intervalEvacuation_mul_self]

@[simp, grind =] theorem intervalEvacuation_inv (j k : ℕ) :
    (intervalEvacuation (P := P) j k)⁻¹ = intervalEvacuation j k :=
  inv_eq_iff_mul_eq_one.mpr (intervalEvacuation_mul_self j k)

@[simp, grind =] theorem intervalEvacuation_apply_apply (j k : ℕ) (f : LinearExtension P) :
    intervalEvacuation j k (intervalEvacuation j k f) = f :=
  congr_arg (fun σ : Equiv.Perm (LinearExtension P) ↦ σ f) (intervalEvacuation_mul_self j k)

@[simp, grind =] theorem intervalEvacuation_symm (j k : ℕ) :
    (intervalEvacuation (P := P) j k).symm = intervalEvacuation j k := intervalEvacuation_inv j k

/-- Order-isomorphism equivariance of `intervalEvacuation`. -/
@[simp, grind =] theorem linearExtensionCongr_intervalEvacuation {Q : Type*} [PartialOrder Q]
    [Finite Q] (e : P ≃o Q) (j k : ℕ) (f : LinearExtension P) :
    OrderIso.linearExtensionCongr e (intervalEvacuation j k f) =
      intervalEvacuation j k (OrderIso.linearExtensionCongr e f) := by
  change OrderIso.linearExtensionCongr e
      (evacuation (k - 1) (evacuation (k - j) (evacuation (k - 1) f))) =
    evacuation (k - 1) (evacuation (k - j)
      (evacuation (k - 1) (OrderIso.linearExtensionCongr e f)))
  rw [linearExtensionCongr_evacuation, linearExtensionCongr_evacuation,
    linearExtensionCongr_evacuation]

end Evacuation

end LinearExtension

end PaperLib.Order
