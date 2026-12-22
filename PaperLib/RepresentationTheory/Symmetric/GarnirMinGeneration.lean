module

public import PaperLib.RepresentationTheory.Symmetric.ColumnTabloid
public import TauCeti.RepresentationTheory.Symmetric.Specht.Garnir

/-!
# Minimal Garnir Generation and Garnir-Set Antisymmetrizers

Over any field $k$ of characteristic zero, this module establishes two core structural properties
of Fulton's Garnir relations inside the column-tabloid space $M^\mu_k$:

1. **Minimal Garnir generation** (`SymmetricGroup.garnirMinColSubmodule_eq_garnirColSubmodule`,
   `SymmetricGroup.garnirMinSubmodule_eq_garnirSubmodule`): the single-entry column exchanges
   ($k = 1$) generate all Fulton Garnir relations ($1 \le k \le \mu.\mathrm{colLen}(c + 1)$) column
   by column and globally.
2. **Garnir-set antisymmetrizers**
   (`TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_garnirSet_columnTabloid_mem`):
   for every cell $(i, c)$ with $(i, c + 1) \in \mu$, the antisymmetrizer $A_{X(t, i, c)}$ sends
   $\bar{t}$ into $G^{\mu, \min}_c$.

## Main declarations

* `SymmetricGroup.garnirMinColSubmodule_eq_garnirColSubmodule` and
  `SymmetricGroup.garnirMinSubmodule_eq_garnirSubmodule`.
* `TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_garnirSet_columnTabloid_mem`.

## References

* Tamar Friedmann, Phil Hanlon, Michelle L. Wachs, *A New Presentation for Specht Modules with
  Distinct Parts*, arXiv:2307.00587 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators MonoidAlgebra

namespace SymmetricGroup

open TauCeti

/-! ## Minimal Garnir relations generate all Fulton Garnir relations -/

section MinGarnirGeneration

private def mkCell (μ : YoungDiagram) (r c : ℕ) (hr : r < μ.colLen c) : ↥μ.cells :=
  ⟨(r, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩

private noncomputable def exchangeSum (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (c r : ℕ) (hr : r ≤ μ.colLen (c + 1)) : columnTabloidSpace R μ :=
  ∑ I : {I : Finset (Fin (μ.colLen c)) // I.card = r},
    columnTabloid R (YoungTableau.colExchange t c r hr I.val I.property)

private noncomputable def singleRowExchangeSum (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (c : ℕ) (a : Fin (μ.colLen (c + 1))) : columnTabloidSpace R μ :=
  ∑ i : Fin (μ.colLen c),
    columnTabloid R (YoungTableau.relabel
      (Equiv.swap (t (mkCell μ i.val c i.isLt)) (t (mkCell μ a.val (c + 1) a.isLt))) t)

private theorem singleRowExchangeSum_zero_eq_exchangeSum_one (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) (c : ℕ) (h1 : 1 ≤ μ.colLen (c + 1)) :
    singleRowExchangeSum R t c ⟨0, h1⟩ = exchangeSum R t c 1 h1 := by
  let e : Fin (μ.colLen c) ≃ {I : Finset (Fin (μ.colLen c)) // I.card = 1} :=
    { toFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
      invFun := fun I ↦ (Finset.card_eq_one.mp I.property).choose
      left_inv := fun i ↦ Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
      right_inv := fun I ↦ Subtype.ext (Finset.card_eq_one.mp I.property).choose_spec.symm }
  rw [singleRowExchangeSum, exchangeSum]
  refine Fintype.sum_equiv e _ _ fun i ↦ congrArg (columnTabloid R) (Equiv.ext fun x ↦ ?_)
  rw [YoungTableau.relabel_apply, YoungTableau.colExchange_apply]
  by_cases hxc : (x : ℕ × ℕ).2 = c
  · have hrx : (x : ℕ × ℕ).1 < μ.colLen c :=
      hxc ▸ YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.property)
    by_cases hxi : (⟨(x : ℕ × ℕ).1, hrx⟩ : Fin (μ.colLen c)) = i
    · have hx : x = mkCell μ i.val c i.isLt := Subtype.ext (Prod.ext (congrArg Fin.val hxi) hxc)
      have hp : colExchangeCellPerm μ c 1 h1 ({i} : Finset (Fin (μ.colLen c)))
          (Finset.card_singleton i) (mkCell μ i.val c i.isLt) = mkCell μ 0 (c + 1) h1 := by
        simpa [mkCell] using colExchangeCellPerm_apply_mem μ c 1 h1 {i}
          (Finset.card_singleton i) i (Finset.mem_singleton_self i)
      rw [hx, Equiv.swap_apply_left]
      exact congrArg t hp.symm
    · have hnot : (⟨(x : ℕ × ℕ).1, hrx⟩ : Fin (μ.colLen c)) ∉
          ({i} : Finset (Fin (μ.colLen c))) := by simp [hxi]
      have hp : colExchangeCellPerm μ c 1 h1 ({i} : Finset (Fin (μ.colLen c)))
          (Finset.card_singleton i) x = x :=
        colExchangeCellPerm_apply_other μ c 1 h1 {i} (Finset.card_singleton i) x
          (fun _ _ ↦ hnot)
          (fun h1' ↦ absurd (hxc.symm.trans h1') (Nat.ne_of_lt (Nat.lt_succ_self c)))
      have hne1 : t x ≠ t (mkCell μ i.val c i.isLt) :=
        t.injective.ne fun h ↦ hxi (Fin.ext (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h))
      have hne2 : t x ≠ t (mkCell μ 0 (c + 1) h1) :=
        t.injective.ne fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self c)
          (hxc.symm.trans (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact congrArg t hp.symm
  · by_cases hxc1 : (x : ℕ × ℕ).2 = c + 1
    · by_cases hrx0 : (x : ℕ × ℕ).1 < 1
      · have hx : x = mkCell μ 0 (c + 1) h1 :=
          Subtype.ext (Prod.ext (Nat.lt_one_iff.mp hrx0) hxc1)
        have hp : colExchangeCellPerm μ c 1 h1 ({i} : Finset (Fin (μ.colLen c)))
            (Finset.card_singleton i) (mkCell μ 0 (c + 1) h1) = mkCell μ i.val c i.isLt := by
          simpa [mkCell] using colExchangeCellPerm_apply_col_succ μ c 1 h1 {i}
            (Finset.card_singleton i) ⟨0, Nat.zero_lt_one⟩
        rw [hx, Equiv.swap_apply_right]
        exact congrArg t hp.symm
      · have hp : colExchangeCellPerm μ c 1 h1 ({i} : Finset (Fin (μ.colLen c)))
            (Finset.card_singleton i) x = x :=
          colExchangeCellPerm_apply_other μ c 1 h1 {i} (Finset.card_singleton i) x
            (fun hc _ ↦ absurd hc hxc) (fun _ ↦ not_lt.mp hrx0)
        have hne1 : t x ≠ t (mkCell μ i.val c i.isLt) :=
          t.injective.ne fun h ↦ hxc (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
        have hne2 : t x ≠ t (mkCell μ 0 (c + 1) h1) :=
          t.injective.ne fun h ↦
            hrx0 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h ▸ Nat.zero_lt_one)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact congrArg t hp.symm
    · have hp : colExchangeCellPerm μ c 1 h1 ({i} : Finset (Fin (μ.colLen c)))
          (Finset.card_singleton i) x = x :=
        colExchangeCellPerm_apply_other μ c 1 h1 {i} (Finset.card_singleton i) x
          (fun hc _ ↦ absurd hc hxc) (fun hc1 ↦ absurd hc1 hxc1)
      have hne1 : t x ≠ t (mkCell μ i.val c i.isLt) :=
        t.injective.ne fun h ↦ hxc (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
      have hne2 : t x ≠ t (mkCell μ 0 (c + 1) h1) :=
        t.injective.ne fun h ↦ hxc1 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact congrArg t hp.symm

private theorem sub_singleRowExchangeSum_mem_garnirMinColSubmodule (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) (c : ℕ) (a : Fin (μ.colLen (c + 1))) :
    columnTabloid R t - singleRowExchangeSum R t c a ∈ garnirMinColSubmodule R μ c := by
  have h1 : 1 ≤ μ.colLen (c + 1) := Nat.succ_le_of_lt a.pos
  let x₀ := t (mkCell μ 0 (c + 1) h1)
  let xa := t (mkCell μ a.val (c + 1) a.isLt)
  let τ := Equiv.swap x₀ xa
  have hτ_col : τ ∈ YoungTableau.colSubgroup t := by
    rcases eq_or_ne x₀ xa with h | h
    · simp [τ, h]
    · exact YoungTableau.swap_mem_colSubgroup (by simp [x₀, xa, mkCell])
  have hfg : YoungTableau.fultonGarnir R (YoungTableau.relabel τ t) c 1 h1 =
      ((Equiv.Perm.sign τ : ℤ) : R) • (columnTabloid R t - singleRowExchangeSum R t c a) := by
    rw [YoungTableau.fultonGarnir_def]
    change columnTabloid R (YoungTableau.relabel τ t) -
        exchangeSum R (YoungTableau.relabel τ t) c 1 h1 = _
    rw [← singleRowExchangeSum_zero_eq_exchangeSum_one R _ c h1,
      columnTabloid_relabel_of_mem_colSubgroup R hτ_col, smul_sub]
    congr 1
    rw [singleRowExchangeSum, singleRowExchangeSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let xi := t (mkCell μ i.val c i.isLt)
    have hxi0 : xi ≠ x₀ := t.injective.ne fun h ↦
      Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
    have hxia : xi ≠ xa := t.injective.ne fun h ↦
      Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
    have hτ_i : τ xi = xi := Equiv.swap_apply_of_ne_of_ne hxi0 hxia
    have hτ_0 : τ x₀ = xa := Equiv.swap_apply_left x₀ xa
    set u := YoungTableau.relabel (Equiv.swap xi xa) t
    let γ : Equiv.Perm (Fin μ.card) := if a.val = 0 then 1 else Equiv.swap xi x₀
    have hγ_col : γ ∈ YoungTableau.colSubgroup u := by
      dsimp only [γ]
      split_ifs with ha0
      · exact one_mem _
      · refine YoungTableau.swap_mem_colSubgroup ?_
        have hx0a : x₀ ≠ xa := t.injective.ne fun h ↦
          ha0 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h).symm
        have hcol_xi : YoungTableau.colIndex u xi = c + 1 := by
          rw [YoungTableau.colIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left]
          simp [xa, mkCell]
        have hcol_x0 : YoungTableau.colIndex u x₀ = c + 1 := by
          rw [YoungTableau.colIndex_relabel, Equiv.swap_inv,
            Equiv.swap_apply_of_ne_of_ne hxi0.symm hx0a]
          simp [x₀, mkCell]
        exact hcol_xi.trans hcol_x0.symm
    have hsign_γ : Equiv.Perm.sign γ = Equiv.Perm.sign τ := by
      dsimp only [γ, τ]
      split_ifs with ha0
      · have hx0a : x₀ = xa := congrArg t (Subtype.ext (Prod.ext ha0.symm rfl))
        simp [hx0a]
      · have hx0a : x₀ ≠ xa := t.injective.ne fun h ↦
          ha0 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h).symm
        rw [Equiv.Perm.sign_swap hxi0, Equiv.Perm.sign_swap hx0a]
    have hperm_eq : Equiv.swap xi xa * τ = γ * Equiv.swap xi xa := by
      ext w
      dsimp only [γ, τ]
      split_ifs with ha0
      · have hx0a : x₀ = xa := congrArg t (Subtype.ext (Prod.ext ha0.symm rfl))
        simp [hx0a]
      · have hx0a : x₀ ≠ xa := t.injective.ne fun h ↦
          ha0 (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h).symm
        rcases eq_or_ne w x₀ with rfl | hw0
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hxi0.symm hx0a]
        · rcases eq_or_ne w xa with rfl | hwa
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hxi0.symm hx0a]
          · rcases eq_or_ne w xi with rfl | hwi
            · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hxi0 hxia,
                Equiv.swap_apply_of_ne_of_ne hxia.symm hx0a.symm]
            · simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hw0 hwa, Equiv.swap_apply_of_ne_of_ne hwi hwa,
                Equiv.swap_apply_of_ne_of_ne hwi hw0]
    have hrel : YoungTableau.relabel
        (Equiv.swap (YoungTableau.relabel τ t (mkCell μ i.val c i.isLt))
          (YoungTableau.relabel τ t (mkCell μ 0 (c + 1) h1))) (YoungTableau.relabel τ t) =
        YoungTableau.relabel γ u := by
      have h1' : YoungTableau.relabel τ t (mkCell μ i.val c i.isLt) = τ xi := by
        rw [YoungTableau.relabel_apply]
      have h2' : YoungTableau.relabel τ t (mkCell μ 0 (c + 1) h1) = τ x₀ := by
        rw [YoungTableau.relabel_apply]
      rw [h1', h2', hτ_i, hτ_0, YoungTableau.relabel_relabel,
        YoungTableau.relabel_relabel, hperm_eq]
    rw [hrel, columnTabloid_relabel_of_mem_colSubgroup R hγ_col, hsign_γ]
  have hmem : YoungTableau.fultonGarnir R (YoungTableau.relabel τ t) c 1 h1 ∈
      garnirMinColSubmodule R μ c := by
    rw [garnirMinColSubmodule_def]
    exact Submodule.subset_span ⟨YoungTableau.relabel τ t, h1, rfl⟩
  rw [hfg] at hmem
  have hsmul := Submodule.smul_mem (garnirMinColSubmodule R μ c)
    ((Equiv.Perm.sign τ : ℤ) : R) hmem
  rwa [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul] at hsmul

private theorem singleRowExchange_mem_exchangeSum_step (R : Type*) [CommRing R]
    {μ : YoungDiagram} (t : YoungTableau μ) (c m : ℕ) (hm1 : m + 1 ≤ μ.colLen (c + 1)) :
    let hm : m ≤ μ.colLen (c + 1) := Nat.le_of_succ_le hm1
    let a : Fin (μ.colLen (c + 1)) := ⟨m, hm1⟩
    ∑ J : {J : Finset (Fin (μ.colLen c)) // J.card = m},
        singleRowExchangeSum R (YoungTableau.colExchange t c m hm J.val J.property) c a =
      (∑ q : Fin m, exchangeSum R
        (YoungTableau.relabel
          (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
            (t (mkCell μ m (c + 1) hm1))) t) c m hm) +
      ((m + 1 : ℕ) : R) • exchangeSum R t c (m + 1) hm1 := by
  intro hm a
  let F := {J : Finset (Fin (μ.colLen c)) // J.card = m}
  let term : F → Fin (μ.colLen c) → columnTabloidSpace R μ := fun J i ↦
    let sJ := YoungTableau.colExchange t c m hm J.val J.property
    columnTabloid R (YoungTableau.relabel
      (Equiv.swap (sJ (mkCell μ i.val c i.isLt)) (sJ (mkCell μ a.val (c + 1) a.isLt))) sJ)
  have hsplit : ∑ J : F, singleRowExchangeSum R
      (YoungTableau.colExchange t c m hm J.val J.property) c a =
      (∑ J : F, ∑ i ∈ Finset.univ.filter (· ∈ J.val), term J i) +
      (∑ J : F, ∑ i ∈ Finset.univ.filter (· ∉ J.val), term J i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [singleRowExchangeSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J.val)]
  rw [hsplit]
  congr 1
  · have hinner : ∀ J : F, ∑ i ∈ Finset.univ.filter (· ∈ J.val), term J i =
        ∑ q : Fin m, columnTabloid R (YoungTableau.colExchange
          (YoungTableau.relabel
            (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
              (t (mkCell μ m (c + 1) hm1))) t)
          c m hm J.val J.property) := by
      intro J
      refine Finset.sum_bij (fun (i : Fin (μ.colLen c)) hi ↦
          (J.val.orderIsoOfFin J.property).symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ Subtype.ext_iff.mp
            ((J.val.orderIsoOfFin J.property).symm.injective h))
        (fun q _ ↦ ⟨J.val.orderEmbOfFin J.property q,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.orderEmbOfFin_mem J.val J.property q⟩, by
          have hsub : (⟨J.val.orderEmbOfFin J.property q, Finset.orderEmbOfFin_mem J.val
              J.property q⟩ : ↥J.val) =
              J.val.orderIsoOfFin J.property q := Subtype.ext rfl
          rw [hsub, OrderIso.symm_apply_apply]⟩)
        (fun i hi ↦ ?_)
      have hiJ : i ∈ J.val := (Finset.mem_filter.mp hi).2
      set q := (J.val.orderIsoOfFin J.property).symm ⟨i, hiJ⟩
      refine congrArg (columnTabloid R) (Equiv.ext fun x ↦ ?_)
      simp only [YoungTableau.relabel_apply, YoungTableau.colExchange_apply]
      have hp_i : colExchangeCellPerm μ c m hm J.val J.property (mkCell μ i.val c i.isLt) =
          mkCell μ q.val (c + 1) (q.isLt.trans_le hm) :=
        colExchangeCellPerm_apply_mem μ c m hm J.val J.property i hiJ
      have hp_a : colExchangeCellPerm μ c m hm J.val J.property (mkCell μ a.val (c + 1) a.isLt) =
          mkCell μ a.val (c + 1) a.isLt :=
        colExchangeCellPerm_apply_other μ c m hm J.val J.property
          (mkCell μ a.val (c +
              1) a.isLt) (fun hc _ ↦ absurd hc (Nat.succ_ne_self c)) (fun _ ↦ le_rfl)
      rw [hp_i, hp_a]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    rfl
  · let G := {I : Finset (Fin (μ.colLen c)) // I.card = m + 1}
    have hpair : ∑ J : F, ∑ i ∈ Finset.univ.filter (· ∉ J.val), term J i =
        ∑ p ∈ (Finset.univ : Finset (F × Fin (μ.colLen c))).filter (fun p ↦ p.2 ∉ p.1.val),
          term p.1 p.2 := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hpair, exchangeSum, Finset.smul_sum]
    have hfib : ∑ p ∈ (Finset.univ : Finset (F × Fin (μ.colLen c))).filter (fun p ↦ p.2 ∉ p.1.val),
          term p.1 p.2 =
        ∑ I : G, ∑ p ∈ ((Finset.univ : Finset (F × Fin (μ.colLen c))).filter
            (fun p ↦ p.2 ∉ p.1.val)).filter (fun p ↦ insert p.2 p.1.val = I.val), term p.1 p.2 := by
      have hopt := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (F × Fin (μ.colLen c))).filter (fun p ↦ p.2 ∉ p.1.val))
        (t := (Finset.univ : Finset G).image some)
        (g := fun p : F × Fin (μ.colLen c) ↦
          if h : p.2 ∈ p.1.val then none
          else some (⟨insert p.2 p.1.val, by rw [Finset.card_insert_of_notMem h, p.1.property]⟩ :
              G))
        (fun p hp ↦ by
          have hnot : p.2 ∉ p.1.val := (Finset.mem_filter.mp hp).2
          rw [dite_eq_right (fun h ↦ absurd h hnot)]
          exact Finset.mem_image_of_mem some (Finset.mem_univ _))
        (fun p ↦ term p.1 p.2)
      rw [← hopt, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnot, hopt_eq⟩
        rw [dite_eq_right (fun h ↦ absurd h hnot), Option.some.injEq, Subtype.ext_iff] at hopt_eq
        exact ⟨hnot, hopt_eq⟩
      · rintro ⟨hnot, hIns⟩
        rw [dite_eq_right (fun h ↦ absurd h hnot), Option.some.injEq]
        exact ⟨hnot, Subtype.ext hIns⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    let fib := ((Finset.univ : Finset (F × Fin (μ.colLen c))).filter
      (fun p ↦ p.2 ∉ p.1.val)).filter (fun p ↦ insert p.2 p.1.val = I.val)
    have hfib_card : fib.card = m + 1 := by
      rw [← I.property]
      refine Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by
          obtain ⟨_, hIns⟩ := Finset.mem_filter.mp hp
          rw [← hIns]; exact Finset.mem_insert_self p.2 p.1.val)
        (fun p₁ hp₁ p₂ hp₂ h2 ↦ by
          obtain ⟨hp₁', hIns₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂', hIns₂⟩ := Finset.mem_filter.mp hp₂
          have hnot₁ : p₁.2 ∉ p₁.1.val := (Finset.mem_filter.mp hp₁').2
          have hnot₂ : p₂.2 ∉ p₂.1.val := (Finset.mem_filter.mp hp₂').2
          have hJeq : p₁.1 = p₂.1 := Subtype.ext <| by
            rw [← Finset.erase_insert hnot₁, hIns₁, ← hIns₂, h2, Finset.erase_insert hnot₂]
          exact Prod.ext hJeq h2)
        (fun i hi ↦ ⟨(⟨I.val.erase i, by rw [Finset.card_erase_of_mem hi, I.property]; omega⟩, i),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.notMem_erase i I.val⟩,
            Finset.insert_erase hi⟩, rfl⟩)
    have hterm_eq : ∀ p ∈ fib,
        term p.1 p.2 =
            columnTabloid R (YoungTableau.colExchange t c (m + 1) hm1 I.val I.property) := by
      intro ⟨J, i⟩ hp
      obtain ⟨hp', hIns⟩ := Finset.mem_filter.mp hp
      have hiJ : i ∉ J.val := (Finset.mem_filter.mp hp').2
      set pJ := colExchangeCellPerm μ c m hm J.val J.property
      set pI := colExchangeCellPerm μ c (m + 1) hm1 I.val I.property
      set pU : Equiv.Perm ↥μ.cells :=
        Equiv.swap (mkCell μ i.val c i.isLt) (mkCell μ a.val (c + 1) a.isLt) * pJ
      set q : Equiv.Perm ↥μ.cells := pI * pU
      set v := YoungTableau.colExchange t c (m + 1) hm1 I.val I.property
      set u := YoungTableau.relabel
        (Equiv.swap (YoungTableau.colExchange t c m hm J.val J.property (mkCell μ i.val c i.isLt))
          (YoungTableau.colExchange t c m hm J.val J.property (mkCell μ a.val (c + 1) a.isLt)))
        (YoungTableau.colExchange t c m hm J.val J.property)
      set β := v.permCongr q
      have hrel_vu : YoungTableau.relabel β v = u := Equiv.ext fun z ↦ by
        rw [YoungTableau.relabel_apply]
        have hpI2 : pI (pI (pU z)) = pU z :=
          congrFun (congrArg DFunLike.coe (colExchangeCellPerm_sq μ c (m +
              1) hm1 I.val I.property)) _
        have hvq : β (v z) = v (q z) := by simp [β]
        rw [hvq]
        have hvq_eq : v (q z) = t (pI (pI (pU z))) := by
          simp only [v, pI, YoungTableau.colExchange_apply]
          rfl
        have hpJ_c1 : pJ (mkCell μ i.val c i.isLt) = mkCell μ i.val c i.isLt :=
          colExchangeCellPerm_apply_other μ c m hm J.val J.property (mkCell μ i.val c i.isLt)
            (fun _ _ ↦ hiJ) (fun h ↦ absurd h (by simp [mkCell]))
        have hpJ_c2 : pJ (mkCell μ a.val (c + 1) a.isLt) = mkCell μ a.val (c + 1) a.isLt :=
          colExchangeCellPerm_apply_other μ c m hm J.val J.property (mkCell μ a.val (c + 1) a.isLt)
            (fun h _ ↦ absurd h (by simp [mkCell])) (fun _ ↦ le_rfl)
        rw [hvq_eq, hpI2]
        dsimp only [u, pU]
        rw [YoungTableau.relabel_apply, YoungTableau.colExchange_apply,
          YoungTableau.colExchange_apply, YoungTableau.colExchange_apply]
        change t (Equiv.swap (mkCell μ i.val c i.isLt) (mkCell μ a.val (c + 1) a.isLt) (pJ z)) =
          Equiv.swap (t (pJ (mkCell μ i.val c i.isLt))) (t (pJ (mkCell μ a.val (c +
              1) a.isLt))) (t (pJ z))
        rw [hpJ_c1, hpJ_c2]
        rcases eq_or_ne (pJ z) (mkCell μ i.val c i.isLt) with h1 | h1
        · simp [h1]
        · rcases eq_or_ne (pJ z) (mkCell μ a.val (c + 1) a.isLt) with h2 | h2
          · simp [h2]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (t.injective.ne h1) (t.injective.ne h2)]
      have hcol_q : ∀ z : ↥μ.cells, (q z : ℕ × ℕ).2 = (z : ℕ × ℕ).2 := by
        intro z
        change (pI (Equiv.swap (mkCell μ i.val c i.isLt) (mkCell μ a.val (c +
            1) a.isLt) (pJ z)) : ℕ × ℕ).2 =
          (z : ℕ × ℕ).2
        by_cases hcz : (z : ℕ × ℕ).2 = c
        · have hrz : (z : ℕ × ℕ).1 < μ.colLen c :=
            hcz ▸ YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp z.property)
          set rz : Fin (μ.colLen c) := ⟨(z : ℕ × ℕ).1, hrz⟩
          have hz : z = mkCell μ rz.val c rz.isLt := Subtype.ext (Prod.ext rfl hcz)
          by_cases hrJ : rz ∈ J.val
          · have hpJz : pJ z =
              mkCell μ (((J.val.orderIsoOfFin J.property).symm ⟨rz, hrJ⟩) : ℕ) (c + 1)
                (((J.val.orderIsoOfFin J.property).symm ⟨rz, hrJ⟩).isLt.trans_le hm) :=
              hz ▸ colExchangeCellPerm_apply_mem μ c m hm J.val J.property rz hrJ
            have hne1 : pJ z ≠ mkCell μ i.val c i.isLt := fun h ↦ by
              have hcol_eq := congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) (hpJz.symm.trans h)
              simp [mkCell] at hcol_eq
            have hne2 : pJ z ≠ mkCell μ a.val (c + 1) a.isLt := fun h ↦ by
              have hrow_eq := congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) (hpJz.symm.trans h)
              simp only [mkCell, a] at hrow_eq
              exact Nat.ne_of_lt (((J.val.orderIsoOfFin J.property).symm ⟨rz, hrJ⟩).isLt) hrow_eq
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hpJz]
            simp only [pI, mkCell, colExchangeCellPerm_apply_col_succ μ c (m +
                1) hm1 I.val I.property
                ⟨((J.val.orderIsoOfFin J.property).symm ⟨rz, hrJ⟩).val,
                  Nat.lt_succ_of_lt ((J.val.orderIsoOfFin J.property).symm ⟨rz, hrJ⟩).isLt⟩, hcz]
          · have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c m hm J.val J.property z
              (fun _ _ ↦ hrJ)
              (fun h1' ↦ absurd (hcz.symm.trans h1') (Nat.ne_of_lt (Nat.lt_succ_self c)))
            rw [hpJz]
            by_cases hri : rz = i
            · subst hri
              rw [← hz, Equiv.swap_apply_left]
              simp only [pI, mkCell, a, colExchangeCellPerm_apply_col_succ μ c (m +
                  1) hm1 I.val I.property
                ⟨m, Nat.lt_succ_self m⟩, hcz]
            · have hrI : rz ∉ I.val := by
                rw [← hIns, Finset.mem_insert]; exact not_or.mpr ⟨hri, hrJ⟩
              have hne1 : z ≠ mkCell μ i.val c i.isLt := fun h ↦
                hri (Fin.ext (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) (hz.symm.trans h)))
              have hne2 : z ≠ mkCell μ a.val (c + 1) a.isLt := fun h ↦
                Nat.ne_of_lt (Nat.lt_succ_self c)
                  (hcz.symm.trans (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) h))
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simp only [pI, colExchangeCellPerm_apply_other μ c (m + 1) hm1 I.val I.property z
                  (fun _ _ ↦ hrI)
                  (fun h1' ↦ absurd (hcz.symm.trans h1') (Nat.ne_of_lt (Nat.lt_succ_self c)))]
        · by_cases hcz1 : (z : ℕ × ℕ).2 = c + 1
          · by_cases hrm1 : (z : ℕ × ℕ).1 < m + 1
            · by_cases hrm : (z : ℕ × ℕ).1 < m
              · set j' : Fin m := ⟨(z : ℕ × ℕ).1, hrm⟩
                have hz' : z = mkCell μ j'.val (c + 1) (j'.isLt.trans_le hm) :=
                  Subtype.ext (Prod.ext rfl hcz1)
                have hpJz : pJ z = mkCell μ (J.val.orderEmbOfFin J.property j').val c
                    (J.val.orderEmbOfFin J.property j').isLt :=
                  hz' ▸ colExchangeCellPerm_apply_col_succ μ c m hm J.val J.property j'
                set r' := J.val.orderEmbOfFin J.property j'
                have hr'I : r' ∈ I.val :=
                  hIns ▸ Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem J.val J.property j')
                have hne1 : pJ z ≠ mkCell μ i.val c i.isLt := fun h ↦ by
                  have hrow_eq := congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) (hpJz.symm.trans h)
                  simp only [mkCell] at hrow_eq
                  exact hiJ (Fin.ext hrow_eq ▸ Finset.orderEmbOfFin_mem J.val J.property j')
                have hne2 : pJ z ≠ mkCell μ a.val (c + 1) a.isLt := fun h ↦ by
                  have hcol_eq := congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) (hpJz.symm.trans h)
                  simp [mkCell] at hcol_eq
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hpJz]
                simp only [pI, mkCell,
                  colExchangeCellPerm_apply_mem μ c (m + 1) hm1 I.val I.property r' hr'I, hcz1]
              · have hreq : (z : ℕ × ℕ).1 = m := by omega
                have hza : z = mkCell μ a.val (c + 1) a.isLt := Subtype.ext (Prod.ext hreq hcz1)
                have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c m hm J.val J.property z
                  (fun hc _ ↦ absurd hc hcz) (fun _ ↦ not_lt.mp hrm)
                have hiI : i ∈ I.val := hIns ▸ Finset.mem_insert_self i J.val
                rw [hpJz, hza, Equiv.swap_apply_right]
                simp only [pI, mkCell, colExchangeCellPerm_apply_mem μ c (m +
                    1) hm1 I.val I.property i hiI]
            · have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c m hm J.val J.property z
                (fun hc _ ↦ absurd hc hcz) (fun _ ↦ by omega)
              have hne1 : z ≠ mkCell μ i.val c i.isLt :=
                fun h ↦ hcz (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) h)
              have hne2 : z ≠ mkCell μ a.val (c + 1) a.isLt := fun h ↦
                hrm1 (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).1) h ▸ Nat.lt_succ_self m)
              rw [hpJz, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simp only [pI, colExchangeCellPerm_apply_other μ c (m + 1) hm1 I.val I.property z
                  (fun hc _ ↦ absurd hc hcz) (fun _ ↦ not_lt.mp hrm1)]
          · have hpJz : pJ z = z := colExchangeCellPerm_apply_other μ c m hm J.val J.property z
              (fun hc _ ↦ absurd hc hcz) (fun hc1 ↦ absurd hc1 hcz1)
            have hne1 : z ≠ mkCell μ i.val c i.isLt :=
              fun h ↦ hcz (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) h)
            have hne2 : z ≠ mkCell μ a.val (c + 1) a.isLt :=
              fun h ↦ hcz1 (congrArg (fun w : ↥μ.cells ↦ (w : ℕ × ℕ).2) h)
            rw [hpJz, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp only [pI, colExchangeCellPerm_apply_other μ c (m + 1) hm1 I.val I.property z
                (fun hc _ ↦ absurd hc hcz) (fun hc1 ↦ absurd hc1 hcz1)]
      have hβ_col : β ∈ YoungTableau.colSubgroup v :=
        YoungTableau.mem_colSubgroup.mpr fun w ↦ by
          rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def]
          change (v.symm (v (q (v.symm w))) : ℕ × ℕ).2 = (v.symm w : ℕ × ℕ).2
          rw [Equiv.symm_apply_apply]
          exact hcol_q (v.symm w)
      have hne_ia : mkCell μ i.val c i.isLt ≠ mkCell μ a.val (c + 1) a.isLt := fun h ↦
        Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
      have hsign_β : Equiv.Perm.sign β = 1 := by
        rw [Equiv.Perm.sign_permCongr, map_mul, map_mul,
          sign_colExchangeCellPerm μ c (m + 1) hm1 I.val I.property,
          Equiv.Perm.sign_swap hne_ia,
          sign_colExchangeCellPerm μ c m hm J.val J.property,
          mul_comm (-1 : ℤˣ) ((-1 : ℤˣ) ^ m), ← pow_succ, ← mul_pow]
        simp
      change columnTabloid R u = columnTabloid R v
      rw [← hrel_vu, columnTabloid_relabel_of_mem_colSubgroup R hβ_col, hsign_β, Units.val_one,
        Int.cast_one, one_smul]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, hfib_card, Nat.cast_smul_eq_nsmul]

private theorem fultonGarnir_mem_garnirMinColSubmodule (k : Type*) [Field k] [CharZero k]
    {μ : YoungDiagram} (c : ℕ) :
    ∀ (r : ℕ) (_ : 1 ≤ r) (hr : r ≤ μ.colLen (c + 1)) (t : YoungTableau μ),
      YoungTableau.fultonGarnir k t c r hr ∈ garnirMinColSubmodule k μ c := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hm1 t
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [garnirMinColSubmodule_def]
      exact Submodule.subset_span ⟨t, hm1, rfl⟩
    · have hm : m ≤ μ.colLen (c + 1) := Nat.le_of_succ_le hm1
      let a : Fin (μ.colLen (c + 1)) := ⟨m, hm1⟩
      let F := {J : Finset (Fin (μ.colLen c)) // J.card = m}
      have hcardF : ((Fintype.card F : ℕ) : k) = ((Nat.choose (μ.colLen c) m : ℕ) : k) := by
        have hfc : Fintype.card F = (Finset.univ.powersetCard m :
            Finset (Finset (Fin (μ.colLen c)))).card := by
          rw [Finset.powersetCard_eq_filter]
          exact Fintype.card_subtype _
        rw [hfc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hsum1 : ∑ J : F,
          (columnTabloid k (YoungTableau.colExchange t c m hm J.val J.property) -
            singleRowExchangeSum k (YoungTableau.colExchange t c m hm J.val J.property) c a) ∈
          garnirMinColSubmodule k μ c :=
        Submodule.sum_mem _ fun J _ ↦
          sub_singleRowExchangeSum_mem_garnirMinColSubmodule k _ c a
      have hsum2 : YoungTableau.fultonGarnir k t c m hm ∈ garnirMinColSubmodule k μ c :=
        ih hm_pos hm t
      have hsum3 : ∑ q : Fin m,
          YoungTableau.fultonGarnir k
            (YoungTableau.relabel
              (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                (t (mkCell μ m (c + 1) hm1))) t) c m hm ∈
          garnirMinColSubmodule k μ c :=
        Submodule.sum_mem _ fun q _ ↦ ih hm_pos hm _
      have hid : ((m + 1 : ℕ) : k) • YoungTableau.fultonGarnir k t c (m + 1) hm1 =
          YoungTableau.fultonGarnir k t c m hm +
          (∑ J : F,
            (columnTabloid k (YoungTableau.colExchange t c m hm J.val J.property) -
              singleRowExchangeSum k (YoungTableau.colExchange t c m hm J.val J.property) c a)) -
          (∑ q : Fin m,
            YoungTableau.fultonGarnir k
              (YoungTableau.relabel
                (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                  (t (mkCell μ m (c + 1) hm1))) t) c m hm) := by
        rw [Finset.sum_sub_distrib, singleRowExchange_mem_exchangeSum_step k t c m hm1]
        have hcol_q : ∀ q : Fin m,
            columnTabloid k (YoungTableau.relabel
              (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                (t (mkCell μ m (c + 1) hm1))) t) =
            - columnTabloid k t := by
          intro q
          have hne : t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)) ≠ t (mkCell μ m (c + 1) hm1) :=
            t.injective.ne fun h ↦
              Nat.ne_of_lt q.isLt (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h)
          exact columnTabloid_relabel_swap_of_colIndex_eq k hne (by simp [mkCell])
        have hfg_sum : ∑ q : Fin m,
            YoungTableau.fultonGarnir k
              (YoungTableau.relabel
                (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                  (t (mkCell μ m (c + 1) hm1))) t) c m hm =
            (- ((m : ℕ) : k)) • columnTabloid k t -
            ∑ q : Fin m, exchangeSum k
              (YoungTableau.relabel
                (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                  (t (mkCell μ m (c + 1) hm1))) t) c m hm := by
          simp_rw [YoungTableau.fultonGarnir_def]
          change ∑ q : Fin m,
              (columnTabloid k (YoungTableau.relabel
                (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                  (t (mkCell μ m (c + 1) hm1))) t) -
                exchangeSum k (YoungTableau.relabel
                  (Equiv.swap (t (mkCell μ q.val (c + 1) (q.isLt.trans_le hm)))
                    (t (mkCell μ m (c + 1) hm1))) t) c m hm) = _
          simp_rw [hcol_q, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, neg_smul]
        rw [YoungTableau.fultonGarnir_def, YoungTableau.fultonGarnir_def]
        change ((m + 1 : ℕ) : k) • (columnTabloid k t - exchangeSum k t c (m + 1) hm1) =
          (columnTabloid k t - exchangeSum k t c m hm) + _ - _
        rw [hfg_sum]
        dsimp only [F, exchangeSum]
        push_cast
        module
      have htot : ((m + 1 : ℕ) : k) • YoungTableau.fultonGarnir k t c (m + 1) hm1 ∈
          garnirMinColSubmodule k μ c := by
        rw [hid]
        exact Submodule.sub_mem _ (Submodule.add_mem _ hsum2 hsum1) hsum3
      have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hsmul := Submodule.smul_mem (garnirMinColSubmodule k μ c) (((m + 1 : ℕ) : k)⁻¹) htot
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

end MinGarnirGeneration

/-- **Minimal Garnir relations generate all Fulton Garnir relations at column `c`**: over any
field `k` of characteristic zero, $G^{\mu,\min}_c = G^\mu_c$. -/
theorem garnirMinColSubmodule_eq_garnirColSubmodule (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) (c : ℕ) :
    garnirMinColSubmodule k μ c = garnirColSubmodule k μ c := by
  refine le_antisymm (garnirMinColSubmodule_le_garnirColSubmodule k μ c) ?_
  rw [garnirColSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, r, hr1, hr, rfl⟩
  exact fultonGarnir_mem_garnirMinColSubmodule k c r hr1 hr t

/-- **Minimal Garnir relations generate all Fulton Garnir relations**: over any field `k` of
characteristic zero, $G^{\mu,\min} = G^\mu$. -/
theorem garnirMinSubmodule_eq_garnirSubmodule (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    garnirMinSubmodule k μ = garnirSubmodule k μ := by
  rw [garnirMinSubmodule_def, garnirSubmodule_def]
  exact iSup_congr fun c ↦ garnirMinColSubmodule_eq_garnirColSubmodule k μ c

/-! ## Garnir-set antisymmetrizers lie in `garnirMinColSubmodule` -/

section AntisymmetrizerGarnir

private theorem antisymmetrizerOn_eq_sum_mul_left (R : Type*) [CommRing R]
    {α : Type*} [DecidableEq α] [Fintype α] {X Y : Finset α} (hXY : X ⊆ Y)
    (L : Finset (Equiv.Perm α))
    (hL_supp : ∀ g ∈ L, ∀ k ∉ Y, g k = k)
    (hL_disj : ∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ → ∃ k ∉ X, (g₁⁻¹ * g₂) k ≠ k)
    (hL_cov : ∀ σ : Equiv.Perm α, (∀ k ∉ Y, σ k = k) →
      ∃ g ∈ L, ∃ h : Equiv.Perm α, (∀ k ∉ X, h k = k) ∧ σ = g * h) :
    antisymmetrizerOn R Y =
      (∑ g ∈ L, ((Equiv.Perm.sign g : ℤ) : R) • MonoidAlgebra.single g 1) *
        antisymmetrizerOn R X := by
  classical
  let HY := fixingSubgroup (Equiv.Perm α) ((Y : Set α)ᶜ)
  let HX := fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ)
  have hmemY : ∀ σ : Equiv.Perm α, σ ∈ HY ↔ ∀ k ∉ Y, σ k = k := fun σ ↦ by
    simp [HY, mem_fixingSubgroup_iff]
  have hmemX : ∀ σ : Equiv.Perm α, σ ∈ HX ↔ ∀ k ∉ X, σ k = k := fun σ ↦ by
    simp [HX, mem_fixingSubgroup_iff]
  rw [antisymmetrizerOn_def, antisymmetrizerOn_def, subgroupCharSum_def, subgroupCharSum_def,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : Equiv.Perm α × HX) (hp : p ∈ L ×ˢ Finset.univ) ↦
      (⟨p.1 * p.2.val, (hmemY _).mpr fun k hk ↦ by
        rw [Equiv.Perm.mul_apply, (hmemX p.2.val).mp p.2.property k fun hkX ↦ hk (hXY hkX),
          hL_supp p.1 (Finset.mem_product.mp hp).1 k hk]⟩ : HY))
    (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ (fun p _ ↦ ?_)
  · intro ⟨g₁, h₁⟩ hp₁ ⟨g₂, h₂⟩ hp₂ heq
    have hmul : g₁ * h₁.val = g₂ * h₂.val := Subtype.ext_iff.mp heq
    have hg1 : g₁ ∈ L := (Finset.mem_product.mp hp₁).1
    have hg2 : g₂ ∈ L := (Finset.mem_product.mp hp₂).1
    have hginv : g₁⁻¹ * g₂ = h₁.val * h₂.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hmul, mul_inv_cancel_right]
    have hg_eq : g₁ = g₂ := by
      by_contra hne
      obtain ⟨k, hkX, hk⟩ := hL_disj g₁ hg1 g₂ hg2 hne
      rw [hginv, Equiv.Perm.mul_apply, (hmemX h₂.val⁻¹).mp (inv_mem h₂.property) k hkX,
        (hmemX h₁.val).mp h₁.property k hkX] at hk
      exact hk rfl
    subst hg_eq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  · intro ⟨σ, hσ⟩ _
    obtain ⟨g, hgL, h, hhX, rfl⟩ := hL_cov σ ((hmemY σ).mp hσ)
    exact ⟨(g, ⟨h, (hmemX h).mpr hhX⟩),
      Finset.mem_product.mpr ⟨hgL, Finset.mem_univ _⟩, Subtype.ext rfl⟩
  · simp

private theorem antisymmetrizerOn_eq_mul_sum_right (R : Type*) [CommRing R]
    {α : Type*} [DecidableEq α] [Fintype α] {X Y : Finset α} (hXY : X ⊆ Y)
    (L : Finset (Equiv.Perm α))
    (hL_supp : ∀ g ∈ L, ∀ k ∉ Y, g k = k)
    (hL_disj : ∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ → ∃ k ∉ X, (g₁ * g₂⁻¹) k ≠ k)
    (hL_cov : ∀ σ : Equiv.Perm α, (∀ k ∉ Y, σ k = k) →
      ∃ g ∈ L, ∃ h : Equiv.Perm α, (∀ k ∉ X, h k = k) ∧ σ = h * g) :
    antisymmetrizerOn R Y =
      antisymmetrizerOn R X *
        (∑ g ∈ L, ((Equiv.Perm.sign g : ℤ) : R) • MonoidAlgebra.single g 1) := by
  classical
  let HY := fixingSubgroup (Equiv.Perm α) ((Y : Set α)ᶜ)
  let HX := fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ)
  have hmemY : ∀ σ : Equiv.Perm α, σ ∈ HY ↔ ∀ k ∉ Y, σ k = k := fun σ ↦ by
    simp [HY, mem_fixingSubgroup_iff]
  have hmemX : ∀ σ : Equiv.Perm α, σ ∈ HX ↔ ∀ k ∉ X, σ k = k := fun σ ↦ by
    simp [HX, mem_fixingSubgroup_iff]
  rw [antisymmetrizerOn_def, antisymmetrizerOn_def, subgroupCharSum_def, subgroupCharSum_def,
    Finset.mul_sum]
  simp_rw [Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : Equiv.Perm α × HX) (hp : p ∈ L ×ˢ Finset.univ) ↦
      (⟨p.2.val * p.1, (hmemY _).mpr fun k hk ↦ by
        rw [Equiv.Perm.mul_apply, hL_supp p.1 (Finset.mem_product.mp hp).1 k hk,
          (hmemX p.2.val).mp p.2.property k fun hkX ↦ hk (hXY hkX)]⟩ : HY))
    (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ (fun p _ ↦ ?_)
  · intro ⟨g₁, h₁⟩ hp₁ ⟨g₂, h₂⟩ hp₂ heq
    have hmul : h₁.val * g₁ = h₂.val * g₂ := Subtype.ext_iff.mp heq
    have hg1 : g₁ ∈ L := (Finset.mem_product.mp hp₁).1
    have hg2 : g₂ ∈ L := (Finset.mem_product.mp hp₂).1
    have hginv : g₁ * g₂⁻¹ = h₁.val⁻¹ * h₂.val := by
      rw [mul_inv_eq_iff_eq_mul]
      calc g₁ = (h₁.val : Equiv.Perm α)⁻¹ * ((h₁.val : Equiv.Perm α) * g₁) :=
            (inv_mul_cancel_left _ _).symm
        _ = (h₁.val : Equiv.Perm α)⁻¹ * ((h₂.val : Equiv.Perm α) * g₂) := by rw [hmul]
        _ = (h₁.val : Equiv.Perm α)⁻¹ * (h₂.val : Equiv.Perm α) * g₂ := (mul_assoc _ _ _).symm
    have hg_eq : g₁ = g₂ := by
      by_contra hne
      obtain ⟨k, hkX, hk⟩ := hL_disj g₁ hg1 g₂ hg2 hne
      rw [hginv, Equiv.Perm.mul_apply, (hmemX h₂.val).mp h₂.property k hkX,
        (hmemX h₁.val⁻¹).mp (inv_mem h₁.property) k hkX] at hk
      exact hk rfl
    subst hg_eq
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel hmul))
  · intro ⟨σ, hσ⟩ _
    obtain ⟨g, hgL, h, hhX, rfl⟩ := hL_cov σ ((hmemY σ).mp hσ)
    exact ⟨(g, ⟨h, (hmemX h).mpr hhX⟩),
      Finset.mem_product.mpr ⟨hgL, Finset.mem_univ _⟩, Subtype.ext rfl⟩
  · simp

private theorem antisymmetrizerOn_insert_eq_left (R : Type*) [CommRing R]
    {α : Type*} [DecidableEq α] [Fintype α] {X : Finset α} {y : α} (hy : y ∉ X) :
    antisymmetrizerOn R (insert y X) =
      (1 - ∑ x ∈ X, MonoidAlgebra.single (Equiv.swap y x) (1 : R)) * antisymmetrizerOn R X := by
  classical
  let L : Finset (Equiv.Perm α) := insert 1 (X.image fun x ↦ Equiv.swap y x)
  have hL_sum : (∑ g ∈ L, ((Equiv.Perm.sign g : ℤ) : R) • MonoidAlgebra.single g 1) =
      1 - ∑ x ∈ X, MonoidAlgebra.single (Equiv.swap y x) (1 : R) := by
    have h1not : (1 : Equiv.Perm α) ∉ X.image fun x ↦ Equiv.swap y x := by
      rw [Finset.mem_image]
      rintro ⟨x, hx, h⟩
      have hyx := Equiv.Perm.ext_iff.mp h y
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hyx
      exact hy (hyx ▸ hx)
    have hinj : Set.InjOn (fun x : α ↦ Equiv.swap y x) ↑X := fun x₁ _ x₂ _ h ↦ by
      have hyx := Equiv.Perm.ext_iff.mp h y
      simpa only [Equiv.swap_apply_left] using hyx
    rw [Finset.sum_insert h1not, Finset.sum_image hinj]
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, ← MonoidAlgebra.one_def]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
    rw [Equiv.Perm.sign_swap hyx, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul]
  rw [← hL_sum]
  refine antisymmetrizerOn_eq_sum_mul_left R (Finset.subset_insert y X) L ?_ ?_ ?_
  · intro g hg k hk
    rw [Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨x, hx, rfl⟩
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ Finset.mem_insert_self y X))
        (fun h ↦ hk (h ▸ Finset.mem_insert_of_mem hx))
  · intro g₁ hg₁ g₂ hg₂ hne
    refine ⟨y, hy, ?_⟩
    rw [Finset.mem_insert, Finset.mem_image] at hg₁ hg₂
    rcases hg₁ with rfl | ⟨x₁, hx₁, rfl⟩ <;> rcases hg₂ with rfl | ⟨x₂, hx₂, rfl⟩
    · exact absurd rfl hne
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, inv_one, Equiv.Perm.one_apply,
        Equiv.swap_apply_left, ne_eq]
      exact fun h ↦ hy (h ▸ hx₂)
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv, Equiv.Perm.one_apply,
        Equiv.swap_apply_left, ne_eq]
      exact fun h ↦ hy (h ▸ hx₁)
    · have hx12 : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
      have hy2 : y ≠ x₂ := fun h ↦ hy (h ▸ hx₂)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hy2.symm hx12.symm, ne_eq]
      exact hy2.symm
  · intro σ hσ
    have hσy : σ y ∈ insert y X := by
      by_contra hnot
      have hfix := σ.injective (hσ (σ y) hnot)
      rw [hfix] at hnot
      exact hnot (Finset.mem_insert_self y X)
    rw [Finset.mem_insert] at hσy
    rcases hσy with hfix | hx
    · exact ⟨1, Finset.mem_insert_self _ _, σ, fun k hk ↦ by
        rcases eq_or_ne k y with rfl | hky
        · exact hfix
        · exact hσ k (by simp [hk, hky]), (one_mul σ).symm⟩
    · refine ⟨Equiv.swap y (σ y),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx),
        Equiv.swap y (σ y) * σ, ?_, by simp [← mul_assoc]⟩
      intro k hk
      rcases eq_or_ne k y with rfl | hky
      · simp
      · have hkY : k ∉ insert y X := by simp [hk, hky]
        have hkσy : k ≠ σ y := fun h ↦ hk (h ▸ hx)
        rw [Equiv.Perm.mul_apply, hσ k hkY, Equiv.swap_apply_of_ne_of_ne hky hkσy]

private theorem antisymmetrizerOn_insert_eq_right (R : Type*) [CommRing R]
    {α : Type*} [DecidableEq α] [Fintype α] {X : Finset α} {y : α} (hy : y ∉ X) :
    antisymmetrizerOn R (insert y X) =
      antisymmetrizerOn R X * (1 - ∑ x ∈ X, MonoidAlgebra.single (Equiv.swap y x) (1 : R)) := by
  classical
  let L : Finset (Equiv.Perm α) := insert 1 (X.image fun x ↦ Equiv.swap y x)
  have hL_sum : (∑ g ∈ L, ((Equiv.Perm.sign g : ℤ) : R) • MonoidAlgebra.single g 1) =
      1 - ∑ x ∈ X, MonoidAlgebra.single (Equiv.swap y x) (1 : R) := by
    have h1not : (1 : Equiv.Perm α) ∉ X.image fun x ↦ Equiv.swap y x := by
      rw [Finset.mem_image]
      rintro ⟨x, hx, h⟩
      have hyx := Equiv.Perm.ext_iff.mp h y
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hyx
      exact hy (hyx ▸ hx)
    have hinj : Set.InjOn (fun x : α ↦ Equiv.swap y x) ↑X := fun x₁ _ x₂ _ h ↦ by
      have hyx := Equiv.Perm.ext_iff.mp h y
      simpa only [Equiv.swap_apply_left] using hyx
    rw [Finset.sum_insert h1not, Finset.sum_image hinj]
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, ← MonoidAlgebra.one_def]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
    rw [Equiv.Perm.sign_swap hyx, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul]
  rw [← hL_sum]
  refine antisymmetrizerOn_eq_mul_sum_right R (Finset.subset_insert y X) L ?_ ?_ ?_
  · intro g hg k hk
    rw [Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨x, hx, rfl⟩
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ Finset.mem_insert_self y X))
        (fun h ↦ hk (h ▸ Finset.mem_insert_of_mem hx))
  · intro g₁ hg₁ g₂ hg₂ hne
    refine ⟨y, hy, ?_⟩
    rw [Finset.mem_insert, Finset.mem_image] at hg₁ hg₂
    rcases hg₁ with rfl | ⟨x₁, hx₁, rfl⟩ <;> rcases hg₂ with rfl | ⟨x₂, hx₂, rfl⟩
    · exact absurd rfl hne
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv, Equiv.Perm.one_apply,
        Equiv.swap_apply_left, ne_eq]
      exact fun h ↦ hy (h ▸ hx₂)
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, inv_one, Equiv.Perm.one_apply,
        Equiv.swap_apply_left, ne_eq]
      exact fun h ↦ hy (h ▸ hx₁)
    · have hx12 : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
      have hy2 : y ≠ x₂ := fun h ↦ hy (h ▸ hx₂)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hy2.symm hx12.symm, ne_eq]
      exact hy2.symm
  · intro σ hσ
    have hσinv : ∀ k ∉ insert y X, σ⁻¹ k = k := fun k hk ↦
      σ.injective (by simp [hσ k hk])
    have hσy : σ⁻¹ y ∈ insert y X := by
      by_contra hnot
      have hfix := σ⁻¹.injective (hσinv (σ⁻¹ y) hnot)
      rw [hfix] at hnot
      exact hnot (Finset.mem_insert_self y X)
    rw [Finset.mem_insert] at hσy
    rcases hσy with hfix | hx
    · exact ⟨1, Finset.mem_insert_self _ _, σ, fun k hk ↦ by
        rcases eq_or_ne k y with rfl | hky
        · exact (congrArg σ hfix).symm.trans (Equiv.apply_symm_apply σ k)
        · exact hσ k (by simp [hk, hky]), (mul_one σ).symm⟩
    · refine ⟨Equiv.swap y (σ⁻¹ y),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx),
        σ * Equiv.swap y (σ⁻¹ y), ?_, by simp [mul_assoc]⟩
      intro k hk
      rcases eq_or_ne k y with rfl | hky
      · simp
      · have hkY : k ∉ insert y X := by simp [hk, hky]
        have hkσy : k ≠ σ⁻¹ y := fun h ↦ hk (h ▸ hx)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hky hkσy, hσ k hkY]

private def garnirSetRight {μ : YoungDiagram} (t : YoungTableau μ) (i c : ℕ) :
    Finset (Fin μ.card) :=
  {k | YoungTableau.colIndex t k = c + 1 ∧ YoungTableau.rowIndex t k ≤ i}

private theorem garnirSet_eq_union {μ : YoungDiagram} (t : YoungTableau μ) (i c : ℕ) :
    YoungTableau.garnirSet t i c = YoungTableau.garnirSetLeft t i c ∪ garnirSetRight t i c := by
  ext k
  simp [YoungTableau.mem_garnirSet, YoungTableau.mem_garnirSetLeft, garnirSetRight]

private theorem disjoint_garnirSetLeft_garnirSetRight {μ : YoungDiagram} (t : YoungTableau μ)
    (i c : ℕ) : Disjoint (YoungTableau.garnirSetLeft t i c) (garnirSetRight t i c) := by
  rw [Finset.disjoint_left]
  intro k hL hR
  simp only [YoungTableau.mem_garnirSetLeft, garnirSetRight, Finset.mem_filter] at hL hR
  omega

private def garnirLeftEquiv {μ : YoungDiagram} (t : YoungTableau μ) (i c : ℕ) :
    Fin (μ.colLen c - i) ≃ ↥(YoungTableau.garnirSetLeft t i c) where
  toFun d := ⟨t (mkCell μ (i + d.val) c (by omega)),
    YoungTableau.mem_garnirSetLeft.mpr ⟨by simp [mkCell], by simp [mkCell]⟩⟩
  invFun k := ⟨YoungTableau.rowIndex t k.val - i, by
    have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem t k.val)
    have hL := YoungTableau.mem_garnirSetLeft.mp k.property
    rw [hL.1] at hm
    have hge := hL.2
    omega⟩
  left_inv d := Fin.ext (by simp [mkCell])
  right_inv k := Subtype.ext <| by
    have hk := YoungTableau.mem_garnirSetLeft.mp k.property
    have hrow : i + (YoungTableau.rowIndex t k.val - i) = (t.symm k.val : ℕ × ℕ).1 := by
      have hri : YoungTableau.rowIndex t k.val = (t.symm k.val : ℕ × ℕ).1 :=
        YoungTableau.rowIndex_def t k.val
      have hge := hk.2
      omega
    have hcol : c = (t.symm k.val : ℕ × ℕ).2 :=
      ((YoungTableau.colIndex_def t k.val).symm.trans hk.1).symm
    have hcell : mkCell μ (i + (YoungTableau.rowIndex t k.val - i)) c (by
        have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem t k.val)
        rw [hk.1] at hm
        omega) = t.symm k.val := Subtype.ext (Prod.ext hrow hcol)
    simp [hcell]

private theorem card_garnirSetLeft {μ : YoungDiagram} (t : YoungTableau μ) (i c : ℕ) :
    (YoungTableau.garnirSetLeft t i c).card = μ.colLen c - i := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (garnirLeftEquiv t i c), Fintype.card_fin]

private def garnirRightEquiv {μ : YoungDiagram} (t : YoungTableau μ) {i c : ℕ}
    (h : (i, c + 1) ∈ μ) :
    Fin (i + 1) ≃ ↥(garnirSetRight t i c) where
  toFun r :=
    ⟨t (mkCell μ r.val (c + 1) (Nat.lt_of_lt_of_le r.isLt (YoungDiagram.mem_iff_lt_colLen.mp h))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkCell], by
        simpa [mkCell] using Nat.lt_succ_iff.mp r.isLt⟩⟩
  invFun k := ⟨YoungTableau.rowIndex t k.val,
    Nat.lt_succ_of_le (Finset.mem_filter.mp k.property).2.2⟩
  left_inv r := Fin.ext (by simp [mkCell])
  right_inv k := Subtype.ext <| by
    have hk := (Finset.mem_filter.mp k.property).2
    have hrow : YoungTableau.rowIndex t k.val = (t.symm k.val : ℕ × ℕ).1 :=
      YoungTableau.rowIndex_def t k.val
    have hcol : c + 1 = (t.symm k.val : ℕ × ℕ).2 :=
      ((YoungTableau.colIndex_def t k.val).symm.trans hk.1).symm
    have hcell : mkCell μ (YoungTableau.rowIndex t k.val) (c + 1)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hk.2) (YoungDiagram.mem_iff_lt_colLen.mp h)) =
        t.symm k.val :=
      Subtype.ext (Prod.ext hrow hcol)
    simp [hcell]

private theorem card_garnirSetRight {μ : YoungDiagram} (t : YoungTableau μ) {i c : ℕ}
    (h : (i, c + 1) ∈ μ) :
    (garnirSetRight t i c).card = i + 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (garnirRightEquiv t h), Fintype.card_fin]

private def colLabelsFinset {μ : YoungDiagram} (t : YoungTableau μ) (c : ℕ) :
    Finset (Fin μ.card) :=
  Finset.univ.filter fun k ↦ YoungTableau.colIndex t k = c

private def colLabelsEquiv {μ : YoungDiagram} (t : YoungTableau μ) (c : ℕ) :
    Fin (μ.colLen c) ≃ ↥(colLabelsFinset t c) where
  toFun r := ⟨t (mkCell μ r.val c r.isLt), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp
      [mkCell]⟩⟩
  invFun k := ⟨YoungTableau.rowIndex t k.val, by
    have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem t k.val)
    rwa [(Finset.mem_filter.mp k.property).2] at hm⟩
  left_inv r := Fin.ext (by simp [mkCell])
  right_inv k := Subtype.ext <| by
    have hk := (Finset.mem_filter.mp k.property).2
    have hrow : YoungTableau.rowIndex t k.val = (t.symm k.val : ℕ × ℕ).1 :=
      YoungTableau.rowIndex_def t k.val
    have hcol : c = (t.symm k.val : ℕ × ℕ).2 :=
      ((YoungTableau.colIndex_def t k.val).symm.trans hk).symm
    have hcell : mkCell μ (YoungTableau.rowIndex t k.val) c (by
        have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem t k.val)
        rwa [hk] at hm) = t.symm k.val :=
      Subtype.ext (Prod.ext hrow hcol)
    simp [hcell]

private def permFinsetEquivFixing {α : Type*} [DecidableEq α] (s : Finset α) :
    Equiv.Perm ↥s ≃ fixingSubgroup (Equiv.Perm α) ((s : Set α)ᶜ) where
  toFun σ := ⟨
    { toFun := fun x ↦ if hx : x ∈ s then (σ ⟨x, hx⟩ : α) else x
      invFun := fun x ↦ if hx : x ∈ s then (σ.symm ⟨x, hx⟩ : α) else x
      left_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
      right_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx] },
    (mem_fixingSubgroup_iff _).mpr fun x hx ↦
      dite_eq_right fun hxs ↦ absurd hxs (by simpa using hx)⟩
  invFun σ :=
    { toFun := fun x ↦ ⟨σ.val x.val, by
        by_contra hnot
        have hfix := (mem_fixingSubgroup_iff _).mp (inv_mem σ.property) (σ.val x.val)
            (by simpa using hnot)
        rw [Equiv.Perm.inv_def, Equiv.Perm.smul_def, Equiv.symm_apply_apply] at hfix
        exact hnot (hfix ▸ x.property)⟩
      invFun := fun x ↦ ⟨σ.val⁻¹ x.val, by
        by_contra hnot
        have hfix := (mem_fixingSubgroup_iff _).mp σ.property (σ.val⁻¹ x.val) (by simpa using hnot)
        rw [Equiv.Perm.inv_def, Equiv.Perm.smul_def, Equiv.apply_symm_apply] at hfix
        exact hnot (hfix ▸ x.property)⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply σ.val x.val)
      right_inv := fun x ↦ Subtype.ext (Equiv.apply_symm_apply σ.val x.val) }
  left_inv σ := Equiv.ext fun x ↦ Subtype.ext (by simp)
  right_inv σ := Subtype.ext <| Equiv.ext fun x ↦ by
    change (if hx : x ∈ s then _ else x) = σ.val x
    split_ifs with hx
    · rfl
    · exact ((mem_fixingSubgroup_iff _).mp σ.property x (by simpa using hx)).symm

private theorem garnirSet_zero_eq_insert {μ : YoungDiagram} (t : YoungTableau μ) {c : ℕ}
    (h0 : (0, c + 1) ∈ μ) :
    YoungTableau.garnirSet t 0 c =
      insert (t (mkCell μ 0 (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h0)))
        (colLabelsFinset t c) := by
  ext k
  simp only [YoungTableau.mem_garnirSet, Finset.mem_insert, colLabelsFinset, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.zero_le, and_true, Nat.le_zero]
  constructor
  · rintro (hc | ⟨hc1, hr0⟩)
    · exact Or.inr hc
    · left
      have hrow : (0 : ℕ) = (t.symm k : ℕ × ℕ).1 :=
        ((YoungTableau.rowIndex_def t k).symm.trans hr0).symm
      have hcol : c + 1 = (t.symm k : ℕ × ℕ).2 :=
        ((YoungTableau.colIndex_def t k).symm.trans hc1).symm
      have hcell : mkCell μ 0 (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h0) = t.symm k :=
        Subtype.ext (Prod.ext hrow hcol)
      exact ((congrArg t hcell).trans (t.apply_symm_apply k)).symm
  · rintro (rfl | hc)
    · exact Or.inr ⟨by simp [mkCell], by simp [mkCell]⟩
    · exact Or.inl hc

private theorem garnirSet_succ_insert_eq {μ : YoungDiagram} (t : YoungTableau μ) {i c : ℕ}
    (hi1 : (i + 1, c + 1) ∈ μ) :
    have hic : (i, c) ∈ μ := μ.up_left_mem (Nat.le_succ i) (Nat.le_succ c) hi1
    insert (t (mkCell μ (i + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp hi1)))
        (YoungTableau.garnirSet t i c) =
      insert (t (mkCell μ i c (YoungDiagram.mem_iff_lt_colLen.mp hic)))
        (YoungTableau.garnirSet t (i + 1) c) := by
  intro hic
  ext k
  simp only [Finset.mem_insert, YoungTableau.mem_garnirSet]
  constructor
  · rintro (rfl | ⟨hc, hri⟩ | ⟨hc1, hri⟩)
    · exact Or.inr (Or.inr ⟨by simp [mkCell], by simp [mkCell]⟩)
    · by_cases hreq : YoungTableau.rowIndex t k = i
      · left
        have hrow : i = (t.symm k : ℕ × ℕ).1 :=
          ((YoungTableau.rowIndex_def t k).symm.trans hreq).symm
        have hcol : c = (t.symm k : ℕ × ℕ).2 :=
          ((YoungTableau.colIndex_def t k).symm.trans hc).symm
        have hcell : mkCell μ i c (YoungDiagram.mem_iff_lt_colLen.mp hic) = t.symm k :=
          Subtype.ext (Prod.ext hrow hcol)
        exact ((congrArg t hcell).trans (t.apply_symm_apply k)).symm
      · exact Or.inr (Or.inl ⟨hc, by omega⟩)
    · exact Or.inr (Or.inr ⟨hc1, by omega⟩)
  · rintro (rfl | ⟨hc, hri1⟩ | ⟨hc1, hri1⟩)
    · exact Or.inr (Or.inl ⟨by simp [mkCell], by simp [mkCell]⟩)
    · exact Or.inr (Or.inl ⟨hc, by omega⟩)
    · by_cases hreq : YoungTableau.rowIndex t k = i + 1
      · left
        have hrow : i + 1 = (t.symm k : ℕ × ℕ).1 :=
          ((YoungTableau.rowIndex_def t k).symm.trans hreq).symm
        have hcol : c + 1 = (t.symm k : ℕ × ℕ).2 :=
          ((YoungTableau.colIndex_def t k).symm.trans hc1).symm
        have hcell : mkCell μ (i + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp hi1) = t.symm k :=
          Subtype.ext (Prod.ext hrow hcol)
        exact ((congrArg t hcell).trans (t.apply_symm_apply k)).symm
      · exact Or.inr (Or.inr ⟨hc1, by omega⟩)

private theorem garnirSet_relabel_swap_eq {μ : YoungDiagram} (t : YoungTableau μ) {i c : ℕ}
    (hi1 : (i + 1, c + 1) ∈ μ) :
    have hic : (i, c) ∈ μ := μ.up_left_mem (Nat.le_succ i) (Nat.le_succ c) hi1
    let x := t (mkCell μ i c (YoungDiagram.mem_iff_lt_colLen.mp hic))
    let y := t (mkCell μ (i + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp hi1))
    YoungTableau.garnirSet (YoungTableau.relabel (Equiv.swap x y) t) i c =
      YoungTableau.garnirSet t (i + 1) c := by
  intro hic x y
  have hxy : x ≠ y := t.injective.ne fun h ↦
    Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h)
  ext k
  simp only [YoungTableau.mem_garnirSet, YoungTableau.colIndex_relabel,
    YoungTableau.rowIndex_relabel, Equiv.swap_inv]
  rcases eq_or_ne k x with rfl | hkx
  · have hrx : YoungTableau.rowIndex t x = i := by simp [x, mkCell]
    have hcx : YoungTableau.colIndex t x = c := by simp [x, mkCell]
    have hry : YoungTableau.rowIndex t y = i + 1 := by simp [y, mkCell]
    have hcy : YoungTableau.colIndex t y = c + 1 := by simp [y, mkCell]
    simp [Equiv.swap_apply_left, hrx, hcx, hry, hcy]
  · rcases eq_or_ne k y with rfl | hky
    · have hrx : YoungTableau.rowIndex t x = i := by simp [x, mkCell]
      have hcx : YoungTableau.colIndex t x = c := by simp [x, mkCell]
      have hry : YoungTableau.rowIndex t y = i + 1 := by simp [y, mkCell]
      have hcy : YoungTableau.colIndex t y = c + 1 := by simp [y, mkCell]
      simp [Equiv.swap_apply_right, hrx, hcx, hry, hcy]
    · rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
      constructor
      · rintro (⟨hc, hri⟩ | ⟨hc1, hri⟩)
        · left
          refine ⟨hc, ?_⟩
          have hne_row : YoungTableau.rowIndex t k ≠ i := fun hr ↦ by
            have hcell : t.symm k = mkCell μ i c (YoungDiagram.mem_iff_lt_colLen.mp hic) :=
              Subtype.ext (Prod.ext
                ((YoungTableau.rowIndex_def t k).symm.trans hr)
                ((YoungTableau.colIndex_def t k).symm.trans hc))
            exact hkx ((t.apply_symm_apply k).symm.trans (congrArg t hcell))
          omega
        · exact Or.inr ⟨hc1, by omega⟩
      · rintro (⟨hc, hri1⟩ | ⟨hc1, hri1⟩)
        · exact Or.inl ⟨hc, by omega⟩
        · right
          refine ⟨hc1, ?_⟩
          have hne_row : YoungTableau.rowIndex t k ≠ i + 1 := fun hr ↦ by
            have hcell : t.symm k =
                mkCell μ (i + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp hi1) :=
              Subtype.ext (Prod.ext
                ((YoungTableau.rowIndex_def t k).symm.trans hr)
                ((YoungTableau.colIndex_def t k).symm.trans hc1))
            exact hky ((t.apply_symm_apply k).symm.trans (congrArg t hcell))
          omega

/-- Base-case identity $A_{X(t, 0, c)} \cdot \bar{t} = l_c! \, g^t_{c, 1}$ in $M_k^\mu$. -/
theorem asAlgebraHom_antisymmetrizerOn_garnirSet_zero_columnTabloid
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ) {c : ℕ}
    (h0 : (0, c + 1) ∈ μ) :
    have hc : 1 ≤ μ.colLen (c + 1) :=
      Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp h0)
    (columnTabloidRep R μ).asAlgebraHom (antisymmetrizerOn R (YoungTableau.garnirSet t 0 c))
        (columnTabloid R t) =
      ((μ.colLen c).factorial : R) • YoungTableau.fultonGarnir R t c 1 hc := by
  classical
  intro hc
  let y := t (mkCell μ 0 (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h0))
  have hy_not : y ∉ colLabelsFinset t c := by simp [y, colLabelsFinset, mkCell]
  rw [garnirSet_zero_eq_insert t h0, antisymmetrizerOn_insert_eq_left R hy_not, map_mul,
    mul_apply_eq_comp]
  have hcol_act : (columnTabloidRep R μ).asAlgebraHom
      (antisymmetrizerOn R (colLabelsFinset t c)) (columnTabloid R t) =
      ((μ.colLen c).factorial : R) • columnTabloid R t := by
    rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply]
    have hterm : ∀ σ : fixingSubgroup (Equiv.Perm (Fin μ.card))
        ((colLabelsFinset t c : Set (Fin μ.card))ᶜ),
        ((Units.coeHom R).comp (signLinearCharacter R (Fin μ.card))) σ •
          columnTabloidRep R μ σ (columnTabloid R t) = columnTabloid R t := by
      intro σ
      have hσ_col : (σ : Equiv.Perm (Fin μ.card)) ∈ YoungTableau.colSubgroup t :=
        YoungTableau.mem_colSubgroup.mpr fun w ↦ by
          by_cases hw : w ∈ colLabelsFinset t c
          · have hσw : (σ : Equiv.Perm (Fin μ.card)) w ∈ colLabelsFinset t c := by
              by_contra hnot
              have hfix := (mem_fixingSubgroup_iff _).mp (inv_mem σ.property)
                ((σ : Equiv.Perm (Fin μ.card)) w) (by simpa using hnot)
              rw [Equiv.Perm.inv_def, Equiv.Perm.smul_def, Equiv.symm_apply_apply] at hfix
              exact hnot (hfix ▸ hw)
            exact ((Finset.mem_filter.mp hσw).2).trans ((Finset.mem_filter.mp hw).2).symm
          · have hfix := (mem_fixingSubgroup_iff _).mp σ.property w (by simpa using hw)
            change (σ : Equiv.Perm (Fin μ.card)) w = w at hfix
            rw [hfix]
      rw [columnTabloidRep_apply_columnTabloid,
        columnTabloid_relabel_of_mem_colSubgroup R hσ_col]
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
        coe_signLinearCharacter_apply, smul_smul, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
    have hcard : Fintype.card (fixingSubgroup (Equiv.Perm (Fin μ.card))
        ((colLabelsFinset t c : Set (Fin μ.card))ᶜ)) = (μ.colLen c).factorial := by
      rw [← Fintype.card_congr (permFinsetEquivFixing (colLabelsFinset t c)), Fintype.card_perm,
        Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_congr (colLabelsEquiv t c),
        Fintype.card_fin]
    rw [hcard]
  rw [hcol_act, map_smul, map_sub, LinearMap.sub_apply, map_one, one_apply_eq_self, map_sum,
    LinearMap.sum_apply]
  have hsum_eq : (∑ x ∈ colLabelsFinset t c,
      (columnTabloidRep R μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap y x) 1)
        (columnTabloid R t)) = singleRowExchangeSum R t c ⟨0, hc⟩ := by
    rw [singleRowExchangeSum, ← Finset.sum_coe_sort (colLabelsFinset t c)]
    refine Fintype.sum_equiv (colLabelsEquiv t c).symm _ _ fun x ↦ ?_
    rw [Representation.asAlgebraHom_single_one, columnTabloidRep_apply_columnTabloid]
    congr 1
    have hx_eq : t (mkCell μ ((colLabelsEquiv t c).symm x).val c
        ((colLabelsEquiv t c).symm x).isLt) =
        x.val :=
      congrArg Subtype.val ((colLabelsEquiv t c).apply_symm_apply x)
    rw [hx_eq, Equiv.swap_comm]
  rw [hsum_eq, singleRowExchangeSum_zero_eq_exchangeSum_one R t c hc]
  dsimp only [exchangeSum]
  rw [← YoungTableau.fultonGarnir_def]

end AntisymmetrizerGarnir

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti SymmetricGroup

private def mkCell' (μ : YoungDiagram) (r c : ℕ) (hr : r < μ.colLen c) : ↥μ.cells :=
  ⟨(r, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩

/-- **Garnir-set antisymmetrizers lie in `garnirMinColSubmodule`**: over any field `k` of
characteristic zero, for every cell `(i, c)` with `(i, c + 1) ∈ μ`, the antisymmetrizer
$A_{X(t, i, c)}$ sends $\bar{t}$ into $G^{\mu,\min}_c$. -/
theorem asAlgebraHom_antisymmetrizerOn_garnirSet_columnTabloid_mem
    (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram} (t : YoungTableau μ)
    {i c : ℕ} (h : (i, c + 1) ∈ μ) :
    (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k (YoungTableau.garnirSet t i c))
        (columnTabloid k t) ∈ garnirMinColSubmodule k μ c := by
  induction i generalizing t with
  | zero =>
    rw [asAlgebraHom_antisymmetrizerOn_garnirSet_zero_columnTabloid k t h,
      garnirMinColSubmodule_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, _, rfl⟩)
  | succ m ih =>
    have hm : (m, c + 1) ∈ μ := μ.up_left_mem (Nat.le_succ m) le_rfl h
    have hmc : (m, c) ∈ μ := μ.up_left_mem (Nat.le_succ m) (Nat.le_succ c) h
    let x := t (mkCell' μ m c (YoungDiagram.mem_iff_lt_colLen.mp hmc))
    let y := t (mkCell' μ (m + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h))
    have hy_not : y ∉ YoungTableau.garnirSet t m c := by
      simp [y, YoungTableau.mem_garnirSet, mkCell']
    have hx_not : x ∉ YoungTableau.garnirSet t (m + 1) c := by
      simp [x, YoungTableau.mem_garnirSet, mkCell']
    have hinv_min : ∀ (g : Equiv.Perm (Fin μ.card)) ⦃v : columnTabloidSpace k μ⦄,
        v ∈ garnirMinColSubmodule k μ c →
          columnTabloidRep k μ g v ∈ garnirMinColSubmodule k μ c := by
      intro g v hv
      rw [garnirMinColSubmodule_def] at hv ⊢
      refine (Submodule.span_le.mpr ?_ : Submodule.span k _ ≤
        (Submodule.span k _).comap (columnTabloidRep k μ g)) hv
      rintro _ ⟨u, hc1, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, columnTabloidRep_fultonGarnir]
      exact Submodule.subset_span ⟨YoungTableau.relabel g u, hc1, rfl⟩
    have hleft_mem : (columnTabloidRep k μ).asAlgebraHom
        (antisymmetrizerOn k (insert y (YoungTableau.garnirSet t m c)))
        (columnTabloid k t) ∈ garnirMinColSubmodule k μ c := by
      rw [antisymmetrizerOn_insert_eq_left k hy_not, map_mul, mul_apply_eq_comp]
      exact Representation.asAlgebraHom_mem_of_forall_mem _ (garnirMinColSubmodule k μ c)
        (fun g _ hv ↦ hinv_min g hv) _ (ih t hm) _
    have hy_eq : y = t (mkCell' μ (m + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h)) := rfl
    rw [hy_eq] at hleft_mem
    have hsucc_eq : insert (t (mkCell' μ (m + 1) (c + 1) (YoungDiagram.mem_iff_lt_colLen.mp h)))
        (YoungTableau.garnirSet t m c) =
        insert (t (mkCell' μ m c (YoungDiagram.mem_iff_lt_colLen.mp hmc)))
        (YoungTableau.garnirSet t (m + 1) c) :=
      garnirSet_succ_insert_eq t h
    rw [hsucc_eq, antisymmetrizerOn_insert_eq_right k hx_not, map_mul,
      mul_apply_eq_comp] at hleft_mem
    set X := YoungTableau.garnirSet t (m + 1) c
    have hright_expand : (columnTabloidRep k μ).asAlgebraHom
        (antisymmetrizerOn k X * (1 - ∑ z ∈ X, MonoidAlgebra.single (Equiv.swap x z) (1 : k)))
        (columnTabloid k t) =
        ((μ.colLen c - m : ℕ) : k) •
          ((columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X) (columnTabloid k t)) -
        ((m + 2 : ℕ) : k) •
          ((columnTabloidRep k μ).asAlgebraHom
            (antisymmetrizerOn k (YoungTableau.garnirSet
              (YoungTableau.relabel (Equiv.swap x y) t) m c))
            (columnTabloid k (YoungTableau.relabel (Equiv.swap x y) t))) := by
      rw [map_mul, mul_apply_eq_comp, map_sub, LinearMap.sub_apply, map_one, one_apply_eq_self,
        map_sum, LinearMap.sum_apply, map_sub, map_sum]
      have hX_split : X = YoungTableau.garnirSetLeft t (m + 1) c ∪
          SymmetricGroup.garnirSetRight t (m + 1) c :=
        SymmetricGroup.garnirSet_eq_union t (m + 1) c
      have hsum_split : (∑ z ∈ X,
          (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
            ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
              (columnTabloid k t))) =
          (∑ z ∈ YoungTableau.garnirSetLeft t (m + 1) c,
            (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
              ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
                (columnTabloid k t))) +
          (∑ z ∈ SymmetricGroup.garnirSetRight t (m + 1) c,
            (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
              ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
                (columnTabloid k t))) := by
        rw [hX_split]
        exact Finset.sum_union (SymmetricGroup.disjoint_garnirSetLeft_garnirSetRight t (m + 1) c)
      rw [hsum_split]
      have hL_sum : (∑ z ∈ YoungTableau.garnirSetLeft t (m + 1) c,
          (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
            ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
              (columnTabloid k t))) =
          - ((μ.colLen c - (m + 1) : ℕ) : k) •
            ((columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X) (columnTabloid k t)) := by
        have htermL : ∀ z ∈ YoungTableau.garnirSetLeft t (m + 1) c,
            (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
              ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
                (columnTabloid k t)) =
            - ((columnTabloidRep k μ).asAlgebraHom
                (antisymmetrizerOn k X) (columnTabloid k t)) := by
          intro z hz
          have hzL := YoungTableau.mem_garnirSetLeft.mp hz
          have hxz : x ≠ z := fun h_eq ↦ by
            have hr : YoungTableau.rowIndex t x = m := by simp [x, mkCell']
            rw [← h_eq] at hzL
            have hzrow := hzL.2
            omega
          have hcol_xz : YoungTableau.colIndex t x = YoungTableau.colIndex t z := by
            simp [x, mkCell', hzL.1]
          rw [Representation.asAlgebraHom_single_one, columnTabloidRep_apply_columnTabloid,
            columnTabloid_relabel_swap_of_colIndex_eq k hxz hcol_xz, map_neg]
        rw [Finset.sum_congr rfl htermL, Finset.sum_const,
          SymmetricGroup.card_garnirSetLeft t (m + 1) c, smul_neg, ← Nat.cast_smul_eq_nsmul k,
          neg_smul]
      set u := YoungTableau.relabel (Equiv.swap x y) t
      have hR_sum : (∑ z ∈ SymmetricGroup.garnirSetRight t (m + 1) c,
          (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
            ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
              (columnTabloid k t))) =
          ((m + 2 : ℕ) : k) •
            ((columnTabloidRep k μ).asAlgebraHom
              (antisymmetrizerOn k (YoungTableau.garnirSet u m c))
              (columnTabloid k u)) := by
        have htermR : ∀ z ∈ SymmetricGroup.garnirSetRight t (m + 1) c,
            (columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
              ((columnTabloidRep k μ).asAlgebraHom (MonoidAlgebra.single (Equiv.swap x z) 1)
                (columnTabloid k t)) =
            (columnTabloidRep k μ).asAlgebraHom
              (antisymmetrizerOn k (YoungTableau.garnirSet u m c))
              (columnTabloid k u) := by
          intro z hz
          have hzR := (Finset.mem_filter.mp hz).2
          rcases eq_or_ne z y with rfl | hzy
          · rw [Representation.asAlgebraHom_single_one, columnTabloidRep_apply_columnTabloid]
            change ((columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X))
                (columnTabloid k u) = _
            congr 3
            exact (SymmetricGroup.garnirSet_relabel_swap_eq t h).symm
          · have hyR : y ∈ SymmetricGroup.garnirSetRight t (m + 1) c :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y, mkCell'], by simp [y, mkCell']⟩
            let γ₁ : Equiv.Perm (Fin μ.card) := Equiv.swap z y
            let γ₂ : Equiv.Perm (Fin μ.card) := Equiv.swap z x
            have hγ₁_supp : ∀ w ∉ X, γ₁ w = w := fun w hw ↦
              Equiv.swap_apply_of_ne_of_ne
                (fun h_eq ↦ hw (by
                  rw [h_eq, hX_split]
                  exact Finset.mem_union_right _ hz))
                (fun h_eq ↦ hw (by
                  rw [h_eq, hX_split]
                  exact Finset.mem_union_right _ hyR))
            have hxy : x ≠ y := fun h_eq ↦
              Nat.ne_of_lt (Nat.lt_succ_self c)
                ((by simp [x, mkCell'] : YoungTableau.colIndex t x = c).symm.trans
                  (h_eq ▸ (by simp [y, mkCell'])))
            have hxz : x ≠ z := fun h_eq ↦
              Nat.ne_of_lt (Nat.lt_succ_self c)
                ((by simp [x, mkCell'] : YoungTableau.colIndex t x = c).symm.trans (h_eq ▸ hzR.1))
            have hγ₂_col : γ₂ ∈ YoungTableau.colSubgroup u := by
              refine YoungTableau.swap_mem_colSubgroup ?_
              have hcol_z : YoungTableau.colIndex u z = c + 1 := by
                rw [YoungTableau.colIndex_relabel, Equiv.swap_inv,
                  Equiv.swap_apply_of_ne_of_ne hxz.symm hzy]
                exact hzR.1
              have hcol_x : YoungTableau.colIndex u x = c + 1 := by
                rw [YoungTableau.colIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left]
                simp [y, mkCell']
              exact hcol_z.trans hcol_x.symm
            have hswap_decomp : Equiv.swap x z = γ₁ * (γ₂ * Equiv.swap x y) := by
              ext w
              simp only [γ₁, γ₂, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
              split_ifs <;> subst_vars <;> simp_all
            have hsign_prod :
                ((Equiv.Perm.sign γ₁ : ℤ) : k) * ((Equiv.Perm.sign γ₂ : ℤ) : k) = 1 := by
              rw [Equiv.Perm.sign_swap hzy, Equiv.Perm.sign_swap hxz.symm]
              norm_num
            rw [Representation.asAlgebraHom_single_one, columnTabloidRep_apply_columnTabloid,
              hswap_decomp, ← YoungTableau.relabel_relabel, ← columnTabloidRep_apply_columnTabloid,
              ← Representation.asAlgebraHom_single_one (columnTabloidRep k μ) γ₁,
              ← mul_apply_eq_comp, ← map_mul, antisymmetrizerOn_mul_single hγ₁_supp,
              map_smul, LinearMap.smul_apply, ← YoungTableau.relabel_relabel]
            change ((Equiv.Perm.sign γ₁ : ℤ) : k) •
                ((columnTabloidRep k μ).asAlgebraHom (antisymmetrizerOn k X)
                  (columnTabloid k (YoungTableau.relabel γ₂ u))) = _
            rw [columnTabloid_relabel_of_mem_colSubgroup k hγ₂_col, map_smul, smul_smul,
              hsign_prod, one_smul]
            congr 3
            exact (SymmetricGroup.garnirSet_relabel_swap_eq t h).symm
        rw [Finset.sum_congr rfl htermR, Finset.sum_const, SymmetricGroup.card_garnirSetRight t h,
          Nat.cast_smul_eq_nsmul]
      rw [hL_sum, hR_sum]
      have hcol_ge : m + 1 ≤ μ.colLen c :=
        (YoungDiagram.mem_iff_lt_colLen.mp h).le.trans (μ.colLen_anti c (c + 1) (Nat.le_succ c))
      have hsub_nat : ((μ.colLen c - m : ℕ) : k) = 1 + ((μ.colLen c - (m + 1) : ℕ) : k) := by
        have : μ.colLen c - m = 1 + (μ.colLen c - (m + 1)) := by omega
        exact_mod_cast this
      rw [hsub_nat, add_smul, one_smul]
      simp only [neg_smul]
      abel
    rw [← mul_apply_eq_comp, ← map_mul, hright_expand] at hleft_mem
    have hu_mem : (columnTabloidRep k μ).asAlgebraHom
        (antisymmetrizerOn k (YoungTableau.garnirSet (YoungTableau.relabel (Equiv.swap x y) t) m c))
        (columnTabloid k (YoungTableau.relabel (Equiv.swap x y) t)) ∈
        garnirMinColSubmodule k μ c :=
      ih (YoungTableau.relabel (Equiv.swap x y) t) hm
    have hsmul_u := Submodule.smul_mem (garnirMinColSubmodule k μ c) ((m + 2 : ℕ) : k) hu_mem
    have hdiff := Submodule.add_mem (garnirMinColSubmodule k μ c) hleft_mem hsmul_u
    rw [sub_add_cancel] at hdiff
    have hpos : 0 < μ.colLen c - m := by
      have hlt : m < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmc
      omega
    have hne : ((μ.colLen c - m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hres := Submodule.smul_mem (garnirMinColSubmodule k μ c)
      (((μ.colLen c - m : ℕ) : k)⁻¹) hdiff
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hres

end TauCeti.YoungTableau
