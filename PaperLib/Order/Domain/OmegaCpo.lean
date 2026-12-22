module

public import PaperLib.Order.Filter.Tukey.CountablyDirected
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Metrizable.Uniformity

/-!
# $\kappa$-Long Posets, $\omega$-CPOs, and Eventual Stabilization

This module develops $\kappa$-long ordered sets (`Order.IsKappaLong`), $\omega$-complete
preorders (`Order.IsOmegaCpo`), their structural closure and order-isomorphism invariance,
exact cofinality characterizations for ordinal initial segments `Set.Iio δ` (including the first
uncountable ordinal `(Cardinal.aleph 1).ord`), monotone and antitone stabilization of real-valued
functions on $\aleph_0$-long preorders, and sequential-continuity stabilization for maps from an
$\aleph_0$-long $\omega$-cpo into a metrizable space.

## Main declarations

- `Order.IsKappaLong`: predicate asserting that every subset $C \subseteq P$ of lifted cardinality
  at most $\kappa$ is bounded above, with `Order.isKappaLong_def`, `Order.isKappaLong_iff`,
  `Order.IsKappaLong.bddAbove`, `Order.isKappaLong_lift_iff`, `Order.IsKappaLong.mono`,
  `Order.IsKappaLong.nonempty`, `Order.IsKappaLong.isDirectedOrder`,
  `Order.isKappaLong_aleph0_iff_isCountablyDirected`, `Order.IsKappaLong.isCountablyDirected`,
  `OrderIso.isKappaLong_iff`, `Pi.isKappaLong`, and `OrderTop.isKappaLong`.
- `Order.IsOmegaCpo`: predicate asserting that every monotone `ℕ`-indexed sequence in a preorder
  admits a least upper bound, with `Order.isOmegaCpo_def`, `Order.isOmegaCpo_iff`,
  `Order.IsOmegaCpo.exists_isLUB_of_monotone`, `OrderIso.isOmegaCpo_iff`, `Pi.isOmegaCpo`,
  `CompleteLattice.isOmegaCpo`, and `Order.isKappaLong_aleph0_of_isDirectedOrder_of_isOmegaCpo`.
- `Order.isKappaLong_Iio_of_lt_cof`, `Order.isKappaLong_Iio_of_lt_orderCof`,
  `Order.isKappaLong_Iio_iff`, `Order.isOmegaCpo_Iio_of_aleph0_lt_cof`, `Order.isOmegaCpo_Iio_succ`,
  `Order.isOmegaCpo_Iio_iff`, `Order.isKappaLong_aleph0_Iio_ord_aleph_one`,
  `Order.isOmegaCpo_Iio_ord_aleph_one`: $\kappa$-longness and $\omega$-completeness on ordinal
  initial segments `Set.Iio δ` and on `(Cardinal.aleph 1).ord`.
- `Order.IsKappaLong.bddAbove_range_of_monotone_real`,
  `Order.IsKappaLong.bddBelow_range_of_antitone_real`,
  `Order.IsKappaLong.exists_forall_eq_of_monotone_real`,
  `Order.IsKappaLong.exists_forall_eq_of_antitone_real`: automatic boundedness and eventual
  stabilization of monotone and antitone real-valued functions on $\aleph_0$-long preorders.
- `Order.exists_forall_eq_of_tendsto_isLUB`: eventual stabilization of sequentially continuous
  maps from an $\aleph_0$-long $\omega$-cpo into a metrizable topological space.
- `Order.isKappaLong_Icc_real`, `Order.isOmegaCpo_Icc_real`,
  `Order.exists_isKappaLong_aleph0_isOmegaCpo_nontrivial`, `Order.not_isKappaLong_aleph0_nat`,
  `Order.not_isOmegaCpo_nat`, `Order.not_isKappaLong_aleph0_Iio_one_real`,
  `Order.not_isOmegaCpo_Iio_one_real`, `Order.not_isKappaLong_aleph0_Iio_omega0`,
  `Order.not_isOmegaCpo_Iio_omega0`, `Order.exists_monotone_real_bounded_not_eventually_const_nat`,
  `Order.exists_not_eventually_const_of_isKappaLong_not_isOmegaCpo`,
  `Order.exists_not_eventually_const_of_not_metrizableSpace`: nontrivial positive and sharpness
  witnesses.

## References

* Rafael Dahmen, Gábor Lukács, *Long colimits of topological groups IV: Spaces with socks*,
  arXiv:2109.02092 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open Set Cardinal Filter Topology

namespace Order

section KappaLong

/-- A type $P$ equipped with $\le$ is *$\kappa$-long* if every subset $C \subseteq P$ of
cardinal size $\le \kappa$ (after universe lifting) is bounded above in $P$. -/
def IsKappaLong (κ : Cardinal.{w}) (P : Type v) [LE P] : Prop :=
  ∀ C : Set P, Cardinal.lift.{w, v} #C ≤ Cardinal.lift.{v, w} κ → BddAbove C

/-- Definitional unfolding of `Order.IsKappaLong`. -/
lemma isKappaLong_def (κ : Cardinal.{w}) (P : Type v) [LE P] :
    IsKappaLong κ P =
      (∀ C : Set P, Cardinal.lift.{w, v} #C ≤ Cardinal.lift.{v, w} κ → BddAbove C) :=
  rfl

/-- Characterization of `Order.IsKappaLong`. -/
@[simp, grind =]
theorem isKappaLong_iff {κ : Cardinal.{w}} {P : Type v} [LE P] :
    IsKappaLong κ P ↔
      ∀ C : Set P, Cardinal.lift.{w, v} #C ≤ Cardinal.lift.{v, w} κ → BddAbove C :=
  Iff.rfl

/-- Every subset of cardinality at most $\kappa$ in a $\kappa$-long type is bounded above. -/
theorem IsKappaLong.bddAbove {κ : Cardinal.{w}} {P : Type v} [LE P]
    (h : IsKappaLong κ P) {C : Set P}
    (hC : Cardinal.lift.{w, v} #C ≤ Cardinal.lift.{v, w} κ) : BddAbove C :=
  h C hC

/-- Universe lifting of the cardinal parameter preserves `Order.IsKappaLong`. -/
theorem isKappaLong_lift_iff {κ : Cardinal.{w}} {P : Type v} [LE P] :
    IsKappaLong (Cardinal.lift.{u} κ) P ↔ IsKappaLong κ P := by
  constructor <;> intro h C hC
  · refine h C ?_
    have hC' := Cardinal.lift_le.{u}.mpr hC
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using hC'
  · refine h C ?_
    rw [← Cardinal.lift_le.{u}]
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using hC

/-- Monotonicity of `Order.IsKappaLong`: if $\kappa_2 \le \kappa_1$ and $P$ is $\kappa_1$-long,
then $P$ is $\kappa_2$-long. -/
theorem IsKappaLong.mono {κ₁ κ₂ : Cardinal.{w}} {P : Type v} [LE P]
    (h : IsKappaLong κ₁ P) (hle : κ₂ ≤ κ₁) : IsKappaLong κ₂ P :=
  fun C hC ↦ h C (hC.trans (Cardinal.lift_le.mpr hle))

/-- Every $\kappa$-long type is nonempty, witnessed by an upper bound of the empty set. -/
theorem IsKappaLong.nonempty {κ : Cardinal.{w}} {P : Type v} [LE P]
    (h : IsKappaLong κ P) : Nonempty P := by
  obtain ⟨u, _⟩ := h (∅ : Set P) (by simp)
  exact ⟨u⟩

/-- Every $\kappa$-long type with $2 \le \kappa$ is upward directed. -/
theorem IsKappaLong.isDirectedOrder {κ : Cardinal.{w}} {P : Type v} [LE P]
    (h : IsKappaLong κ P) (hκ : 2 ≤ κ) : IsDirectedOrder P where
  directed a b := by
    have hcard : Cardinal.lift.{w, v} #({a, b} : Set P) ≤ Cardinal.lift.{v, w} κ := by
      have hpair : #({a, b} : Set P) ≤ 2 := by
        calc #({a, b} : Set P)
            ≤ #({b} : Set P) + 1 := Cardinal.mk_insert_le
          _ = 2 := by simp; norm_num
      have hpair' : Cardinal.lift.{w, v} #({a, b} : Set P) ≤ Cardinal.lift.{w, v} 2 :=
        Cardinal.lift_le.{w}.mpr hpair
      have hκ' : Cardinal.lift.{v, w} 2 ≤ Cardinal.lift.{v, w} κ :=
        Cardinal.lift_le.{v}.mpr hκ
      rw [Cardinal.lift_ofNat] at hpair' hκ'
      exact hpair'.trans hκ'
    obtain ⟨u, hu⟩ := h {a, b} hcard
    exact ⟨u, hu (Set.mem_insert a {b}), hu (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩

/-- A type equipped with $\le$ is $\aleph_0$-long if and only if it is countably directed
(`PaperLib.Order.IsCountablyDirected`). -/
theorem isKappaLong_aleph0_iff_isCountablyDirected {P : Type v} [LE P] :
    IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P ↔ PaperLib.Order.IsCountablyDirected P := by
  constructor
  · intro h
    refine ⟨fun A hA ↦ h A ?_⟩
    rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0]
    exact Cardinal.le_aleph0_iff_set_countable.mpr hA
  · intro h C hC
    rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0] at hC
    exact h.bddAbove (Cardinal.le_aleph0_iff_set_countable.mp hC)

/-- Every $\kappa$-long type with $\aleph_0 \le \kappa$ is countably directed. -/
theorem IsKappaLong.isCountablyDirected {κ : Cardinal.{w}} {P : Type v} [LE P]
    (h : IsKappaLong κ P) (hκ : ℵ₀ ≤ κ) : PaperLib.Order.IsCountablyDirected P :=
  isKappaLong_aleph0_iff_isCountablyDirected.mp (h.mono hκ)

private theorem isKappaLong_of_orderIso {P : Type u} {Q : Type v} [LE P] [LE Q]
    (e : P ≃o Q) {κ : Cardinal.{w}} (hP : IsKappaLong κ P) : IsKappaLong κ Q := by
  intro D hD
  have hD_eq : Cardinal.lift.{u, v} #D = Cardinal.lift.{v, u} #(e.symm '' D) :=
    Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image e.symm D e.symm.injective⟩
  have hcard : Cardinal.lift.{w, u} #(e.symm '' D) ≤ Cardinal.lift.{u, w} κ := by
    rw [← Cardinal.lift_le.{v}]
    have h1 : Cardinal.lift.{v, max w u} (Cardinal.lift.{w, u} #(e.symm '' D)) =
        Cardinal.lift.{w, max u v} (Cardinal.lift.{u, v} #D) := by
      rw [hD_eq]
      simp [Cardinal.lift_lift]
    rw [h1]
    have hD' := Cardinal.lift_le.{u}.mpr hD
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using hD'
  obtain ⟨u, hu⟩ := hP (e.symm '' D) hcard
  exact ⟨e u, fun d hd ↦ e.symm_apply_le.mp (hu (Set.mem_image_of_mem e.symm hd))⟩

/-- $\kappa$-longness is invariant under order isomorphism. -/
theorem _root_.OrderIso.isKappaLong_iff {P : Type u} {Q : Type v} [LE P] [LE Q]
    (e : P ≃o Q) (κ : Cardinal.{w}) : IsKappaLong κ P ↔ IsKappaLong κ Q :=
  ⟨isKappaLong_of_orderIso e, isKappaLong_of_orderIso e.symm⟩

/-- Any dependent product of $\kappa$-long types is $\kappa$-long, with no cardinality
restriction on the index type $J$. -/
theorem _root_.Pi.isKappaLong {κ : Cardinal.{w}} {J : Type u} {P : J → Type v}
    [∀ j, LE (P j)] (hP : ∀ j, IsKappaLong κ (P j)) :
    IsKappaLong κ (∀ j, P j) := by
  intro C hC
  have hcoord : ∀ j : J, BddAbove ((fun f : ∀ i, P i ↦ f j) '' C) := by
    intro j
    refine hP j _ ?_
    have himg : Cardinal.lift.{w} (Cardinal.lift.{max u v, v} #((fun f : ∀ i, P i ↦ f j) '' C)) ≤
        Cardinal.lift.{w} (Cardinal.lift.{v, max u v} #C) :=
      Cardinal.lift_le.mpr Cardinal.mk_image_le_lift
    have himg' : Cardinal.lift.{max u v w, v} #((fun f : ∀ i, P i ↦ f j) '' C) ≤
        Cardinal.lift.{max v w, max u v} #C := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg
    have hC' : Cardinal.lift.{max v w, max u v} #C ≤ Cardinal.lift.{max u v, w} κ := by
      simpa [Cardinal.lift_lift, Cardinal.lift_umax] using Cardinal.lift_le.{v}.mpr hC
    rw [← Cardinal.lift_le.{max u v}]
    simpa [Cardinal.lift_lift, Cardinal.lift_umax] using himg'.trans hC'
  choose u hu using hcoord
  exact ⟨u, fun f hf j ↦ hu j (Set.mem_image_of_mem (fun g : ∀ i, P i ↦ g j) hf)⟩

/-- Every type equipped with $\le$ and a top element (`OrderTop`) is $\kappa$-long for every
cardinal $\kappa$. -/
theorem _root_.OrderTop.isKappaLong {κ : Cardinal.{w}} {P : Type v} [LE P] [OrderTop P] :
    IsKappaLong κ P :=
  fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩

end KappaLong

section OmegaCpo

/-- A preorder $P$ is an *$\omega$-cpo* ($\omega$-complete preorder) if every monotone sequence
$\alpha : \mathbb{N} \to P$ admits a least upper bound in $P$. -/
def IsOmegaCpo (P : Type*) [Preorder P] : Prop :=
  ∀ α : ℕ → P, Monotone α → ∃ γ : P, IsLUB (Set.range α) γ

/-- Definitional unfolding of `Order.IsOmegaCpo`. -/
lemma isOmegaCpo_def (P : Type*) [Preorder P] :
    IsOmegaCpo P = (∀ α : ℕ → P, Monotone α → ∃ γ : P, IsLUB (Set.range α) γ) :=
  rfl

/-- Characterization of `Order.IsOmegaCpo`. -/
@[simp, grind =]
theorem isOmegaCpo_iff {P : Type*} [Preorder P] :
    IsOmegaCpo P ↔ ∀ α : ℕ → P, Monotone α → ∃ γ : P, IsLUB (Set.range α) γ :=
  Iff.rfl

/-- Every monotone sequence in an $\omega$-cpo admits a least upper bound. -/
theorem IsOmegaCpo.exists_isLUB_of_monotone {P : Type*} [Preorder P] (h : IsOmegaCpo P)
    {α : ℕ → P} (hα : Monotone α) : ∃ γ : P, IsLUB (Set.range α) γ :=
  h α hα

private theorem isOmegaCpo_of_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (hP : IsOmegaCpo P) : IsOmegaCpo Q := by
  intro β hβ
  obtain ⟨γ, hγ⟩ := hP (e.symm ∘ β) (e.symm.monotone.comp hβ)
  refine ⟨e γ, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact e.symm_apply_le.mp (hγ.1 (Set.mem_range_self n))
  · intro u hu
    have hu' : e.symm u ∈ upperBounds (Set.range (e.symm ∘ β)) := by
      rintro _ ⟨n, rfl⟩
      exact e.symm.monotone (hu (Set.mem_range_self n))
    exact e.le_symm_apply.mp (hγ.2 hu')

/-- The $\omega$-cpo property is invariant under order isomorphism. -/
theorem _root_.OrderIso.isOmegaCpo_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsOmegaCpo P ↔ IsOmegaCpo Q :=
  ⟨isOmegaCpo_of_orderIso e, isOmegaCpo_of_orderIso e.symm⟩

/-- Any dependent product of $\omega$-cpos is an $\omega$-cpo under the coordinatewise order. -/
theorem _root_.Pi.isOmegaCpo {J : Type u} {P : J → Type v} [∀ j, Preorder (P j)]
    (hP : ∀ j, IsOmegaCpo (P j)) : IsOmegaCpo (∀ j, P j) := by
  intro α hα
  have hcoord : ∀ j : J, ∃ γ : P j, IsLUB (Set.range (fun n ↦ α n j)) γ :=
    fun j ↦ hP j (fun n ↦ α n j) (fun _ _ hmn ↦ hα hmn j)
  choose γ hγ using hcoord
  refine ⟨γ, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ j
    exact (hγ j).1 (Set.mem_range_self n)
  · intro u hu j
    exact (hγ j).2 (by rintro _ ⟨n, rfl⟩; exact hu (Set.mem_range_self n) j)

/-- Every complete lattice is an $\omega$-cpo. -/
theorem _root_.CompleteLattice.isOmegaCpo {P : Type*} [CompleteLattice P] : IsOmegaCpo P :=
  fun α _ ↦ ⟨⨆ n, α n, isLUB_iSup⟩

/-- Every nonempty upward-directed $\omega$-cpo is $\aleph_0$-long. -/
theorem isKappaLong_aleph0_of_isDirectedOrder_of_isOmegaCpo {P : Type v} [Preorder P]
    [Nonempty P] [IsDirectedOrder P] (hcpo : IsOmegaCpo P) :
    IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P := by
  rw [isKappaLong_aleph0_iff_isCountablyDirected]
  refine ⟨fun A hA ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact bddAbove_empty
  · obtain ⟨a, ha⟩ := hA.exists_eq_range hAne
    let b : ℕ → P := fun n ↦
      Nat.rec (a 0) (fun k prev ↦ (directed_of (· ≤ ·) prev (a (k + 1))).choose) n
    have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦
      (directed_of (· ≤ ·) (b k) (a (k + 1))).choose_spec.1
    have hab : ∀ n, a n ≤ b n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ k => exact (directed_of (· ≤ ·) (b k) (a (k + 1))).choose_spec.2
    obtain ⟨γ, hγ⟩ := hcpo b hb_mono
    refine ⟨γ, fun x hx ↦ ?_⟩
    rw [ha] at hx
    obtain ⟨n, rfl⟩ := hx
    exact (hab n).trans (hγ.1 (Set.mem_range_self n))

end OmegaCpo

section OrdinalSegments

/-- For any ordinal $\delta$ and cardinal $\kappa$ with $\kappa < \mathrm{cf}(\delta)$ (up to
universe lifting), the initial segment `Set.Iio δ` is $\kappa$-long. -/
theorem isKappaLong_Iio_of_lt_cof {δ : Ordinal.{u}} {κ : Cardinal.{w}}
    (hκ : Cardinal.lift.{u, w} κ < Cardinal.lift.{w, u} (Ordinal.cof δ)) :
    IsKappaLong κ (Set.Iio δ) := by
  intro C hC
  let S : Set Ordinal.{u} := Subtype.val '' C
  have hS_lt : #S < (Ordinal.lift.{u + 1} δ).cof := by
    have h1 : Cardinal.lift.{w, u + 1} #S ≤ Cardinal.lift.{u + 1, w} κ :=
      (Cardinal.lift_le.{w}.mpr Cardinal.mk_image_le).trans hC
    have h2 : Cardinal.lift.{u + 1, w} κ <
        Cardinal.lift.{w, u + 1} (Ordinal.lift.{u + 1} δ).cof := by
      have hκ' := Cardinal.lift_lt.{max u w, u + 1}.mpr hκ
      simpa [Ordinal.lift_cof, Cardinal.lift_lift, Cardinal.lift_umax] using hκ'
    exact Cardinal.lift_lt.mp (h1.trans_lt h2)
  have hSup_lt : sSup S < δ :=
    Ordinal.sSup_lt_of_lt_cof hS_lt fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.property
  have hS_bdd : BddAbove S := ⟨δ, fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.property.le⟩
  exact ⟨⟨sSup S, hSup_lt⟩, fun c hc ↦
    le_csSup hS_bdd (Set.mem_image_of_mem Subtype.val hc)⟩

/-- If $\kappa$ is strictly smaller than `Order.cof (Set.Iio δ)` (up to universe lifting), then
`Set.Iio δ` is $\kappa$-long. -/
theorem isKappaLong_Iio_of_lt_orderCof {δ : Ordinal.{u}} {κ : Cardinal.{w}}
    (hκ : Cardinal.lift.{u + 1, w} κ < Cardinal.lift.{w, u + 1} (Order.cof (Set.Iio δ))) :
    IsKappaLong κ (Set.Iio δ) := by
  refine isKappaLong_Iio_of_lt_cof ?_
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at hκ
  rw [← Cardinal.lift_lt.{max u w, u + 1}]
  simpa [Cardinal.lift_lift, Cardinal.lift_umax] using hκ

/-- Exact characterization of $\kappa$-longness for ordinal initial segments `Set.Iio δ`:
`Set.Iio δ` is $\kappa$-long if and only if $0 < \delta$ and either $\mathrm{cf}(\delta) = 1$
($\delta$ is a successor ordinal) or $\kappa < \mathrm{cf}(\delta)$ (after universe lifting). -/
theorem isKappaLong_Iio_iff {δ : Ordinal.{u}} {κ : Cardinal.{w}} :
    IsKappaLong κ (Set.Iio δ) ↔
      0 < δ ∧
        (Ordinal.cof δ = 1 ∨ Cardinal.lift.{u, w} κ < Cardinal.lift.{w, u} (Ordinal.cof δ)) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    have hpos : 0 < δ := (zero_le : 0 ≤ x).trans_lt hx
    refine ⟨hpos, ?_⟩
    by_cases hcof1 : Ordinal.cof δ = 1
    · exact Or.inl hcof1
    · refine Or.inr ?_
      by_contra! hle
      have h1lt : 1 < Ordinal.cof δ := by
        rcases lt_trichotomy (Ordinal.cof δ) 1 with hlt | heq | hgt
        · exact absurd (Ordinal.cof_eq_zero.mp (Cardinal.lt_one_iff.mp hlt)) hpos.ne'
        · exact absurd heq hcof1
        · exact hgt
      have hlim : Order.IsSuccLimit δ := Ordinal.one_lt_cof_iff.mp h1lt
      obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq (Set.Iio δ)
      have hS_le : Cardinal.lift.{w, u + 1} #S ≤ Cardinal.lift.{u + 1, w} κ := by
        have hScard' : #S = Cardinal.lift.{u + 1} (Ordinal.cof δ) := by
          rw [hScard, Ordinal.cof_Iio, ← Ordinal.lift_cof]
        rw [hScard']
        have hle' := Cardinal.lift_le.{u + 1}.mpr hle
        simpa [Cardinal.lift_lift, Cardinal.lift_umax] using hle'
      obtain ⟨u, hu⟩ := h S hS_le
      have hu_succ : u.val + 1 < δ := hlim.add_one_lt u.property
      obtain ⟨s, hsS, hus⟩ := hScof ⟨u.val + 1, hu_succ⟩
      exact (Order.lt_succ u.val).not_ge (hus.trans (hu hsS))
  · rintro ⟨_, hcof1 | hlt⟩
    · obtain ⟨γ, rfl⟩ := Ordinal.cof_eq_one_iff.mp hcof1
      intro C _
      exact ⟨⟨γ, Order.lt_succ γ⟩, fun c _ ↦ by
        have hc : c.val < Order.succ γ := c.property
        exact Order.lt_succ_iff (α := Ordinal.{u}).mp hc⟩
    · exact isKappaLong_Iio_of_lt_cof hlt

/-- Exact characterization of the $\omega$-cpo property for ordinal initial segments `Set.Iio δ`:
`Set.Iio δ` is an $\omega$-cpo if and only if $\mathrm{cf}(\delta) \neq \aleph_0$. -/
theorem isOmegaCpo_Iio_iff {δ : Ordinal.{u}} :
    IsOmegaCpo (Set.Iio δ) ↔ Ordinal.cof δ ≠ ℵ₀ := by
  constructor
  · intro hcpo hcof
    have h1lt : (1 : Cardinal.{u}) < Ordinal.cof δ := by
      rw [hcof]; exact Cardinal.one_lt_aleph0
    have hlim : Order.IsSuccLimit δ := Ordinal.one_lt_cof_iff.mp h1lt
    obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq (Set.Iio δ)
    have hS_cnt : S.Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, hScard, Ordinal.cof_Iio, ← Ordinal.lift_cof, hcof,
        Cardinal.lift_aleph0]
    obtain ⟨s₀, hs₀, _⟩ := hScof ⟨0, hlim.pos⟩
    obtain ⟨e, he⟩ := hS_cnt.exists_eq_range ⟨s₀, hs₀⟩
    let α : ℕ → Set.Iio δ := fun n ↦ Nat.rec (e 0) (fun k prev ↦ max prev (e (k + 1))) n
    have hα_mono : Monotone α := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
    obtain ⟨γ, hγ⟩ := hcpo α hα_mono
    have hle_α : ∀ n, e n ≤ α n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hγ_top : ∀ x : Set.Iio δ, x ≤ γ := by
      intro x
      obtain ⟨s, hsS, hxs⟩ := hScof x
      rw [he] at hsS
      obtain ⟨n, rfl⟩ := hsS
      exact hxs.trans ((hle_α n).trans (hγ.1 (Set.mem_range_self n)))
    exact (Order.lt_succ γ.val).not_ge (hγ_top ⟨γ.val + 1, hlim.add_one_lt γ.property⟩)
  · intro hcof α _
    by_cases h0 : δ = 0
    · subst h0
      exact False.elim ((α 0).property.not_ge (zero_le : 0 ≤ (α 0).val))
    · by_cases hcof1 : Ordinal.cof δ = 1
      · obtain ⟨γ, rfl⟩ := Ordinal.cof_eq_one_iff.mp hcof1
        let S : Set Ordinal.{u} := Set.range (fun n ↦ (α n).val)
        have hS_bdd : BddAbove S := ⟨γ, by
          rintro _ ⟨n, rfl⟩
          have hn : (α n).val < Order.succ γ := (α n).property
          exact Order.lt_succ_iff.mp hn⟩
        have hSup_lt : sSup S < Order.succ γ :=
          Order.lt_succ_iff.mpr (csSup_le (Set.range_nonempty fun n ↦ (α n).val) fun _ ⟨n, hn⟩ ↦
            hn ▸ Order.lt_succ_iff.mp (show (α n).val < Order.succ γ from (α n).property))
        refine ⟨⟨sSup S, hSup_lt⟩, ?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact le_csSup hS_bdd ⟨n, rfl⟩
        · intro b hb
          exact csSup_le (Set.range_nonempty fun n ↦ (α n).val) fun _ ⟨n, hn⟩ ↦
            hn ▸ hb (Set.mem_range_self n)
      · have h1lt : 1 < Ordinal.cof δ := by
          rcases lt_trichotomy (Ordinal.cof δ) 1 with hlt | heq | hgt
          · exact absurd (Ordinal.cof_eq_zero.mp (Cardinal.lt_one_iff.mp hlt)) h0
          · exact absurd heq hcof1
          · exact hgt
        have hlt : ℵ₀ < Ordinal.cof δ :=
          lt_of_le_of_ne (Ordinal.aleph0_le_cof_iff.mpr h1lt) hcof.symm
        let S : Set Ordinal.{u} := Set.range (fun n ↦ (α n).val)
        have hS_lt : #S < (Ordinal.lift.{u + 1} δ).cof := by
          have h1 : #S ≤ (ℵ₀ : Cardinal.{u + 1}) := by
            simpa only [Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0] using
              Cardinal.mk_range_le_lift (f := fun n ↦ (α n).val)
          have h2 : (ℵ₀ : Cardinal.{u + 1}) < (Ordinal.lift.{u + 1} δ).cof := by
            rw [← Ordinal.lift_cof]
            have hlt' := Cardinal.lift_lt.{u, u + 1}.mpr hlt
            simpa only [Cardinal.lift_aleph0] using hlt'
          exact h1.trans_lt h2
        have hSup_lt : sSup S < δ :=
          Ordinal.sSup_lt_of_lt_cof hS_lt (by rintro _ ⟨n, rfl⟩; exact (α n).property)
        have hS_bdd : BddAbove S := ⟨δ, by rintro _ ⟨n, rfl⟩; exact (α n).property.le⟩
        refine ⟨⟨sSup S, hSup_lt⟩, ?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact le_csSup hS_bdd ⟨n, rfl⟩
        · intro b hb
          exact csSup_le (Set.range_nonempty fun n ↦ (α n).val) fun _ ⟨n, hn⟩ ↦
            hn ▸ hb (Set.mem_range_self n)

/-- Every ordinal initial segment `Set.Iio δ` with $\aleph_0 < \mathrm{cof}(\delta)$ is an
$\omega$-cpo. -/
theorem isOmegaCpo_Iio_of_aleph0_lt_cof {δ : Ordinal.{u}} (hδ : ℵ₀ < Ordinal.cof δ) :
    IsOmegaCpo (Set.Iio δ) :=
  isOmegaCpo_Iio_iff.mpr hδ.ne'

/-- Every successor ordinal initial segment `Set.Iio (δ + 1)` is an $\omega$-cpo. -/
theorem isOmegaCpo_Iio_succ (δ : Ordinal.{u}) : IsOmegaCpo (Set.Iio (δ + 1)) := by
  rw [isOmegaCpo_Iio_iff, Ordinal.cof_add_one]
  exact Cardinal.one_lt_aleph0.ne

/-- The first uncountable ordinal segment `Set.Iio (Cardinal.aleph 1).ord` is $\aleph_0$-long. -/
theorem isKappaLong_aleph0_Iio_ord_aleph_one :
    IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) (Set.Iio (Cardinal.aleph.{u} 1).ord) := by
  refine isKappaLong_Iio_of_lt_cof ?_
  rw [Cardinal.isRegular_aleph_one.cof_ord, Cardinal.lift_aleph0]
  simp

/-- The first uncountable ordinal segment `Set.Iio (Cardinal.aleph 1).ord` is an $\omega$-cpo. -/
theorem isOmegaCpo_Iio_ord_aleph_one :
    IsOmegaCpo (Set.Iio (Cardinal.aleph.{u} 1).ord) := by
  rw [isOmegaCpo_Iio_iff, Cardinal.isRegular_aleph_one.cof_ord]
  exact Cardinal.aleph0_lt_aleph_one.ne'

end OrdinalSegments

section Stabilization

/-- Every monotone function from an $\aleph_0$-long preorder into $\mathbb{R}$ is bounded
above. -/
theorem IsKappaLong.bddAbove_range_of_monotone_real {P : Type v} [Preorder P]
    (hlong : IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P) {f : P → ℝ} (hf : Monotone f) :
    BddAbove (Set.range f) := by
  by_contra hnot
  have hstep : ∀ n : ℕ, ∃ x : P, (n : ℝ) < f x := fun n ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := not_bddAbove_iff.mp hnot (n : ℝ)
    exact ⟨x, hx⟩
  choose x hx using hstep
  have hcd := isKappaLong_aleph0_iff_isCountablyDirected.mp hlong
  obtain ⟨u, hu⟩ := hcd.bddAbove (Set.countable_range x)
  obtain ⟨n, hn⟩ := exists_nat_gt (f u)
  exact hn.not_ge ((hx n).le.trans (hf (hu ⟨n, rfl⟩)))

/-- Every antitone function from an $\aleph_0$-long preorder into $\mathbb{R}$ is bounded
below. -/
theorem IsKappaLong.bddBelow_range_of_antitone_real {P : Type v} [Preorder P]
    (hlong : IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P) {f : P → ℝ} (hf : Antitone f) :
    BddBelow (Set.range f) := by
  obtain ⟨M, hM⟩ := hlong.bddAbove_range_of_monotone_real hf.neg
  refine ⟨-M, by rintro _ ⟨x, rfl⟩; exact neg_le.mp (hM ⟨x, rfl⟩)⟩

/-- Monotone real stabilization: any monotone function $f : P \to \mathbb{R}$ on an
$\aleph_0$-long preorder stabilizes eventually on a cofinal upper ray $\{\beta \mid \alpha_0 \le
\beta\}$. -/
theorem IsKappaLong.exists_forall_eq_of_monotone_real {P : Type v} [Preorder P]
    (hlong : IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P) {f : P → ℝ} (hf : Monotone f) :
    ∃ α₀ : P, ∀ β ≥ α₀, f β = f α₀ := by
  have hne : Nonempty P := hlong.nonempty
  have hbdd := hlong.bddAbove_range_of_monotone_real hf
  let s : ℝ := sSup (Set.range f)
  have happrox : ∀ n : ℕ, ∃ a : P, s - 1 / ((n : ℝ) + 1) < f a := fun n ↦ by
    have hlt : s - 1 / ((n : ℝ) + 1) < s := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) hlt
    exact ⟨a, ha⟩
  choose a ha using happrox
  have hcd := isKappaLong_aleph0_iff_isCountablyDirected.mp hlong
  obtain ⟨α₀, hα₀⟩ := hcd.bddAbove (Set.countable_range a)
  refine ⟨α₀, fun β hβ ↦ ?_⟩
  have hfβ_le : f β ≤ s := le_csSup hbdd ⟨β, rfl⟩
  have hs_le : s ≤ f α₀ := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have h1 : s - 1 / ((n : ℝ) + 1) < f α₀ := (ha n).trans_le (hf (hα₀ ⟨n, rfl⟩))
    linarith
  exact le_antisymm (hfβ_le.trans hs_le) (hf hβ)

/-- Antitone real stabilization: any antitone function $f : P \to \mathbb{R}$ on an
$\aleph_0$-long preorder stabilizes eventually on a cofinal upper ray $\{\beta \mid \alpha_0 \le
\beta\}$. -/
theorem IsKappaLong.exists_forall_eq_of_antitone_real {P : Type v} [Preorder P]
    (hlong : IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) P) {f : P → ℝ} (hf : Antitone f) :
    ∃ α₀ : P, ∀ β ≥ α₀, f β = f α₀ := by
  obtain ⟨α₀, hα₀⟩ := hlong.exists_forall_eq_of_monotone_real hf.neg
  exact ⟨α₀, fun β hβ ↦ neg_inj.mp (hα₀ β hβ)⟩

/-- Sequential-continuity stabilization: let $I$ be an $\aleph_0$-long $\omega$-cpo and let $M$ be
a metrizable topological space. If $f : I \to M$ sends every monotone `ℕ`-sequence $\alpha$ with
least upper bound $\gamma$ to a sequence converging to $f(\gamma)$, then $f$ is eventually
constant on a cofinal upper ray $\{\beta \mid \alpha_0 \le \beta\}$. -/
theorem exists_forall_eq_of_tendsto_isLUB {I : Type v} [Preorder I]
    (hlong : IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) I) (hcpo : IsOmegaCpo I)
    {M : Type u} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    {f : I → M}
    (hf : ∀ (α : ℕ → I), Monotone α → ∀ γ : I, IsLUB (Set.range α) γ →
      Tendsto (f ∘ α) atTop (𝓝 (f γ))) :
    ∃ α₀ : I, ∀ β ≥ α₀, f β = f α₀ := by
  let hm : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let d : M → M → ℝ := @dist M hm.toDist
  have hdiam : ∀ n : ℕ, ∃ a : I, ∀ β ≥ a, ∀ γ ≥ a, d (f β) (f γ) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra! hnot
    have hstep : ∀ x : I, ∃ y : I, x ≤ y ∧ 1 / (2 * ((n : ℝ) + 1)) < d (f y) (f x) := by
      intro x
      obtain ⟨β, hβx, γ, hγx, hdist⟩ := hnot x
      have htri : d (f β) (f γ) ≤ d (f β) (f x) + d (f x) (f γ) :=
        @dist_triangle M hm.toPseudoMetricSpace (f β) (f x) (f γ)
      have hcomm : d (f x) (f γ) = d (f γ) (f x) :=
        @dist_comm M hm.toPseudoMetricSpace (f x) (f γ)
      by_cases h1 : 1 / (2 * ((n : ℝ) + 1)) < d (f β) (f x)
      · exact ⟨β, hβx, h1⟩
      · refine ⟨γ, hγx, ?_⟩
        rw [not_lt] at h1
        have hsum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
          field_simp; ring
        linarith
    choose step hstep_le hstep_dist using hstep
    obtain ⟨x₀⟩ := hlong.nonempty
    let α : ℕ → I := fun k ↦ Nat.rec x₀ (fun _ prev ↦ step prev) k
    have hα_mono : Monotone α := monotone_nat_of_le_succ fun k ↦ hstep_le (α k)
    obtain ⟨γ, hγ⟩ := hcpo α hα_mono
    have htend : Tendsto (f ∘ α) atTop (𝓝 (f γ)) := hf α hα_mono γ hγ
    have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨K, hK⟩ :=
      (@Metric.tendsto_atTop M ℕ hm.toPseudoMetricSpace _ _ (f ∘ α) (f γ)).mp htend
        (1 / (4 * ((n : ℝ) + 1))) hpos
    have hK0 : d (f (α K)) (f γ) < 1 / (4 * ((n : ℝ) + 1)) := hK K le_rfl
    have hK1 : d (f (α (K + 1))) (f γ) < 1 / (4 * ((n : ℝ) + 1)) := hK (K + 1) (Nat.le_succ K)
    have htri : d (f (α (K + 1))) (f (α K)) ≤ d (f (α (K + 1))) (f γ) + d (f γ) (f (α K)) :=
      @dist_triangle M hm.toPseudoMetricSpace (f (α (K + 1))) (f γ) (f (α K))
    have hcomm : d (f γ) (f (α K)) = d (f (α K)) (f γ) :=
      @dist_comm M hm.toPseudoMetricSpace (f γ) (f (α K))
    have hbig : 1 / (2 * ((n : ℝ) + 1)) < d (f (α (K + 1))) (f (α K)) := hstep_dist (α K)
    have hsum : 1 / (4 * ((n : ℝ) + 1)) + 1 / (4 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp; ring
    linarith
  choose a ha using hdiam
  have hcd := isKappaLong_aleph0_iff_isCountablyDirected.mp hlong
  obtain ⟨α₀, hα₀⟩ := hcd.bddAbove (Set.countable_range a)
  refine ⟨α₀, fun β hβ ↦ ?_⟩
  have hzero : d (f β) (f α₀) = 0 := by
    refine le_antisymm ?_ (@dist_nonneg M hm.toPseudoMetricSpace (f β) (f α₀))
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hle : d (f β) (f α₀) ≤ 1 / ((n : ℝ) + 1) :=
      ha n β ((hα₀ ⟨n, rfl⟩).trans hβ) α₀ (hα₀ ⟨n, rfl⟩)
    linarith
  exact @eq_of_dist_eq_zero M hm (f β) (f α₀) hzero

end Stabilization

section Witnesses

/-- Any nonempty closed real interval `Set.Icc a b` ($a \le b$) is $\kappa$-long for every
cardinal $\kappa$. -/
theorem isKappaLong_Icc_real {a b : ℝ} (hab : a ≤ b) (κ : Cardinal.{w}) :
    IsKappaLong κ (Set.Icc a b) :=
  fun _ _ ↦ ⟨⟨b, hab, le_rfl⟩, fun x _ ↦ x.property.2⟩

/-- Any closed real interval `Set.Icc a b` is an $\omega$-cpo. -/
theorem isOmegaCpo_Icc_real {a b : ℝ} : IsOmegaCpo (Set.Icc a b) := by
  intro α _
  let S : Set ℝ := Set.range (fun n ↦ (α n).val)
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddAbove S := ⟨b, by rintro _ ⟨n, rfl⟩; exact (α n).property.2⟩
  have ha_le : a ≤ sSup S := (α 0).property.1.trans (le_csSup hS_bdd ⟨0, rfl⟩)
  have hSup_le : sSup S ≤ b := csSup_le hS_ne fun _ ⟨n, hn⟩ ↦ hn ▸ (α n).property.2
  refine ⟨⟨sSup S, ha_le, hSup_le⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact le_csSup hS_bdd ⟨n, rfl⟩
  · intro u hu
    exact csSup_le hS_ne fun _ ⟨n, hn⟩ ↦ hn ▸ hu (Set.mem_range_self n)

/-- Non-vacuity witness: `Set.Iio (Cardinal.aleph 1).ord` is a nontrivial $\aleph_0$-long
$\omega$-cpo (with no top element). -/
theorem exists_isKappaLong_aleph0_isOmegaCpo_nontrivial :
    ∃ (P : Type 1) (_ : PartialOrder P) (_ : Nontrivial P),
      IsKappaLong (Cardinal.aleph0 : Cardinal.{0}) P ∧ IsOmegaCpo P := by
  have hpos : (0 : Ordinal.{0}) < (Cardinal.aleph.{0} 1).ord := Cardinal.isRegular_aleph_one.ord_pos
  have h1lt : (1 : Ordinal.{0}) < (Cardinal.aleph.{0} 1).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  refine ⟨Set.Iio (Cardinal.aleph.{0} 1).ord, inferInstance,
    ⟨⟨0, hpos⟩, ⟨1, h1lt⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
    isKappaLong_aleph0_Iio_ord_aleph_one, isOmegaCpo_Iio_ord_aleph_one⟩

/-- Negative witness: $\mathbb{N}$ is not $\aleph_0$-long. -/
theorem not_isKappaLong_aleph0_nat : ¬ IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) ℕ := by
  rw [isKappaLong_aleph0_iff_isCountablyDirected]
  exact PaperLib.Order.not_isCountablyDirected_nat

/-- Negative witness: $\mathbb{N}$ is not an $\omega$-cpo. -/
theorem not_isOmegaCpo_nat : ¬ IsOmegaCpo ℕ := by
  intro hcpo
  obtain ⟨γ, hγ⟩ := hcpo id monotone_id
  exact Nat.not_succ_le_self γ (hγ.1 (Set.mem_range_self (γ + 1)))

private theorem not_bddAbove_seq_Iio_one_real :
    let α : ℕ → Set.Iio (1 : ℝ) := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2), by
        rw [Set.mem_Iio]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith⟩
    Monotone α ∧ ¬ BddAbove (Set.range α) := by
  intro α
  refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, ?_⟩
  · change 1 - 1 / ((n : ℝ) + 2) ≤ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2)
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + 2 := by linarith
    linarith [one_div_le_one_div_of_le h1 h2]
  · rintro ⟨u, hu⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr u.property)
    have hle : 1 - 1 / ((n : ℝ) + 2) ≤ u.val := hu (Set.mem_range_self n)
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
    have hdiv := one_div_le_one_div_of_le h1 h2
    linarith

/-- Negative witness: the half-open real ray `Set.Iio (1 : ℝ)` is not $\aleph_0$-long. -/
theorem not_isKappaLong_aleph0_Iio_one_real :
    ¬ IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) (Set.Iio (1 : ℝ)) := by
  intro hlong
  have hcd := isKappaLong_aleph0_iff_isCountablyDirected.mp hlong
  exact not_bddAbove_seq_Iio_one_real.2 (hcd.bddAbove (Set.countable_range _))

/-- Negative witness: the half-open real ray `Set.Iio (1 : ℝ)` is not an $\omega$-cpo. -/
theorem not_isOmegaCpo_Iio_one_real : ¬ IsOmegaCpo (Set.Iio (1 : ℝ)) := by
  intro hcpo
  obtain ⟨γ, hγ⟩ := hcpo _ not_bddAbove_seq_Iio_one_real.1
  exact not_bddAbove_seq_Iio_one_real.2 ⟨γ, hγ.1⟩

/-- Negative witness: `Set.Iio (ω : Ordinal)` is not $\aleph_0$-long. -/
theorem not_isKappaLong_aleph0_Iio_omega0 :
    ¬ IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) (Set.Iio (Ordinal.omega0 : Ordinal.{0})) := by
  rw [isKappaLong_Iio_iff, Ordinal.cof_omega0, Cardinal.lift_aleph0, Cardinal.lift_aleph0]
  rintro ⟨_, h1 | hlt⟩
  · exact Cardinal.one_lt_aleph0.ne' h1
  · exact lt_irrefl _ hlt

/-- Negative witness: `Set.Iio (ω : Ordinal)` is not an $\omega$-cpo. -/
theorem not_isOmegaCpo_Iio_omega0 :
    ¬ IsOmegaCpo (Set.Iio (Ordinal.omega0 : Ordinal.{0})) := by
  rw [isOmegaCpo_Iio_iff, Ordinal.cof_omega0]
  exact not_not.mpr rfl

/-- Sharpness witness for monotone stabilization: on $\mathbb{N}$ (which fails $\aleph_0$-longness),
there exists a bounded monotone real-valued sequence that is not eventually constant. -/
theorem exists_monotone_real_bounded_not_eventually_const_nat :
    ∃ f : ℕ → ℝ, Monotone f ∧ BddAbove (Set.range f) ∧ ∀ α₀ : ℕ, ∃ β ≥ α₀, f β ≠ f α₀ := by
  let f : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  refine ⟨f, monotone_nat_of_le_succ fun n ↦ ?_, ⟨1, ?_⟩, fun α₀ ↦ ?_⟩
  · dsimp [f]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + 1 := by linarith
    linarith [one_div_le_one_div_of_le h1 h2]
  · rintro _ ⟨n, rfl⟩
    dsimp [f]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · refine ⟨α₀ + 1, Nat.le_succ α₀, ?_⟩
    dsimp [f]
    push_cast
    have h1 : (0 : ℝ) < (α₀ : ℝ) + 1 := by positivity
    have h2 : (α₀ : ℝ) + 1 < (α₀ : ℝ) + 1 + 1 := by linarith
    have hlt := one_div_lt_one_div_of_lt h1 h2
    linarith

/-- Sharpness witness for the $\omega$-cpo hypothesis in `Order.exists_forall_eq_of_tendsto_isLUB`:
there exist an $\aleph_0$-long partial order $I$ failing `Order.IsOmegaCpo` and a sequentially
LUB-continuous map $f : I \to \mathbb{R}$ that is not eventually constant. -/
theorem exists_not_eventually_const_of_isKappaLong_not_isOmegaCpo :
    ∃ (I : Type 1) (_ : PartialOrder I),
      IsKappaLong (Cardinal.aleph0 : Cardinal.{0}) I ∧ ¬ IsOmegaCpo I ∧
      ∃ f : I → ℝ,
        (∀ (α : ℕ → I), Monotone α → ∀ γ : I, IsLUB (Set.range α) γ →
          Tendsto (f ∘ α) atTop (𝓝 (f γ))) ∧
        ∀ α₀ : I, ∃ β ≥ α₀, f β ≠ f α₀ := by
  let I := Lex (Set.Iio (Cardinal.aleph.{0} 1).ord × {r : ℝ // r ≠ 1})
  refine ⟨I, inferInstance, ?_, ?_, ?_⟩
  · rw [isKappaLong_aleph0_iff_isCountablyDirected]
    refine ⟨fun C hC ↦ ?_⟩
    have hcd := isKappaLong_aleph0_iff_isCountablyDirected.mp
      (isKappaLong_aleph0_Iio_ord_aleph_one.{0, 0})
    let C₁ : Set (Set.Iio (Cardinal.aleph.{0} 1).ord) := (fun p : I ↦ (ofLex p).1) '' C
    obtain ⟨u, hu⟩ := hcd.bddAbove (hC.image _)
    have hu_succ : u.val + 1 < (Cardinal.aleph.{0} 1).ord :=
      (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt u.property
    refine ⟨toLex (⟨u.val + 1, hu_succ⟩, ⟨0, zero_ne_one⟩), fun p hp ↦ ?_⟩
    exact Prod.Lex.le_iff.mpr
      (Or.inl ((hu (Set.mem_image_of_mem _ hp)).trans_lt (Order.lt_succ u.val)))
  · intro hcpo
    have hzero_lt : (0 : Ordinal.{0}) < (Cardinal.aleph.{0} 1).ord :=
      Cardinal.isRegular_aleph_one.ord_pos
    let α : ℕ → I := fun n ↦
      toLex (⟨0, hzero_lt⟩, ⟨1 - 1 / ((n : ℝ) + 2), by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith⟩)
    have hα_mono : Monotone α := monotone_nat_of_le_succ fun n ↦ by
      refine Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
      change 1 - 1 / ((n : ℝ) + 2) ≤ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2)
      push_cast
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + 2 := by linarith
      linarith [one_div_le_one_div_of_le h1 h2]
    obtain ⟨γ, hγ⟩ := hcpo α hα_mono
    have hγ_first : (ofLex γ).1 = ⟨0, hzero_lt⟩ := by
      rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self 0)) with hlt | ⟨heq, _⟩
      · exfalso
        have hub : toLex (⟨0, hzero_lt⟩, ⟨2, by norm_num⟩) ∈ upperBounds (Set.range α) := by
          rintro _ ⟨n, rfl⟩
          refine Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
          change 1 - 1 / ((n : ℝ) + 2) ≤ 2
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        rcases Prod.Lex.le_iff.mp (hγ.2 hub) with hlt' | ⟨heq', _⟩
        · exact hlt.asymm hlt'
        · exact hlt.ne heq'.symm
      · exact heq.symm
    rcases lt_or_gt_of_ne (ofLex γ).2.property with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self n)) with hlt' | ⟨_, hr⟩
      · exact hlt'.ne hγ_first.symm
      · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
        have hdiv := one_div_le_one_div_of_le h1 h2
        have hr' : 1 - 1 / ((n : ℝ) + 2) ≤ (ofLex γ).2.val := hr
        linarith
    · let mid : ℝ := (1 + (ofLex γ).2.val) / 2
      have hmid_ne : mid ≠ 1 := by dsimp [mid]; linarith
      have hub : toLex (⟨0, hzero_lt⟩, ⟨mid, hmid_ne⟩) ∈ upperBounds (Set.range α) := by
        rintro _ ⟨n, rfl⟩
        refine Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
        change 1 - 1 / ((n : ℝ) + 2) ≤ mid
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [mid]; linarith
      rcases Prod.Lex.le_iff.mp (hγ.2 hub) with hlt' | ⟨_, hr⟩
      · exact hlt'.ne hγ_first
      · have hr' : (ofLex γ).2.val ≤ mid := hr
        dsimp [mid] at hr'
        linarith
  · refine ⟨fun p ↦ if (ofLex p).2.val < 1 then (0 : ℝ) else 1, ?_, ?_⟩
    · intro α hα γ hγ
      have hex_eq : ∃ K : ℕ, (ofLex (α K)).1 = (ofLex γ).1 := by
        by_contra! hall
        let r : ℝ := min ((ofLex γ).2.val - 1) 0
        have hr_ne : r ≠ 1 := by
          have hle0 : r ≤ 0 := min_le_right _ _
          linarith
        let w : I := toLex ((ofLex γ).1, ⟨r, hr_ne⟩)
        have hw_ub : w ∈ upperBounds (Set.range α) := by
          rintro _ ⟨m, rfl⟩
          rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self m)) with hm_lt | ⟨hm_eq, _⟩
          · exact Prod.Lex.le_iff.mpr (Or.inl hm_lt)
          · exact False.elim (hall m hm_eq)
        rcases Prod.Lex.le_iff.mp (hγ.2 hw_ub) with hlt' | ⟨_, hr'⟩
        · exact lt_irrefl _ hlt'
        · have hr_lt : r ≤ (ofLex γ).2.val - 1 := min_le_left _ _
          change (ofLex γ).2.val ≤ r at hr'
          linarith
      obtain ⟨K₀, hK₀⟩ := hex_eq
      by_cases hγ_lt : (ofLex γ).2.val < 1
      · have hconst : ∀ k ≥ K₀, (ofLex (α k)).2.val < 1 := by
          intro k hk
          rcases Prod.Lex.le_iff.mp (hα hk) with h1 | ⟨h1, _⟩
          · rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self k)) with h3 | ⟨h4, _⟩
            · exact absurd (h1.trans h3) (by rw [hK₀]; exact lt_irrefl _)
            · exact absurd h1 (by rw [hK₀, h4]; exact lt_irrefl _)
          · rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self k)) with h3 | ⟨_, hr⟩
            · exact absurd h3 (by rw [← h1, hK₀]; exact lt_irrefl _)
            · exact lt_of_le_of_lt hr hγ_lt
        rw [tendsto_atTop_nhds]
        refine fun U hU _ ↦ ⟨K₀, fun k hk ↦ ?_⟩
        dsimp [Function.comp_def]
        simp only [hconst k hk, hγ_lt, ↓reduceIte] at hU ⊢
        exact hU
      · have hγ_gt : 1 < (ofLex γ).2.val :=
          lt_of_le_of_ne (not_lt.mp hγ_lt) (ofLex γ).2.property.symm
        have hex : ∃ K : ℕ, (ofLex (α K)).1 = (ofLex γ).1 ∧ 1 < (ofLex (α K)).2.val := by
          by_contra! hall
          let mid : ℝ := (1 + (ofLex γ).2.val) / 2
          have hmid_ne : mid ≠ 1 := by dsimp [mid]; linarith
          let w : I := toLex ((ofLex γ).1, ⟨mid, hmid_ne⟩)
          have hw_ub : w ∈ upperBounds (Set.range α) := by
            rintro _ ⟨m, rfl⟩
            rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self m)) with hm_lt | ⟨hm_eq, _⟩
            · exact Prod.Lex.le_iff.mpr (Or.inl hm_lt)
            · refine Prod.Lex.le_iff.mpr (Or.inr ⟨hm_eq, ?_⟩)
              have hle1 : (ofLex (α m)).2.val ≤ 1 := hall m hm_eq
              change (ofLex (α m)).2.val ≤ mid
              dsimp [mid]; linarith
          rcases Prod.Lex.le_iff.mp (hγ.2 hw_ub) with hlt' | ⟨_, hr'⟩
          · exact lt_irrefl _ hlt'
          · change (ofLex γ).2.val ≤ mid at hr'
            dsimp [mid] at hr'
            linarith
        obtain ⟨K, hK1, hK2⟩ := hex
        have hconst : ∀ k ≥ K, ¬ (ofLex (α k)).2.val < 1 := by
          intro k hk
          rcases Prod.Lex.le_iff.mp (hα hk) with h1 | ⟨_, h2⟩
          · rcases Prod.Lex.le_iff.mp (hγ.1 (Set.mem_range_self k)) with h3 | ⟨h4, _⟩
            · exact absurd (h1.trans h3) (by rw [hK1]; exact lt_irrefl _)
            · exact absurd h1 (by rw [hK1, h4]; exact lt_irrefl _)
          · change (ofLex (α K)).2.val ≤ (ofLex (α k)).2.val at h2
            linarith
        rw [tendsto_atTop_nhds]
        refine fun U hU _ ↦ ⟨K, fun k hk ↦ ?_⟩
        dsimp [Function.comp_def]
        simp only [hconst k hk, hγ_lt, ↓reduceIte] at hU ⊢
        exact hU
    · intro α₀
      have hsucc : (ofLex α₀).1.val + 1 < (Cardinal.aleph.{0} 1).ord :=
        (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt (ofLex α₀).1.property
      by_cases h0 : (ofLex α₀).2.val < 1
      · refine ⟨toLex (⟨(ofLex α₀).1.val + 1, hsucc⟩, ⟨2, by norm_num⟩),
          Prod.Lex.le_iff.mpr (Or.inl (Order.lt_succ (ofLex α₀).1.val)), ?_⟩
        simp [h0]
      · refine ⟨toLex (⟨(ofLex α₀).1.val + 1, hsucc⟩, ⟨0, zero_ne_one⟩),
          Prod.Lex.le_iff.mpr (Or.inl (Order.lt_succ (ofLex α₀).1.val)), ?_⟩
        simp [h0]

/-- Sharpness witness for metrizability in `Order.exists_forall_eq_of_tendsto_isLUB`: on the
$\aleph_0$-long $\omega$-cpo `Set.Iio (Cardinal.aleph 1).ord`, a map into `Bool` endowed with the
indiscrete topology preserves countable monotone suprema yet is not eventually constant. -/
theorem exists_not_eventually_const_of_not_metrizableSpace :
    ∃ (I : Type 1) (_ : PartialOrder I) (M : Type 0) (tM : TopologicalSpace M),
      IsKappaLong (Cardinal.aleph0 : Cardinal.{0}) I ∧ IsOmegaCpo I ∧
      ¬ @TopologicalSpace.MetrizableSpace M tM ∧
      ∃ f : I → M,
        (∀ (α : ℕ → I), Monotone α → ∀ γ : I, IsLUB (Set.range α) γ →
          @Tendsto _ _ (f ∘ α) atTop (@nhds M tM (f γ))) ∧
        ∀ α₀ : I, ∃ β ≥ α₀, f β ≠ f α₀ := by
  let I := Set.Iio (Cardinal.aleph.{0} 1).ord
  refine ⟨I, inferInstance, Bool, ⊤, isKappaLong_aleph0_Iio_ord_aleph_one,
    isOmegaCpo_Iio_ord_aleph_one, ?_, ?_⟩
  · intro hm
    have ht2 : @T2Space Bool ⊤ := @TopologicalSpace.t2Space_of_metrizableSpace Bool ⊤ hm
    have hne : (true : Bool) ≠ false := by decide
    obtain ⟨U, V, hU, hV, htrue, hfalse, hdisj⟩ := @t2_separation Bool ⊤ ht2 true false hne
    have hU_univ : U = Set.univ := by
      rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
      · exact False.elim htrue
      · rfl
    have hV_univ : V = Set.univ := by
      rcases (TopologicalSpace.isOpen_top_iff V).mp hV with rfl | rfl
      · exact False.elim hfalse
      · rfl
    subst hU_univ hV_univ
    exact hdisj.notMem_of_mem_left (a := true) trivial trivial
  · classical
    let f : I → Bool := fun α ↦ decide (Order.IsSuccPrelimit α.val)
    refine ⟨f, fun α _ γ _ ↦ ?_, fun α₀ ↦ ?_⟩
    · rw [nhds_top]
      exact tendsto_top
    · have hlim : Order.IsSuccLimit (Cardinal.aleph.{0} 1).ord :=
        Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
      by_cases hpre : Order.IsSuccPrelimit α₀.val
      · refine ⟨⟨α₀.val + 1, hlim.add_one_lt α₀.property⟩, (Order.lt_succ α₀.val).le, ?_⟩
        have hnot : ¬ Order.IsSuccPrelimit (α₀.val + 1) := by
          rw [← Order.succ_eq_add_one]
          exact Order.not_isSuccPrelimit_succ α₀.val
        simp [f, hpre, hnot]
      · have hω : α₀.val + Ordinal.omega0 < (Cardinal.aleph.{0} 1).ord := by
          rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
          have hcard : α₀.val.card ≤ ℵ₀ := by
            rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord]
            exact α₀.property
          calc α₀.val.card + ℵ₀ ≤ ℵ₀ + ℵ₀ := add_le_add_left hcard ℵ₀
            _ = ℵ₀ := Cardinal.add_eq_self le_rfl
            _ < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
        refine ⟨⟨α₀.val + Ordinal.omega0, hω⟩, (le_self_add : α₀.val ≤ α₀.val + Ordinal.omega0), ?_⟩
        have hlim' : Order.IsSuccPrelimit (α₀.val + Ordinal.omega0) :=
          (Ordinal.isSuccLimit_add α₀.val Ordinal.isSuccLimit_omega0).isSuccPrelimit
        simp [f, hpre, hlim']

end Witnesses

end Order
