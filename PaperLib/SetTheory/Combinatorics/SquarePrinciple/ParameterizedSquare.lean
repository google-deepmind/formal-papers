module

public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples

import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquare
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Iterated Cardinal Successors and Parameterized Square $\square_\lambda(\sqsubseteq \chi)$

This module develops the theory (under standard Lean axioms) of iterated cardinal successors
`(Order.succ)^[n] κ`, full-domain coherent $\Box_\lambda$-sequences below `(Order.succ λ).ord`, and
the Brodsky--Rinot parameterized square principle $\square_\lambda(\sqsubseteq \chi)$
(`PaperLib.Cardinal.HasSquareSub`):

1. **Iterated cardinal successors (`(Order.succ)^[n] κ`)**: unfolding, monotonicity, strict growth,
   regularity preservation, and closed-form evaluation on the $\aleph$-hierarchy
   (`PaperLib.Cardinal.iterate_succ_aleph`, `PaperLib.Cardinal.iterate_succ_aleph0`).
2. **Cofinal fundamental clubs (`PaperLib.Ordinal.exists_club_subset_Iio_ord_cof`)**: every limit
   ordinal `α` admits a closed unbounded subset `S ⊆ Set.Iio α` of exact order type `α.cof.ord`
   whose limit points `β < α` all satisfy `β.cof < α.cof`.
3. **Full-domain coherence for $\Box_\lambda$**
   (`PaperLib.Cardinal.hasSquare_iff_forall_lt_ord_succ`): equivalence between
   `Cardinal.HasSquare lam` on `(lam.ord, (Order.succ lam).ord)` and coherent club sequences
   defined at all limit ordinals `< (Order.succ lam).ord`.
4. **Parameterized square $\square_\lambda(\sqsubseteq \chi)$**
   (`PaperLib.Cardinal.IsSquareSubSeq`, `PaperLib.Cardinal.HasSquareSub`): monotonicity in `χ`,
   equivalence $\square_\lambda(\sqsubseteq \aleph_0) \iff \Box_\lambda$, unconditional
   $\mathrm{ZFC}$ witnesses $\Box_{\aleph_0}$ (`PaperLib.Cardinal.hasSquare_aleph0`) and
   $\square_\lambda(\sqsubseteq \lambda)$ (`PaperLib.Cardinal.hasSquareSub_self`), constructibility
   consequences under $V = L$, and unconditional positive and negative witnesses on
   `PaperLib.Cardinal.IsSquareSubSeq`.

## Main declarations
* `PaperLib.Cardinal.iterate_succ_zero`, `PaperLib.Cardinal.iterate_succ_succ_apply`,
  `PaperLib.Cardinal.iterate_succ_add_apply`, `PaperLib.Cardinal.le_iterate_succ`,
  `PaperLib.Cardinal.lt_iterate_succ_of_pos`, `PaperLib.Cardinal.iterate_succ_strictMono`,
  `PaperLib.Cardinal.iterate_succ_strictMono_left`,
  `PaperLib.Cardinal.iterate_succ_lt_iterate_succ_iff`,
  `PaperLib.Cardinal.iterate_succ_le_iterate_succ_iff`,
  `PaperLib.Cardinal.aleph0_le_iterate_succ`,
  `PaperLib.Cardinal.aleph0_lt_iterate_succ_of_pos`, `PaperLib.Cardinal.iterate_succ_aleph`,
  `PaperLib.Cardinal.iterate_succ_aleph0`, `PaperLib.Cardinal.isRegular_iterate_succ_of_pos`,
  `PaperLib.Cardinal.isRegular_iterate_succ`.
* `PaperLib.Ordinal.exists_club_subset_Iio_ord_cof`.
* `PaperLib.Cardinal.hasSquare_iff_forall_lt_ord_succ`,
  `PaperLib.Cardinal.HasSquare.exists_full_club_seq`, `PaperLib.Cardinal.hasSquare_aleph0`.
* `PaperLib.Cardinal.IsSquareSubSeq`, `PaperLib.Cardinal.HasSquareSub`,
  `PaperLib.Cardinal.hasSquareSub_iff_of_aleph0_le`, `PaperLib.Cardinal.hasSquareSub_iff_Ioo`,
  `PaperLib.Cardinal.HasSquareSub.mono_right`,
  `PaperLib.Cardinal.hasSquareSub_aleph0_iff_hasSquare`,
  `PaperLib.Cardinal.hasSquareSub_of_le_aleph0_iff_hasSquare`,
  `PaperLib.Cardinal.HasSquare.hasSquareSub`, `PaperLib.Cardinal.hasSquareSub_aleph0_left`,
  `PaperLib.Cardinal.hasSquareSub_self`, `PaperLib.Cardinal.hasSquareSub_of_le`,
  `PaperLib.Cardinal.hasSquareSub_of_succ_le`, `PaperLib.Cardinal.hasSquareSub_natCast`,
  `PaperLib.Cardinal.isSquareSubSeq_zero_empty`,
  `PaperLib.Cardinal.not_isSquareSubSeq_aleph0_empty`,
  `PaperLib.Cardinal.not_isSquareSubSeq_aleph_one_Iio`,
  `PaperLib.Cardinal.not_hasSquareSub_aleph0_of_not_hasSquare`.
* `PaperLib.ZFSet.hasSquare_of_constructibleClass_eq_univ'`,
  `PaperLib.ZFSet.hasSquareSub_of_constructibleClass_eq_univ`.

## References

* Lorenzo Notaro, *Ladders and Squares*, arXiv:2505.00414 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped Cardinal Ordinal
open Order

/-! ### 1. Iterated Cardinal Successors -/

namespace PaperLib.Cardinal

open _root_.Cardinal

/-- Zero-fold iterated cardinal successor fixes `κ`. -/
theorem iterate_succ_zero (κ : Cardinal.{u}) : (Order.succ)^[0] κ = κ := rfl

/-- `(n + 1)`-fold iterated cardinal successor applies `Order.succ` after `n` steps. -/
theorem iterate_succ_succ_apply (n : ℕ) (κ : Cardinal.{u}) :
    (Order.succ)^[n + 1] κ = Order.succ ((Order.succ)^[n] κ) :=
  Function.iterate_succ_apply' Order.succ n κ

/-- Addition law `(Order.succ)^[m + n] κ = (Order.succ)^[m] ((Order.succ)^[n] κ)` for iterated
cardinal successors. -/
theorem iterate_succ_add_apply (m n : ℕ) (κ : Cardinal.{u}) :
    (Order.succ)^[m + n] κ = (Order.succ)^[m] ((Order.succ)^[n] κ) :=
  Function.iterate_add_apply Order.succ m n κ

/-- Every cardinal lies less than or equal to its `n`-fold successor `(Order.succ)^[n] κ`. -/
theorem le_iterate_succ (n : ℕ) (κ : Cardinal.{u}) : κ ≤ (Order.succ)^[n] κ :=
  Order.le_succ_iterate n κ

/-- For `0 < n`, `κ` is strictly less than `(Order.succ)^[n] κ`. -/
theorem lt_iterate_succ_of_pos {n : ℕ} (hn : 0 < n) (κ : Cardinal.{u}) :
    κ < (Order.succ)^[n] κ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_succ_apply]
  exact (le_iterate_succ m κ).trans_lt (Order.lt_succ _)

/-- For each `n : ℕ`, `κ ↦ (Order.succ)^[n] κ` is strictly monotone on `Cardinal.{u}`. -/
theorem iterate_succ_strictMono (n : ℕ) :
    StrictMono ((Order.succ : Cardinal.{u} → Cardinal.{u})^[n]) :=
  Order.succ_strictMono.iterate n

/-- For each `κ : Cardinal.{u}`, `n ↦ (Order.succ)^[n] κ` is strictly monotone in `n : ℕ`. -/
theorem iterate_succ_strictMono_left (κ : Cardinal.{u}) :
    StrictMono (fun n : ℕ ↦ (Order.succ)^[n] κ) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [iterate_succ_succ_apply]
    exact Order.lt_succ _

/-- Comparing iterated successors of a fixed cardinal `κ` reduces to comparing exponents. -/
@[simp]
theorem iterate_succ_lt_iterate_succ_iff {m n : ℕ} {κ : Cardinal.{u}} :
    (Order.succ)^[m] κ < (Order.succ)^[n] κ ↔ m < n :=
  (iterate_succ_strictMono_left κ).lt_iff_lt

/-- Non-strict comparison of iterated successors of a fixed cardinal `κ`. -/
@[simp]
theorem iterate_succ_le_iterate_succ_iff {m n : ℕ} {κ : Cardinal.{u}} :
    (Order.succ)^[m] κ ≤ (Order.succ)^[n] κ ↔ m ≤ n :=
  (iterate_succ_strictMono_left κ).le_iff_le

/-- Iterated successors of an infinite cardinal remain infinite. -/
theorem aleph0_le_iterate_succ (n : ℕ) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ℵ₀ ≤ (Order.succ)^[n] κ :=
  hκ.trans (le_iterate_succ n κ)

/-- Positive iterated successors of an infinite cardinal are uncountable (`ℵ₀ < κ^{+n}`). -/
theorem aleph0_lt_iterate_succ_of_pos {n : ℕ} (hn : 0 < n) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ℵ₀ < (Order.succ)^[n] κ :=
  hκ.trans_lt (lt_iterate_succ_of_pos hn κ)

/-- Closed form of `(Order.succ)^[n]` on `Cardinal.aleph α`. -/
@[simp]
theorem iterate_succ_aleph (α : Ordinal.{u}) (n : ℕ) :
    (Order.succ)^[n] (aleph α) = aleph (α + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_succ_apply, ih, succ_aleph, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Closed form of `(Order.succ)^[n]` starting at `ℵ₀`: `(Order.succ)^[n] ℵ₀ = ℵ_ n`. -/
@[simp]
theorem iterate_succ_aleph0 (n : ℕ) :
    (Order.succ)^[n] (ℵ₀ : Cardinal.{u}) = aleph (n : Ordinal.{u}) := by
  rw [← aleph_zero, iterate_succ_aleph, zero_add]

/-- Every positive iterated successor `(Order.succ)^[n] κ` (`0 < n`) of an infinite cardinal `κ`
is regular, even when `κ` itself is singular. -/
theorem isRegular_iterate_succ_of_pos {n : ℕ} (hn : 0 < n) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ((Order.succ)^[n] κ).IsRegular := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_succ_apply]
  exact isRegular_succ (aleph0_le_iterate_succ m hκ)

/-- Iterated successors of a regular cardinal `κ` are regular for all `n : ℕ`. -/
theorem isRegular_iterate_succ (n : ℕ) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ((Order.succ)^[n] κ).IsRegular := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hκ
  · exact isRegular_iterate_succ_of_pos hn hκ.aleph0_le

end PaperLib.Cardinal

/-! ### 2. Cofinal Fundamental Clubs of Exact Order Type `α.cof.ord` -/

namespace PaperLib.Ordinal

open _root_.Ordinal

/-- Every limit ordinal `α` admits a closed unbounded subset `S ⊆ Set.Iio α` of exact order type
`α.cof.ord` such that every limit point `β < α` of `S` satisfies `β.cof < α.cof`. -/
theorem exists_club_subset_Iio_ord_cof {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    ∃ S : Set Ordinal.{u},
      S ⊆ Set.Iio α ∧
      (∀ ξ < α, ∃ η ∈ S, ξ ≤ η) ∧
      (∀ β < α, IsLimitPoint S β → β ∈ S) ∧
      Ordinal.type (· < · : S → S → Prop) = Ordinal.lift.{u + 1} α.cof.ord ∧
      ∀ β < α, IsLimitPoint S β → β.cof < α.cof := by
  classical
  set lam : Ordinal.{u} := α.cof.ord
  have hωcof : ℵ₀ ≤ α.cof := aleph0_le_cof_iff.mpr (one_lt_cof_iff.mpr hα)
  have hlamLim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hωcof
  obtain ⟨f, hf⟩ := exists_isFundamentalSeq (o := α) (a := lam) rfl
  let iioStep : ∀ {a b c : Ordinal.{u}}, a ∈ Set.Iio b → b ∈ Set.Iio c → a ∈ Set.Iio c :=
    fun h1 h2 ↦ Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp h1) (Set.mem_Iio.mp h2))
  let g : Set.Iio lam → Ordinal.{u} := fun i ↦
    ⨆ j : Set.Iio i.val, ((f ⟨j.val, iioStep j.property i.property⟩).val + 1)
  have hg_le_f : ∀ i : Set.Iio lam, g i ≤ (f i).val := fun i ↦ by
    rw [Ordinal.iSup_le_iff]
    intro j
    exact Order.add_one_le_of_lt (hf.strictMono (show
        (⟨j.val, iioStep j.property i.property⟩ : Set.Iio lam) < i
      from Set.mem_Iio.mp j.property))
  have hg_lt_α : ∀ i : Set.Iio lam, g i < α :=
    fun i ↦ (hg_le_f i).trans_lt (Set.mem_Iio.mp (f i).property)
  have hg_strict : StrictMono g := fun i₁ i₂ h12 ↦ by
    have hlt : i₁.val ∈ Set.Iio i₂.val := Set.mem_Iio.mpr h12
    have hstep : (f i₁).val + 1 ≤ g i₂ :=
      Ordinal.le_iSup (fun j : Set.Iio i₂.val ↦
          (f ⟨j.val, iioStep j.property i₂.property⟩).val + 1) ⟨i₁.val, hlt⟩
    exact (hg_le_f i₁).trans_lt ((lt_add_one (f i₁).val).trans_le hstep)
  let S : Set Ordinal.{u} := Set.range g
  have hS_sub : S ⊆ Set.Iio α := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_Iio.mpr (hg_lt_α i)
  have hS_unb : ∀ ξ < α, ∃ η ∈ S, ξ ≤ η := fun ξ hξ ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hf.isCofinal_range ⟨ξ, Set.mem_Iio.mpr hξ⟩
    have hi1 : i.val + 1 < lam := hlamLim.add_one_lt (Set.mem_Iio.mp i.property)
    have hi1' : i.val + 1 ∈ Set.Iio lam := Set.mem_Iio.mpr hi1
    have hstep : (f i).val + 1 ≤ g ⟨i.val + 1, hi1'⟩ :=
      Ordinal.le_iSup (fun j : Set.Iio (i.val + 1) ↦ (f ⟨j.val, iioStep j.property hi1'⟩).val + 1)
        ⟨i.val, Set.mem_Iio.mpr (lt_add_one i.val)⟩
    exact ⟨g ⟨i.val + 1, hi1'⟩, ⟨⟨i.val + 1, hi1'⟩, rfl⟩,
      (show ξ ≤ (f i).val from hle).trans ((lt_add_one _).le.trans hstep)⟩
  have hLim_char : ∀ β < α, IsLimitPoint S β →
      ∃ (k : Ordinal.{u}) (hk : k ∈ Set.Iio lam), Order.IsSuccLimit k ∧ g ⟨k, hk⟩ = β := by
    intro β hβα hLim
    obtain ⟨hβ0, hβacc⟩ := isLimitPoint_iff.mp hLim
    let U : Set Ordinal.{u} := {k : Ordinal.{u} | ∃ hk : k ∈ Set.Iio lam, β ≤ g ⟨k, hk⟩}
    have hU_ne : U.Nonempty := by
      obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hS_unb β hβα
      exact ⟨i.val, i.property, hle⟩
    let k : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) U hU_ne
    obtain ⟨hk, hβgk⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) U hU_ne
    have hk_min : ∀ (j : Ordinal.{u}) (hjk : j < k),
        g ⟨j, iioStep (Set.mem_Iio.mpr hjk) hk⟩ < β := fun j hjk ↦
      lt_of_not_ge fun hge ↦
        WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) U
          ⟨iioStep (Set.mem_Iio.mpr hjk) hk, hge⟩ hjk
    have hk_lim : Order.IsSuccLimit k := by
      rcases zero_or_succ_or_isSuccLimit k with hk0 | ⟨m, hkm⟩ | hkl
      · exfalso
        have hg0 : g ⟨0, hk0 ▸ hk⟩ = 0 := by
          rw [Ordinal.iSup_eq_zero_iff]
          intro j
          exact (not_lt_of_ge zero_le (Set.mem_Iio.mp j.property)).elim
        have hβle0 : β ≤ 0 := by
          have h1 : (⟨k, hk⟩ : Set.Iio lam) = ⟨0, hk0 ▸ hk⟩ := Subtype.ext hk0
          rwa [h1, hg0] at hβgk
        exact hβ0.not_ge hβle0
      · exfalso
        have hmk : m < k := hkm ▸ Order.lt_succ m
        have hgm : g ⟨m, iioStep (Set.mem_Iio.mpr hmk) hk⟩ < β := hk_min m hmk
        obtain ⟨η, ⟨r, rfl⟩, hmr, hrβ⟩ := hβacc (g ⟨m, iioStep (Set.mem_Iio.mpr hmk) hk⟩) hgm
        have hmr' : m < r.val := hg_strict.lt_iff_lt.mp hmr
        have hkr : k ≤ r.val := hkm ▸ Order.succ_le_of_lt hmr'
        have hgkr : g ⟨k, hk⟩ ≤ g r := hg_strict.monotone hkr
        exact (hβgk.trans hgkr).not_gt hrβ
      · exact hkl
    have hgk_le : g ⟨k, hk⟩ ≤ β := by
      rw [Ordinal.iSup_le_iff]
      intro j
      have hj1 : j.val + 1 < k := hk_lim.add_one_lt (Set.mem_Iio.mp j.property)
      have hj1' : j.val + 1 ∈ Set.Iio k := Set.mem_Iio.mpr hj1
      have hstep : (f ⟨j.val, iioStep j.property hk⟩).val + 1 ≤ g ⟨j.val + 1, iioStep hj1' hk⟩ :=
        Ordinal.le_iSup (fun r : Set.Iio (j.val + 1) ↦
          (f ⟨r.val, iioStep r.property (iioStep hj1' hk)⟩).val + 1)
          ⟨j.val, Set.mem_Iio.mpr (lt_add_one j.val)⟩
      exact hstep.trans (hk_min (j.val + 1) hj1).le
    exact ⟨k, hk, hk_lim, le_antisymm hgk_le hβgk⟩
  have hS_cl : ∀ β < α, IsLimitPoint S β → β ∈ S := fun β hβα hLim ↦ by
    obtain ⟨k, hk, _, hEq⟩ := hLim_char β hβα hLim
    exact ⟨⟨k, hk⟩, hEq⟩
  have hS_otp : Ordinal.type (· < · : S → S → Prop) = Ordinal.lift.{u + 1} lam := by
    let φ : Set.Iio lam → S := fun i ↦ ⟨g i, i, rfl⟩
    have hφSurj : Function.Surjective φ := by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
    let iso : (· < · : Set.Iio lam → Set.Iio lam → Prop) ≃r (· < · : S → S → Prop) :=
      RelIso.ofSurjective ⟨⟨φ, fun i j h ↦ hg_strict.injective (congrArg (fun z : S ↦ z.val) h)⟩,
        hg_strict.lt_iff_lt⟩ hφSurj
    have hq : Ordinal.type (· < · : S → S → Prop) =
        Ordinal.type (· < · : Set.Iio lam → Set.Iio lam → Prop) := Quotient.sound ⟨iso.symm⟩
    rw [hq, Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  refine ⟨S, hS_sub, hS_unb, hS_cl, hS_otp, fun β hβα hLim ↦ ?_⟩
  obtain ⟨k, hk, hkLim, hEq⟩ := hLim_char β hβα hLim
  let ψ : k.ToType → β.ToType := fun x ↦
    let j := (Ordinal.ToType.mk (o := k)).symm x
    Ordinal.ToType.mk ⟨g ⟨j.val, iioStep j.property hk⟩, Set.mem_Iio.mpr
      (hEq ▸ hg_strict (show (⟨j.val, iioStep j.property hk⟩ : Set.Iio lam) < ⟨k, hk⟩
        from Set.mem_Iio.mp j.property))⟩
  have hψ_cof : IsCofinal (Set.range ψ) := by
    intro y
    let ξ := ((Ordinal.ToType.mk (o := β)).symm y).val
    have hξβ : ξ < β := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := β)).symm y).property
    have hnot : ¬ g ⟨k, hk⟩ ≤ ξ := (hEq ▸ hξβ).not_ge
    rw [Ordinal.iSup_le_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hj1 : j.val + 1 < k := hkLim.add_one_lt (Set.mem_Iio.mp j.property)
    have hj1' : j.val + 1 ∈ Set.Iio k := Set.mem_Iio.mpr hj1
    have hstep : (f ⟨j.val, iioStep j.property hk⟩).val + 1 ≤ g ⟨j.val + 1, iioStep hj1' hk⟩ :=
      Ordinal.le_iSup (fun r : Set.Iio (j.val + 1) ↦
        (f ⟨r.val, iioStep r.property (iioStep hj1' hk)⟩).val + 1)
        ⟨j.val, Set.mem_Iio.mpr (lt_add_one j.val)⟩
    let x : k.ToType := Ordinal.ToType.mk ⟨j.val + 1, hj1'⟩
    refine ⟨ψ x, ⟨x, rfl⟩, ?_⟩
    rw [← (Ordinal.ToType.mk (o := β)).symm.le_iff_le, ← Subtype.coe_le_coe]
    simpa [ψ, x, ξ] using hj.le.trans hstep
  have hcof_le : β.cof ≤ k.card := by
    rw [← Ordinal.cof_toType β]
    calc Order.cof β.ToType
      _ ≤ #(Set.range ψ) := Order.cof_le hψ_cof
      _ ≤ #k.ToType := Cardinal.mk_range_le
      _ = k.card := Cardinal.mk_toType k
  exact hcof_le.trans_lt (Cardinal.lt_ord.mp (Set.mem_Iio.mp hk))

end PaperLib.Ordinal

/-! ### 3. Full-Domain Coherence for $\Box_\lambda$ -/

namespace PaperLib.Cardinal

open _root_.Cardinal PaperLib.Ordinal

/-- **Full-Domain Coherence for $\Box_\lambda$**: `Cardinal.HasSquare lam` holds if and only if
there exists a sequence `C : Ordinal.{u} → Set Ordinal.{u}` assigning a coherent club of order
type at most `lam.ord` to *every* limit ordinal `α < (Order.succ lam).ord` (including limit
ordinals `α ≤ lam.ord`). -/
theorem hasSquare_iff_forall_lt_ord_succ {lam : Cardinal.{u}} :
    HasSquare lam ↔
      ∃ C : Ordinal.{u} → Set Ordinal.{u},
        ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α →
          C α ⊆ Set.Iio α ∧
          (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
          (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
          Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
          ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β := by
  classical
  rw [hasSquare_iff]
  refine ⟨fun ⟨C', hC'⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨C, fun α _ h2 hlim ↦ hC α h2 hlim⟩⟩
  let C : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if α ≤ lam.ord then Set.Iio α else C' α ∩ Set.Ioi lam.ord
  refine ⟨C, fun α hα hlim ↦ ?_⟩
  by_cases hle : α ≤ lam.ord
  · have hCα : C α = Set.Iio α := by simp only [C, hle, ↓reduceIte]
    rw [hCα]
    refine ⟨Set.Subset.rfl, fun ξ hξ ↦ ⟨ξ, hξ, le_rfl⟩, fun β hβ _ ↦ hβ,
      (Ordinal.type_lt_le_lift_of_subset_Iio Set.Subset.rfl).trans (Ordinal.lift_le.mpr hle),
      fun β hβα _ ↦ ?_⟩
    have hCβ : C β = Set.Iio β := by simp only [C, hβα.le.trans hle, ↓reduceIte]
    rw [hCβ]
    ext x
    simp only [Set.mem_Iio, Set.mem_inter_iff]
    exact ⟨fun hxβ ↦ ⟨lt_trans hxβ hβα, hxβ⟩, fun h ↦ h.2⟩
  · have hgt : lam.ord < α := lt_of_not_ge hle
    have hCα : C α = C' α ∩ Set.Ioi lam.ord := by simp only [C, hle, ↓reduceIte]
    obtain ⟨hsub, hunb, hcl, hotp, hcoh⟩ := hC' α hgt hα hlim
    rw [hCα]
    have hEmb : (· < · : ↥(C' α ∩ Set.Ioi lam.ord) → _ → Prop) ↪r
        (· < · : C' α → C' α → Prop) :=
      ⟨⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ h ↦ Subtype.ext (congrArg
          (fun z : C' α ↦ z.val) h)⟩, Iff.rfl⟩
    refine ⟨fun _ hx ↦ hsub hx.1, ?_, ?_, (Ordinal.type_le_iff'.mpr ⟨hEmb⟩).trans hotp, ?_⟩
    · intro ξ hξ
      have hmax : max ξ (lam.ord + 1) < α := max_lt hξ (hlim.add_one_lt hgt)
      obtain ⟨η, hηC', hle'⟩ := hunb (max ξ (lam.ord + 1)) hmax
      exact ⟨η, ⟨hηC', (lt_add_one lam.ord).trans_le ((le_max_right _ _).trans hle')⟩,
        (le_max_left _ _).trans hle'⟩
    · intro β hβα hβlim
      obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
      obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
      have hLim' : Ordinal.IsLimitPoint (C' α) β := Ordinal.isLimitPoint_iff.mpr
        ⟨hβ0, fun ξ hξ ↦ let ⟨η, hη, h1, h2⟩ := hβacc ξ hξ; ⟨η, hη.1, h1, h2⟩⟩
      exact ⟨hcl β hβα hLim', hη₀.2.trans hη₀β⟩
    · intro β hβα hβlim
      obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
      obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
      have hgtβ : lam.ord < β := hη₀.2.trans hη₀β
      have hLim' : Ordinal.IsLimitPoint (C' α) β := Ordinal.isLimitPoint_iff.mpr
        ⟨hβ0, fun ξ hξ ↦ let ⟨η, hη, h1, h2⟩ := hβacc ξ hξ; ⟨η, hη.1, h1, h2⟩⟩
      have hCβ : C β = C' β ∩ Set.Ioi lam.ord := by simp only [C, not_le_of_gt hgtβ, ↓reduceIte]
      rw [hCβ, hcoh β hβα hLim']
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
      tauto

/-- Extracting a full-domain coherent club sequence on all limit ordinals `< (Order.succ lam).ord`
from `Cardinal.HasSquare lam`. -/
theorem HasSquare.exists_full_club_seq {lam : Cardinal.{u}} (h : HasSquare lam) :
    ∃ C : Ordinal.{u} → Set Ordinal.{u},
      ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α →
        C α ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β :=
  hasSquare_iff_forall_lt_ord_succ.mp h

/-- **Unconditional $\mathrm{ZFC}$ Square at $\aleph_0$**: $\Box_{\aleph_0}$ holds in
$\mathrm{ZFC}$ without extra set-theoretic hypotheses, since every countable limit ordinal has a
cofinal $\omega$-sequence with no limit points below it. -/
theorem hasSquare_aleph0 : HasSquare (ℵ₀ : Cardinal.{u}) := by
  classical
  have hEx : ∀ α : Ordinal.{u}, Order.IsSuccLimit α →
      ∃ S : Set Ordinal.{u},
        S ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ S, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint S β → β ∈ S) ∧
        Ordinal.type (· < · : S → S → Prop) = Ordinal.lift.{u + 1} α.cof.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint S β → β.cof < α.cof :=
    fun _ hlim ↦ Ordinal.exists_club_subset_Iio_ord_cof hlim
  let C : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if hlim : Order.IsSuccLimit α then Classical.choose (hEx α hlim) else ∅
  refine hasSquare_iff.mpr ⟨C, fun α _ hα hlim ↦ ?_⟩
  have hCα : C α = Classical.choose (hEx α hlim) := by simp only [C, hlim, ↓reduceDIte]
  obtain ⟨hsub, hunb, hcl, hotp, hcf⟩ := Classical.choose_spec (hEx α hlim)
  have hαω1 : α < ω₁ := by simpa [succ_aleph0] using hα
  have hcofα : α.cof = ℵ₀ := Ordinal.cof_eq_aleph0_of_isSuccLimit hlim hαω1
  rw [hCα]
  refine ⟨hsub, hunb, hcl, ?_, fun β hβα hβlim ↦ ?_⟩
  · rw [hotp, hcofα]
  · exfalso
    have h1 : β.cof < ℵ₀ := hcofα ▸ hcf β hβα hβlim
    have h2 : ℵ₀ ≤ β.cof := Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr hβlim.isSuccLimit)
    exact h1.not_ge h2

/-! ### 4. The Parameterized Square Principle $\square_\lambda(\sqsubseteq \chi)$ -/

/-- `IsSquareSubSeq lam χ C` asserts that `C : Ordinal.{u} → Set Ordinal.{u}` is a
$\square_\lambda(\sqsubseteq \chi)$-sequence: for every limit ordinal `α < (Order.succ lam).ord`
with `χ ≤ α.cof`, `C α` is a closed unbounded subset of `α` of order type at most `lam.ord`,
coherent at every limit point `β < α` of `C α` satisfying `χ ≤ β.cof`. -/
def IsSquareSubSeq (lam χ : Cardinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) : Prop :=
  ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
    C α ⊆ Set.Iio α ∧
    (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
    (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
    Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
    ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β

theorem isSquareSubSeq_def (lam χ : Cardinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) :
    IsSquareSubSeq lam χ C =
      (∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
        C α ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β) := by
  unfold IsSquareSubSeq
  rfl

@[grind =]
theorem isSquareSubSeq_iff {lam χ : Cardinal.{u}} {C : Ordinal.{u} → Set Ordinal.{u}} :
    IsSquareSubSeq lam χ C ↔
      ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
        C α ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
        Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β := by
  rw [isSquareSubSeq_def]

/-- Positive witness for `IsSquareSubSeq`: the empty sequence witnesses
`IsSquareSubSeq 0 ℵ₀ (fun _ ↦ ∅)`. -/
theorem isSquareSubSeq_zero_empty :
    IsSquareSubSeq (0 : Cardinal.{u}) ℵ₀ (fun _ ↦ ∅) := by
  intro α hα hlim _
  have hsucc : Order.succ (0 : Cardinal.{u}) = 1 := by
    refine le_antisymm (Order.succ_le_of_lt zero_lt_one) ?_
    have hlt : Order.succ (0 : Cardinal.{u}) < ℵ₀ :=
      isSuccLimit_aleph0.succ_lt aleph0_pos
    obtain ⟨m, hm⟩ := lt_aleph0.mp hlt
    have hm0 : 1 ≤ m := by
      by_contra hm0
      have hmEq : m = 0 := by omega
      rw [hmEq, Nat.cast_zero] at hm
      exact (Order.lt_succ (0 : Cardinal.{u})).ne' hm
    rw [hm]
    exact_mod_cast hm0
  rw [hsucc, ord_one] at hα
  have hα0 : α = 0 := by simpa using hα
  exact (hlim.ne_bot hα0).elim

/-- Negative witness for `IsSquareSubSeq`: the constantly empty sequence fails
`IsSquareSubSeq ℵ₀ ℵ₀` at `α = ω`. -/
theorem not_isSquareSubSeq_aleph0_empty :
    ¬ IsSquareSubSeq (ℵ₀ : Cardinal.{u}) ℵ₀ (fun _ ↦ ∅) := by
  intro h
  have hω : Ordinal.omega0 < (Order.succ (ℵ₀ : Cardinal.{u})).ord := by
    simp [succ_aleph0]
  obtain ⟨_, hunb, _, _, _⟩ :=
    h Ordinal.omega0 hω Ordinal.isSuccLimit_omega0 (by simp)
  obtain ⟨η, hη, _⟩ := hunb 0 Ordinal.omega0_pos
  exact hη

/-- Non-trivial negative witness for `IsSquareSubSeq`: the full initial-segment assignment
`α ↦ Set.Iio α` is a coherent club at every limit ordinal yet fails `IsSquareSubSeq ℵ₁ ℵ₁`
because `Set.Iio (ω₁ + ω₁)` has order type `ω₁ + ω₁ > ω₁`. -/
theorem not_isSquareSubSeq_aleph_one_Iio :
    ¬ IsSquareSubSeq (ℵ₁ : Cardinal.{u}) ℵ₁ (fun α ↦ Set.Iio α) := by
  intro h
  let α : Ordinal.{u} := ω₁ + ω₁
  have hsucc : Order.succ (ℵ₁ : Cardinal.{u}) = aleph 2 := by
    rw [show (ℵ₁ : Cardinal.{u}) = aleph 1 from rfl, succ_aleph]
    norm_num
  have hα_lt : α < (Order.succ (ℵ₁ : Cardinal.{u})).ord := by
    rw [hsucc, Cardinal.lt_ord]
    have hcard : α.card = ℵ₁ := by
      rw [Ordinal.card_add, Ordinal.card_omega, add_eq_self (aleph0_le_aleph 1)]
    rw [hcard, aleph_lt_aleph]
    norm_num
  have hα_lim : Order.IsSuccLimit α :=
    Ordinal.isSuccLimit_add ω₁ (isSuccLimit_omega 1)
  have hα_cof : (ℵ₁ : Cardinal.{u}) ≤ α.cof := by
    rw [Ordinal.cof_add _ (isSuccLimit_omega 1).ne_bot, cof_omega_one]
  obtain ⟨_, _, _, hotp, _⟩ := h α hα_lt hα_lim hα_cof
  have htype : Ordinal.type (· < · : Set.Iio α → Set.Iio α → Prop) = Ordinal.lift.{u + 1} α := by
    rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  rw [htype, ord_aleph, Ordinal.lift_le] at hotp
  have hgt : ω₁ < α := lt_add_of_pos_right ω₁ (Ordinal.omega_pos 1)
  exact hgt.not_ge hotp

/-- **Brodsky--Rinot Parameterized Square Principle $\square_\lambda(\sqsubseteq \chi)$**:
there exists a sequence `C : Ordinal.{u} → Set Ordinal.{u}` assigning to every limit ordinal
`α < (Order.succ lam).ord` with `χ ≤ α.cof` a closed unbounded subset `C α ⊆ Set.Iio α` of order
type at most `lam.ord`, coherent at every limit point `β < α` of `C α` satisfying `χ ≤ β.cof`. -/
def HasSquareSub (lam χ : Cardinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → Set Ordinal.{u},
    ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
      C α ⊆ Set.Iio α ∧
      (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
      (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
      Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
      ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β

theorem hasSquareSub_def (lam χ : Cardinal.{u}) :
    HasSquareSub lam χ =
      (∃ C : Ordinal.{u} → Set Ordinal.{u},
        ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
          C α ⊆ Set.Iio α ∧
          (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
          (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
          Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
          ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β) := by
  unfold HasSquareSub
  rfl

@[grind =]
theorem hasSquareSub_iff {lam χ : Cardinal.{u}} :
    HasSquareSub lam χ ↔
      ∃ C : Ordinal.{u} → Set Ordinal.{u},
        ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → Order.IsSuccLimit α → χ ≤ α.cof →
          C α ⊆ Set.Iio α ∧
          (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
          (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
          Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
          ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β := by
  rw [hasSquareSub_def]

/-- Reformulation of `HasSquareSub` via `IsSquareSubSeq`. -/
theorem hasSquareSub_iff_exists_isSquareSubSeq {lam χ : Cardinal.{u}} :
    HasSquareSub lam χ ↔ ∃ C : Ordinal.{u} → Set Ordinal.{u}, IsSquareSubSeq lam χ C := by
  rw [hasSquareSub_iff]
  simp only [isSquareSubSeq_iff]

/-- When `ℵ₀ ≤ χ`, the condition `χ ≤ α.cof` automatically entails `Order.IsSuccLimit α`, matching
the unguarded textbook presentation of $\square_\lambda(\sqsubseteq \chi)$ for infinite `χ`. -/
theorem hasSquareSub_iff_of_aleph0_le {lam χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) :
    HasSquareSub lam χ ↔
      ∃ C : Ordinal.{u} → Set Ordinal.{u},
        ∀ α : Ordinal.{u}, α < (Order.succ lam).ord → χ ≤ α.cof →
          C α ⊆ Set.Iio α ∧
          (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
          (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
          Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
          ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β := by
  rw [hasSquareSub_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun α hα hcof ↦
      hC α hα (Ordinal.one_lt_cof_iff.mp (Ordinal.aleph0_le_cof_iff.mp (hχ.trans hcof))) hcof⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun α hα _ hcof ↦ hC α hα hcof⟩⟩

/-- Restricting the domain of $\square_\lambda(\sqsubseteq \chi)$ from `α < (Order.succ lam).ord`
to `lam.ord < α < (Order.succ lam).ord` yields an equivalent principle. -/
theorem hasSquareSub_iff_Ioo {lam χ : Cardinal.{u}} :
    HasSquareSub lam χ ↔
      ∃ C : Ordinal.{u} → Set Ordinal.{u},
        ∀ α : Ordinal.{u}, lam.ord < α → α < (Order.succ lam).ord →
          Order.IsSuccLimit α → χ ≤ α.cof →
          C α ⊆ Set.Iio α ∧
          (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
          (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
          Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} lam.ord ∧
          ∀ β < α, Ordinal.IsLimitPoint (C α) β → χ ≤ β.cof → C β = C α ∩ Set.Iio β := by
  classical
  rw [hasSquareSub_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun α _ hα hlim hcof ↦ hC α hα hlim hcof⟩, fun ⟨C', hC'⟩ ↦ ?_⟩
  let C : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if α ≤ lam.ord then Set.Iio α else C' α ∩ Set.Ioi lam.ord
  refine ⟨C, fun α hα hlim hcof ↦ ?_⟩
  by_cases hle : α ≤ lam.ord
  · have hCα : C α = Set.Iio α := by simp only [C, hle, ↓reduceIte]
    rw [hCα]
    refine ⟨Set.Subset.rfl, fun ξ hξ ↦ ⟨ξ, hξ, le_rfl⟩, fun β hβ _ ↦ hβ,
      (Ordinal.type_lt_le_lift_of_subset_Iio Set.Subset.rfl).trans (Ordinal.lift_le.mpr hle),
      fun β hβα _ _ ↦ ?_⟩
    have hCβ : C β = Set.Iio β := by simp only [C, hβα.le.trans hle, ↓reduceIte]
    rw [hCβ]
    ext x
    simp only [Set.mem_Iio, Set.mem_inter_iff]
    exact ⟨fun hxβ ↦ ⟨lt_trans hxβ hβα, hxβ⟩, fun h ↦ h.2⟩
  · have hgt : lam.ord < α := lt_of_not_ge hle
    have hCα : C α = C' α ∩ Set.Ioi lam.ord := by simp only [C, hle, ↓reduceIte]
    rw [hCα]
    obtain ⟨hsub, hunb, hcl, hotp, hcoh⟩ := hC' α hgt hα hlim hcof
    have hEmb : (· < · : ↥(C' α ∩ Set.Ioi lam.ord) → _ → Prop) ↪r
        (· < · : C' α → C' α → Prop) :=
      ⟨⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ h ↦ Subtype.ext (congrArg
          (fun z : C' α ↦ z.val) h)⟩, Iff.rfl⟩
    refine ⟨fun _ hx ↦ hsub hx.1, ?_, ?_, (Ordinal.type_le_iff'.mpr ⟨hEmb⟩).trans hotp, ?_⟩
    · intro ξ hξ
      have hmax : max ξ (lam.ord + 1) < α := max_lt hξ (hlim.add_one_lt hgt)
      obtain ⟨η, hηC', hle'⟩ := hunb (max ξ (lam.ord + 1)) hmax
      exact ⟨η, ⟨hηC', (lt_add_one lam.ord).trans_le ((le_max_right _ _).trans hle')⟩,
        (le_max_left _ _).trans hle'⟩
    · intro β hβα hβlim
      obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
      obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
      have hLim' : Ordinal.IsLimitPoint (C' α) β := Ordinal.isLimitPoint_iff.mpr
        ⟨hβ0, fun ξ hξ ↦ let ⟨η, hη, h1, h2⟩ := hβacc ξ hξ; ⟨η, hη.1, h1, h2⟩⟩
      exact ⟨hcl β hβα hLim', hη₀.2.trans hη₀β⟩
    · intro β hβα hβlim hcofβ
      obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
      obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
      have hgtβ : lam.ord < β := hη₀.2.trans hη₀β
      have hLim' : Ordinal.IsLimitPoint (C' α) β := Ordinal.isLimitPoint_iff.mpr
        ⟨hβ0, fun ξ hξ ↦ let ⟨η, hη, h1, h2⟩ := hβacc ξ hξ; ⟨η, hη.1, h1, h2⟩⟩
      have hCβ : C β = C' β ∩ Set.Ioi lam.ord := by simp only [C, not_le_of_gt hgtβ, ↓reduceIte]
      rw [hCβ, hcoh β hβα hLim' hcofβ]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
      tauto

/-- **Monotonicity in the Cofinality Parameter**: if `χ₁ ≤ χ₂`, then
$\square_\lambda(\sqsubseteq \chi_1)$ implies $\square_\lambda(\sqsubseteq \chi_2)$. -/
theorem HasSquareSub.mono_right {lam χ₁ χ₂ : Cardinal.{u}} (hle : χ₁ ≤ χ₂)
    (h : HasSquareSub lam χ₁) : HasSquareSub lam χ₂ := by
  obtain ⟨C, hC⟩ := hasSquareSub_iff.mp h
  refine hasSquareSub_iff.mpr ⟨C, fun α hα hlim hcof ↦ ?_⟩
  obtain ⟨hsub, hunb, hcl, hotp, hcoh⟩ := hC α hα hlim (hle.trans hcof)
  exact ⟨hsub, hunb, hcl, hotp, fun β hβα hβlim hcofβ ↦ hcoh β hβα hβlim (hle.trans hcofβ)⟩

/-- **Equivalence with Classical $\Box_\lambda$ at $\chi \le \aleph_0$**: for every cardinal `lam`
and every `χ ≤ ℵ₀`, $\square_\lambda(\sqsubseteq \chi)$ is equivalent to Jensen's $\Box_\lambda$. -/
theorem hasSquareSub_of_le_aleph0_iff_hasSquare {lam χ : Cardinal.{u}} (hχ : χ ≤ ℵ₀) :
    HasSquareSub lam χ ↔ HasSquare lam := by
  rw [hasSquare_iff_forall_lt_ord_succ, hasSquareSub_iff]
  have hcof_ge : ∀ {γ : Ordinal.{u}}, Order.IsSuccLimit γ → χ ≤ γ.cof := fun hlim ↦
    hχ.trans (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim))
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun α hα hlim ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun α hα hlim _ ↦ ?_⟩⟩
  · obtain ⟨hsub, hunb, hcl, hotp, hcoh⟩ := hC α hα hlim (hcof_ge hlim)
    exact ⟨hsub, hunb, hcl, hotp, fun β hβα hβlim ↦ hcoh β hβα hβlim (hcof_ge hβlim.isSuccLimit)⟩
  · obtain ⟨hsub, hunb, hcl, hotp, hcoh⟩ := hC α hα hlim
    exact ⟨hsub, hunb, hcl, hotp, fun β hβα hβlim _ ↦ hcoh β hβα hβlim⟩

/-- **Equivalence $\square_\lambda(\sqsubseteq \aleph_0) \iff \Box_\lambda$**: for every cardinal
`lam`, $\square_\lambda(\sqsubseteq \aleph_0)$ is equivalent to Jensen's $\Box_\lambda$. -/
@[simp]
theorem hasSquareSub_aleph0_iff_hasSquare {lam : Cardinal.{u}} :
    HasSquareSub lam ℵ₀ ↔ HasSquare lam :=
  hasSquareSub_of_le_aleph0_iff_hasSquare le_rfl

/-- Classical $\Box_\lambda$ implies $\square_\lambda(\sqsubseteq \chi)$ for every cardinal `χ`. -/
theorem HasSquare.hasSquareSub {lam χ : Cardinal.{u}} (h : HasSquare lam) :
    HasSquareSub lam χ :=
  ((hasSquareSub_of_le_aleph0_iff_hasSquare zero_le).mpr h).mono_right zero_le

/-- Conditional negative witness: failure of $\Box_\lambda$ refutes
$\square_\lambda(\sqsubseteq \aleph_0)$. -/
theorem not_hasSquareSub_aleph0_of_not_hasSquare {lam : Cardinal.{u}} (h : ¬ HasSquare lam) :
    ¬ HasSquareSub lam ℵ₀ :=
  mt hasSquareSub_aleph0_iff_hasSquare.mp h

/-- Unconditional $\mathrm{ZFC}$ witness at $\lambda = \aleph_0$: $\square_{\aleph_0}(\sqsubseteq
\chi)$ holds for every cardinal `χ`. -/
theorem hasSquareSub_aleph0_left (χ : Cardinal.{u}) : HasSquareSub (ℵ₀ : Cardinal.{u}) χ :=
  HasSquare.hasSquareSub hasSquare_aleph0

/-- **Unconditional $\mathrm{ZFC}$ Diagonal Witness $\square_\lambda(\sqsubseteq \lambda)$**:
for every infinite cardinal `lam`, $\square_\lambda(\sqsubseteq \lambda)$ holds unconditionally in
$\mathrm{ZFC}$, since every `α < (Order.succ lam).ord` with `lam ≤ α.cof` has `α.cof = lam` and
admits a club of order type `lam.ord` with no limit points of cofinality `≥ lam` below `α`. -/
theorem hasSquareSub_self {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) : HasSquareSub lam lam := by
  classical
  have hEx : ∀ α : Ordinal.{u}, Order.IsSuccLimit α →
      ∃ S : Set Ordinal.{u},
        S ⊆ Set.Iio α ∧
        (∀ ξ < α, ∃ η ∈ S, ξ ≤ η) ∧
        (∀ β < α, Ordinal.IsLimitPoint S β → β ∈ S) ∧
        Ordinal.type (· < · : S → S → Prop) = Ordinal.lift.{u + 1} α.cof.ord ∧
        ∀ β < α, Ordinal.IsLimitPoint S β → β.cof < α.cof :=
    fun _ hlim ↦ PaperLib.Ordinal.exists_club_subset_Iio_ord_cof hlim
  let C : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if hlim : Order.IsSuccLimit α then Classical.choose (hEx α hlim) else ∅
  refine (hasSquareSub_iff_of_aleph0_le hlam).mpr ⟨C, fun α hα hcof ↦ ?_⟩
  have hlim : Order.IsSuccLimit α :=
    Ordinal.one_lt_cof_iff.mp (Ordinal.aleph0_le_cof_iff.mp (hlam.trans hcof))
  have hCα : C α = Classical.choose (hEx α hlim) := by simp only [C, hlim, ↓reduceDIte]
  obtain ⟨hsub, hunb, hcl, hotp, hcf⟩ := Classical.choose_spec (hEx α hlim)
  have hcof_le : α.cof ≤ lam :=
    (Ordinal.cof_le_card α).trans (Order.le_of_lt_succ (Cardinal.lt_ord.mp hα))
  have hcof_eq : α.cof = lam := le_antisymm hcof_le hcof
  rw [hCα]
  refine ⟨hsub, hunb, hcl, ?_, fun β hβα hβlim hcofβ ↦ ?_⟩
  · rw [hotp, hcof_eq]
  · exact ((hcof_eq ▸ hcf β hβα hβlim).not_ge hcofβ).elim

/-- Whenever `ℵ₀ ≤ lam` and `lam ≤ χ`, $\square_\lambda(\sqsubseteq \chi)$ holds unconditionally in
$\mathrm{ZFC}$. -/
theorem hasSquareSub_of_le {lam χ : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hle : lam ≤ χ) :
    HasSquareSub lam χ :=
  (hasSquareSub_self hlam).mono_right hle

/-- Vacuous $\mathrm{ZFC}$ witness above `lam`: whenever `Order.succ lam ≤ χ`, no ordinal
`α < (Order.succ lam).ord` has `χ ≤ α.cof`, so $\square_\lambda(\sqsubseteq \chi)$ holds. -/
theorem hasSquareSub_of_succ_le {lam χ : Cardinal.{u}} (hle : Order.succ lam ≤ χ) :
    HasSquareSub lam χ := by
  refine hasSquareSub_iff.mpr ⟨fun _ ↦ ∅, fun α hα _ hcof ↦ ?_⟩
  have hcof_lt : α.cof < Order.succ lam :=
    (Ordinal.cof_le_card α).trans_lt (Cardinal.lt_ord.mp hα)
  exact (hcof_lt.not_ge (hle.trans hcof)).elim

/-- Positive witness on finite cardinals: $\square_n(\sqsubseteq \chi)$ holds for all `n : ℕ` and
all `χ : Cardinal.{u}`. -/
theorem hasSquareSub_natCast (n : ℕ) (χ : Cardinal.{u}) : HasSquareSub (n : Cardinal.{u}) χ :=
  HasSquare.hasSquareSub (hasSquare_natCast n)

end PaperLib.Cardinal

/-! ### 5. Constructibility Consequences ($V = L$) (under standard Lean axioms) -/

namespace PaperLib.ZFSet

open _root_.ZFSet PaperLib.Cardinal

/-- Under $V = L$ (`constructibleClass = Set.univ`), Jensen's square principle $\Box_\kappa$ holds
under standard Lean axioms for every cardinal `κ`. -/
theorem hasSquare_of_constructibleClass_eq_univ'
    (hVL : constructibleClass.{u} = Set.univ) (κ : Cardinal.{u}) :
    _root_.Cardinal.HasSquare κ := by
  rcases lt_or_ge κ ℵ₀ with hlt | hge
  · obtain ⟨n, rfl⟩ := _root_.Cardinal.lt_aleph0.mp hlt
    exact _root_.Cardinal.hasSquare_natCast n
  · exact hasSquare_of_constructibleClass_eq_univ_aux hVL hge

/-- Under $V = L$ (`constructibleClass = Set.univ`), the parameterized square principle
$\square_\lambda(\sqsubseteq \chi)$ holds under standard Lean axioms for all cardinals `lam`
and `χ`. -/
theorem hasSquareSub_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = Set.univ) (lam χ : Cardinal.{u}) :
    HasSquareSub lam χ :=
  HasSquare.hasSquareSub (hasSquare_of_constructibleClass_eq_univ' hVL lam)

end PaperLib.ZFSet
