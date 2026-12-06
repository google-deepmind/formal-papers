/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Decomp
public import PaperLib.Order.LinearOrder.Laver.OrdSum
public import PaperLib.Order.LinearOrder.Laver.Codes.Flatten

/-!
# Every σ-scattered labelled order is a finite sum of members of `𝒦(Q)`

Laver's Theorem 4.7: if `Q` is better-quasi-ordered, every σ-scattered `Q`-labelled linear order
is a finite sum of members of Laver's class `𝒦(Q)`. The proof has three layers.

* `finSumK_of_hcls`: induction on `HCls α β` (Laver's Cases 1–3). Ordinal sums and reverse
  ordinal sums are handled by Cases 1 and 2 (`finSumK_wsum`, `finSumK_revWellOrder`). For
  shuffle sums (Case 3) the finite sums are collected into a `Cls γ δ` base labelled by realized
  codes, the outer induction hypothesis is applied at the smaller pair `(γ, δ)` to the label type
  `RCode Q`, and the result is flattened by Laver's Lemma 4.6 (`FinSumK.flatten`).
* `laver_finSum`: outer well-founded induction on `(α, β)` in `Cardinal ×ₗ Cardinal`, with the
  label type quantified inside the motive; each step uses Laver's Theorem 4.5 (`decomp`).
* `finSumK_of_sigmaScattered`: every σ-scattered order lies in some `Cls κ κ` (`cls_succ`).

That realized codes over a better-quasi-order form a better-quasi-order (Laver's Corollary 4.4)
is taken as the explicit hypothesis `rcode_bqo'`; it is discharged in
`PaperLib.Order.LinearOrder.Laver.Theorem`.

## Main declarations

- `PaperLib.Order.Laver.finSumK_of_hcls`, `PaperLib.Order.Laver.laver_finSum`.
- `PaperLib.Order.Laver.finSumK_of_sigmaScattered`: Laver's Theorem 4.7.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO Cardinal Ordinal QLO

variable (rcode_bqo' : ∀ {R : Type (max (u + 1) w)} [Preorder R],
  BetterQuasiOrderedLE R → BetterQuasiOrderedLE (RCode.{u} R))
include rcode_bqo'

omit rcode_bqo' in
/-- A finite sum over `ULift (Fin n)` of realizers of a list of realized codes. -/
private theorem sum_ulift_fin_real {Q : Type w} [Preorder Q] (L : List (RCode.{u} Q)) :
    LIso (sum (ULift.{u} (Fin L.length)) (fun j ↦ (L.get j.down).real))
      (lsum (L.map RCode.real)) := by
  have hlen : L.length = (L.map RCode.real).length := (List.length_map _).symm
  let e : ULift.{u} (Fin L.length) ≃o ULift.{u} (Fin (L.map RCode.real).length) :=
    ULift.orderIso.trans ((Fin.castOrderIso hlen).trans ULift.orderIso.symm)
  refine LIso.trans ?_ ((sum_reindex e _).trans (sum_ulift_fin_liso (L.map RCode.real)))
  refine sum_congr_liso (fun j ↦ ?_)
  have : (L.map RCode.real).get (e j).down = (L.get j.down).real := by
    simp [e, Fin.castOrderIso]
    rfl
  simp only [Function.comp_apply]
  rw [this]
  exact LIso.refl _

/-- Laver Thm 4.7, Cases 1–3: `HCls α β`-indexed sums of finite sums of `𝒦` are finite sums of
`𝒦`, given the theorem at all strictly smaller pairs of regular uncountable cardinals. -/
theorem finSumK_of_hcls {Q : Type (max (u + 1) w)} [Preorder Q] (hQ : BetterQuasiOrderedLE Q)
    {α β : Cardinal.{u}}
    (IH : ∀ γ δ : Cardinal.{u}, γ.IsRegular → δ.IsRegular → ℵ₀ < γ → ℵ₀ < δ → γ ≤ α → δ ≤ β →
      (γ ≠ α ∨ δ ≠ β) → ∀ (R : Type (max (u + 1) w)) [Preorder R], BetterQuasiOrderedLE R →
        ∀ Φ : QLO.{u} R, Cls γ δ Φ.carrier → FinSumK Φ)
    (S : LinOrd.{u}) (hS : HCls α β S) (X : S → QLO.{u} Q) (hX : ∀ s, FinSumK (X s)) :
    FinSumK (QLO.sum S X) := by
  have hK : WellQuasiOrdered (α := RCode.{u} Q) (· ≤ ·) := (rcode_bqo' hQ).wellQuasiOrdered
  induction hS with
  | sub S hS =>
    rcases isEmpty_or_nonempty S with hE | ⟨⟨s⟩⟩
    · exact finSumK_empty.of_lequiv (sum_isEmpty X).symm.lequiv
    · exact (hX s).of_lequiv (sum_subsingleton s X).symm.lequiv
  | @iso S S' e _ ih =>
    exact (ih (fun x ↦ X (e x)) (fun x ↦ hX _)).of_lequiv (sum_reindex e X).lequiv
  | wsum o ho A _ ih =>
    have h := finSumK_wsum hK o (fun i ↦ sum (A i) (fun j ↦ X (toLex ⟨i, j⟩)))
      (fun i ↦ ih i _ (fun _ ↦ hX _))
    exact h.of_lequiv (sum_assoc (J := fun i ↦ A i)
      (fun i j ↦ X (toLex ⟨i, j⟩))).symm.lequiv
  | rsum o ho A _ ih =>
    have h := finSumK_revWellOrder hK _ (fun i ↦ sum (A i) (fun j ↦ X (toLex ⟨i, j⟩)))
      (fun i ↦ ih i _ (fun _ ↦ hX _))
    exact h.of_lequiv (sum_assoc (J := fun i ↦ A i)
      (fun i j ↦ X (toLex ⟨i, j⟩))).symm.lequiv
  | shuf γ δ hγ hδ hne S₀ hS' A _ ih =>
    obtain ⟨hγ₀, hδ₀, hγr, hδr, hcls⟩ := hS'
    have hY : ∀ i, FinSumK (sum (A i) (fun j ↦ X (toLex ⟨i, j⟩))) :=
      fun i ↦ ih i _ (fun _ ↦ hX _)
    choose l hl using hY
    let Ψ : QLO.{u} (RCode.{u} Q) :=
      ⟨Σₗ i : S₀, ULift.{u} (Fin (l i).length),
        fun z ↦ (l (ofLex z).1).get (ofLex z).2.down⟩
    have hΨ : Cls γ δ Ψ.carrier :=
      Cls.sigma hγr hδr hcls (fun _ ↦ cls_of_finite hγ₀.le hδ₀.le)
    have hF : FinSumK (expand Ψ) :=
      (IH γ δ hγr hδr hγ₀ hδ₀ hγ hδ hne (RCode.{u} Q) (rcode_bqo' hQ) Ψ hΨ).flatten
    have e₁ : LIso (expand Ψ)
        (sum S₀ (fun i ↦ sum (ULift.{u} (Fin (l i).length))
          (fun j ↦ ((l i).get j.down).real))) :=
      sum_assoc (J := fun i ↦ ULift.{u} (Fin (l i).length))
        (fun i j ↦ ((l i).get j.down).real)
    have e₂ := sum_congr_liso (I := S₀) (fun i ↦ sum_ulift_fin_real (l i))
    have e₃ := sum_lequiv (I := S₀) (fun i ↦ (hl i).symm)
    have e₄ := (sum_assoc (J := fun i ↦ A i) (fun i j ↦ X (toLex ⟨i, j⟩))).symm
    exact hF.of_lequiv (((e₁.trans e₂).lequiv.trans e₃).trans e₄.lequiv)

/-- The outer well-founded induction for `laver_finSum`, on `(α,β)` in `Cardinal ×ₗ Cardinal`,
with the label type quantified inside the motive. -/
private theorem laver_finSum_aux (p : Cardinal.{u} ×ₗ Cardinal.{u}) :
    ∀ (R : Type (max (u + 1) w)) [Preorder R], BetterQuasiOrderedLE R → ∀ Φ : QLO.{u} R,
      (ofLex p).1.IsRegular → (ofLex p).2.IsRegular → ℵ₀ < (ofLex p).1 → ℵ₀ < (ofLex p).2 →
      Cls (ofLex p).1 (ofLex p).2 Φ.carrier → FinSumK Φ := by
  induction p using WellFoundedLT.induction with
  | _ p ih =>
  intro R _ hR Φ hα hβ hα₀ hβ₀ hΦ
  obtain ⟨S, X, hS, hX, e⟩ := decomp hR.wellQuasiOrdered hα hβ hα₀ hβ₀ Φ hΦ
  refine (finSumK_of_hcls rcode_bqo' hR ?_ S hS X (fun s ↦ (hX s).finSumK)).of_lequiv
    e.symm.lequiv
  intro γ δ hγ hδ hγ₀ hδ₀ hγα hδβ hne R' _ hR' Ψ hΨ
  refine ih (toLex (γ, δ)) ?_ R' hR' Ψ hγ hδ hγ₀ hδ₀ hΨ
  change toLex (γ, δ) < toLex (ofLex p)
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hne with h | h
  · exact Or.inl (lt_of_le_of_ne hγα h)
  · rcases hγα.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', lt_of_le_of_ne hδβ h⟩

/-- Laver Thm 4.7 for `Cls α β`, `α, β` regular uncountable. -/
theorem laver_finSum {Q : Type (max (u + 1) w)} [Preorder Q] (hQ : BetterQuasiOrderedLE Q)
    (α β : Cardinal.{u})
    (hα : α.IsRegular) (hβ : β.IsRegular) (hα₀ : ℵ₀ < α) (hβ₀ : ℵ₀ < β)
    (Φ : QLO.{u} Q) (hΦ : Cls α β Φ.carrier) : FinSumK Φ :=
  laver_finSum_aux rcode_bqo' (toLex (α, β)) Q hQ Φ hα hβ hα₀ hβ₀ hΦ

/-- Laver Thm 4.7: every σ-scattered `Q`-type (`Q` bqo) is a finite sum of members of `𝒦(Q)`. -/
theorem finSumK_of_sigmaScattered {Q : Type (max (u + 1) w)} [Preorder Q]
    (hQ : BetterQuasiOrderedLE Q) (Φ : QLO.{u} Q) (h : IsSigmaScattered Φ.carrier) :
    FinSumK Φ := by
  obtain ⟨hκ, hκ₀, hcls⟩ := cls_succ Φ.carrier h
  exact laver_finSum rcode_bqo' hQ _ _ hκ hκ hκ₀ hκ₀ Φ hcls

end PaperLib.Order.Laver
