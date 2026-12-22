module

public import PaperLib.Order.Domain.IdealCompletion
public import Mathlib.Order.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Ordinal.Family

/-!
# Transfinite Ordinal Iteration and Closure Ordinals

This module develops transfinite ordinal iteration `Order.transfiniteIter` (built directly over
Mathlib's `transfiniteIterate`) and closure ordinals `Order.closureOrdinal` of operators on
complete lattices, proves monotonicity, limit-union formulas on `Order.Ideal P`,
Hartogs--Burali-Forti stabilization, and identification of the closure-ordinal iterate with the
Knaster--Tarski least fixed point above the seed (`Order.closureFixedPoint`, `OrderHom.nextFixed`,
and `OrderHom.lfp`), establishes the Kleene $\omega$-closure bound under $\omega$-Scott-continuity
and Scott-continuity together with its contrapositive transfinite discontinuity criterion, and
constructs concrete `[Nontrivial]` benchmarks attaining closure ordinals $\omega$ (on
`Order.Ideal ℕ`) and $\omega + 1$ (on `Order.Ideal (WithTop ℕ)`).

## Main declarations

- `Order.transfiniteIter`: transfinite ordinal iterates `0 ↦ x₀`, `succ α ↦ F (x_α)`, and
  `limit o ↦ ⨆ β < o, x_β` on a complete lattice `L`, via `transfiniteIterate`, with stage
  evaluation lemmas and stagewise congruence `Order.transfiniteIter_congr_le`.
- `Order.IsInflationaryOperator.monotone_transfiniteIter`,
  `Order.IsInflationaryOperator.le_transfiniteIter`,
  `Order.IsInflationaryOperator.transfiniteIter_omega0`,
  `Order.Ideal.coe_transfiniteIter_of_isSuccLimit`,
  `Order.Ideal.mem_transfiniteIter_of_isSuccLimit`,
  `Order.IsInflationaryOperator.transfiniteIter_eq_of_isFixedPt`,
  `Order.IsInflationaryOperator.transfiniteIter_le_of_isFixedPt`,
  `Order.IsInflationaryOperator.exists_isFixedPt_transfiniteIter`: monotonicity, ideal limit-union
  representations, fixed-point absorption and upper bounds, and unconditional stabilization via
  `not_small_ordinal`.
- `Order.closureOrdinal`, `Order.IsInflationaryOperator.isLeast_closureOrdinal`,
  `Order.IsInflationaryOperator.isFixedPt_transfiniteIter_closureOrdinal`,
  `Order.IsInflationaryOperator.not_isFixedPt_transfiniteIter_of_lt_closureOrdinal`,
  `Order.IsInflationaryOperator.closureOrdinal_eq_iff`,
  `Order.IsInflationaryOperator.isLeast_fixedPt_transfiniteIter_closureOrdinal`,
  `Order.IsInflationaryOperator.transfiniteIter_closureOrdinal_eq_closureFixedPoint`,
  `Order.IsInflationaryOperator.transfiniteIter_closureOrdinal_eq_nextFixed`,
  `Order.IsInflationaryOperator.transfiniteIter_closureOrdinal_bot_eq_lfp`: the closure ordinal
  $\mathrm{cl}(F, x_0)$ and identification of `transfiniteIter F x₀ (closureOrdinal F x₀)` with the
  least fixed point above `x₀`.
- `Order.IsInflationaryOperator.isFixedPt_transfiniteIter_omega0_of_scottContinuous`,
  `Order.IsInflationaryOperator.closureOrdinal_le_omega0_of_scottContinuous`,
  `Order.IsInflationaryOperator.closureOrdinal_eq_omega0_of_scottContinuous`,
  `Order.IsInflationaryOperator.not_scottContinuous_of_omega0_lt_closureOrdinal`: Kleene
  $\omega$-closure stabilization under Scott-continuity (and $\omega$-Scott-continuity) and the
  transfinite closure-ordinal criterion for non-Scott-continuity.
- `Order.Ideal.closureOrdinal_map_natSucc_bot`, `Order.Ideal.gatedWithTopSucc`,
  `Order.Ideal.closureOrdinal_gatedWithTopSucc_bot`,
  `Order.Ideal.omega0_lt_closureOrdinal_gatedWithTopSucc_bot`,
  `Order.Ideal.not_ωScottContinuous_gatedWithTopSucc`,
  `Order.Ideal.not_scottContinuous_gatedWithTopSucc`: concrete `[Nontrivial]` benchmarks with
  closure ordinals `Ordinal.omega0` and `Ordinal.omega0 + 1`.

## References

* Miara Sung, *Jump Closure and Limit Uniformization in the Ideal Completion of the Turing
  Degrees*, arXiv:2608.25925 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Order

section TransfiniteIter

variable {L : Type u} [CompleteLattice L]

/-- Transfinite ordinal iteration $\mathrm{iter}^\alpha(F, x_0)$ of an operator `F : L → L` on a
complete lattice `L` starting at `x₀ : L`, defined via `supTransfiniteIterate` by mapping `0` to
`x₀`, `Order.succ α` to `F (transfiniteIter F x₀ α)`, and limit ordinals `o` to
`⨆ β : Set.Iio o, transfiniteIter F x₀ β.1`. -/
noncomputable def transfiniteIter (F : L → L) (x₀ : L) (α : Ordinal.{u}) : L :=
  supTransfiniteIterate F α x₀

/-- Definitional formula for `Order.transfiniteIter`. -/
theorem transfiniteIter_def (F : L → L) (x₀ : L) (α : Ordinal.{u}) :
    transfiniteIter F x₀ α = supTransfiniteIterate F α x₀ := rfl

/-- Stage `0` of `Order.transfiniteIter` equals the seed `x₀`. -/
@[simp, grind =]
theorem transfiniteIter_zero (F : L → L) (x₀ : L) :
    transfiniteIter F x₀ 0 = x₀ :=
  supTransfiniteIterate_bot F x₀

/-- Successor stage `Order.succ α` of `Order.transfiniteIter` applies `F` to stage `α`. -/
@[grind =]
theorem transfiniteIter_succ (F : L → L) (x₀ : L) (α : Ordinal.{u}) :
    transfiniteIter F x₀ (Order.succ α) = F (transfiniteIter F x₀ α) :=
  supTransfiniteIterate_succ F x₀ α

/-- Additive successor stage `α + 1` of `Order.transfiniteIter` applies `F` to stage `α`. -/
@[simp, grind =]
theorem transfiniteIter_add_one (F : L → L) (x₀ : L) (α : Ordinal.{u}) :
    transfiniteIter F x₀ (α + 1) = F (transfiniteIter F x₀ α) := by
  rw [← Order.succ_eq_add_one, transfiniteIter_succ]

/-- At a limit ordinal `o` (`Order.IsSuccLimit o`), `Order.transfiniteIter F x₀ o` equals the
supremum of all strictly earlier stages `β < o`. -/
theorem transfiniteIter_of_isSuccLimit (F : L → L) (x₀ : L) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    transfiniteIter F x₀ o = ⨆ β : Set.Iio o, transfiniteIter F x₀ β.val :=
  supTransfiniteIterate_limit F x₀ ho

/-- At any finite ordinal `(n : Ordinal)`, `Order.transfiniteIter` coincides with finite function
iteration `F^[n] x₀`. -/
@[simp, grind =]
theorem transfiniteIter_natCast (F : L → L) (x₀ : L) (n : ℕ) :
    transfiniteIter F x₀ (n : Ordinal.{u}) = F^[n] x₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, transfiniteIter_add_one, ih, Function.iterate_succ_apply']

/-- At `Ordinal.omega0`, `Order.transfiniteIter F x₀ Ordinal.omega0` equals `⨆ n : ℕ, F^[n] x₀`. -/
theorem transfiniteIter_omega0 (F : L → L) (x₀ : L) :
    transfiniteIter F x₀ Ordinal.omega0 = ⨆ n : ℕ, F^[n] x₀ := by
  rw [transfiniteIter_of_isSuccLimit F x₀ Ordinal.isSuccLimit_omega0]
  refine le_antisymm (iSup_le fun β ↦ ?_) (iSup_le fun n ↦ ?_)
  · obtain ⟨n, hβ⟩ := Ordinal.lt_omega0.mp β.property
    rw [hβ, transfiniteIter_natCast]
    exact le_iSup (fun k : ℕ ↦ F^[k] x₀) n
  · simpa only [transfiniteIter_natCast] using
      le_iSup (fun β : Set.Iio Ordinal.omega0.{u} ↦ transfiniteIter F x₀ β.val)
        ⟨n, Ordinal.natCast_lt_omega0 n⟩

/-- Stagewise congruence for `Order.transfiniteIter`: if `F` and `G` agree on `transfiniteIter F x₀
β` for every `β < γ`, then `transfiniteIter G x₀ α = transfiniteIter F x₀ α` for every `α ≤ γ`. -/
theorem transfiniteIter_congr_le {F G : L → L} {x₀ : L} {γ α : Ordinal.{u}}
    (h : ∀ β < γ, F (transfiniteIter F x₀ β) = G (transfiniteIter F x₀ β)) (hα : α ≤ γ) :
    transfiniteIter G x₀ α = transfiniteIter F x₀ α := by
  induction α using SuccOrder.limitRecOn with
  | isMin a ha =>
    rw [ha.eq_bot]
    simp
  | succ b _ ih =>
    have hlt : b < γ := (Order.lt_succ b).trans_le hα
    rw [transfiniteIter_succ, transfiniteIter_succ, ih hlt.le, h b hlt]
  | isSuccLimit o ho ih =>
    rw [transfiniteIter_of_isSuccLimit G x₀ ho, transfiniteIter_of_isSuccLimit F x₀ ho]
    exact iSup_congr fun β ↦ ih β.val β.property (β.property.le.trans hα)

/-- The monotone $\mathbb{N}$-chain `n ↦ F^[n] x₀` generated by an inflationary operator `F` from
`x₀`. -/
def IsInflationaryOperator.iterateChain {F : L → L} (hF : IsInflationaryOperator F) (x₀ : L) :
    OmegaCompletePartialOrder.Chain L where
  toFun n := F^[n] x₀
  monotone' := monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hF.le_apply _

/-- Definitional formula for `Order.IsInflationaryOperator.iterateChain`. -/
theorem IsInflationaryOperator.iterateChain_def {F : L → L} (hF : IsInflationaryOperator F)
    (x₀ : L) :
    (hF.iterateChain x₀ : ℕ → L) = fun n ↦ F^[n] x₀ := rfl

/-- Evaluation of `Order.IsInflationaryOperator.iterateChain` at `n : ℕ`. -/
@[simp, grind =]
theorem IsInflationaryOperator.iterateChain_apply {F : L → L} (hF : IsInflationaryOperator F)
    (x₀ : L) (n : ℕ) :
    hF.iterateChain x₀ n = F^[n] x₀ := rfl

/-- For an inflationary operator `F : L → L`, `α ↦ transfiniteIter F x₀ α` is monotone. -/
theorem IsInflationaryOperator.monotone_transfiniteIter {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    Monotone (transfiniteIter F x₀) :=
  supTransfiniteIterate_monotone x₀ hF.le_apply

/-- For an inflationary operator `F : L → L`, every transfinite iterate lies above the seed `x₀`. -/
theorem IsInflationaryOperator.le_transfiniteIter {F : L → L} (hF : IsInflationaryOperator F)
    (x₀ : L) (α : Ordinal.{u}) :
    x₀ ≤ transfiniteIter F x₀ α := by
  simpa only [transfiniteIter_zero] using hF.monotone_transfiniteIter x₀ zero_le

/-- For an inflationary operator `F : L → L`, stage `Ordinal.omega0` of `Order.transfiniteIter`
equals `OmegaCompletePartialOrder.ωSup (hF.iterateChain x₀)`. -/
theorem IsInflationaryOperator.transfiniteIter_omega0 {F : L → L} (hF : IsInflationaryOperator F)
    (x₀ : L) :
    transfiniteIter F x₀ Ordinal.omega0 = OmegaCompletePartialOrder.ωSup (hF.iterateChain x₀) :=
  Order.transfiniteIter_omega0 F x₀

/-- Fixed-point absorption: if `transfiniteIter F x₀ α` is fixed by an inflationary operator `F`,
then every later stage `β ≥ α` equals `transfiniteIter F x₀ α`. -/
theorem IsInflationaryOperator.transfiniteIter_eq_of_isFixedPt {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ : L} {α β : Ordinal.{u}}
    (hfix : Function.IsFixedPt F (transfiniteIter F x₀ α)) (hαβ : α ≤ β) :
    transfiniteIter F x₀ β = transfiniteIter F x₀ α := by
  induction β using SuccOrder.limitRecOn with
  | isMin b hb =>
    rw [hb.eq_bot] at hαβ ⊢
    rw [le_bot_iff.mp hαβ]
  | succ b _ ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · rw [transfiniteIter_succ, ih (Order.lt_succ_iff.mp hlt), hfix.eq]
    · rfl
  | isSuccLimit o ho ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · refine le_antisymm ?_ (hF.monotone_transfiniteIter x₀ hlt.le)
      rw [transfiniteIter_of_isSuccLimit F x₀ ho]
      refine iSup_le fun γ ↦ ?_
      rcases le_total γ.val α with hγα | hαγ
      · exact hF.monotone_transfiniteIter x₀ hγα
      · exact (ih γ.val γ.property hαγ).le
    · rfl

/-- Any fixed point `p` of an inflationary operator `F` with `x₀ ≤ p` bounds every transfinite
iterate `transfiniteIter F x₀ α` from above. -/
theorem IsInflationaryOperator.transfiniteIter_le_of_isFixedPt {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ p : L} (hp : Function.IsFixedPt F p) (hx₀ : x₀ ≤ p)
    (α : Ordinal.{u}) :
    transfiniteIter F x₀ α ≤ p := by
  induction α using SuccOrder.limitRecOn with
  | isMin a ha =>
    rw [ha.eq_bot, Ordinal.bot_eq_zero, transfiniteIter_zero]
    exact hx₀
  | succ b _ ih =>
    rw [transfiniteIter_succ]
    exact (hF.monotone ih).trans hp.le
  | isSuccLimit o ho ih =>
    rw [transfiniteIter_of_isSuccLimit F x₀ ho]
    exact iSup_le fun β ↦ ih β.val β.property

/-- **Hartogs--Burali-Forti Stabilization**: for any inflationary operator `F : L → L` on a complete
lattice `L : Type u` and any seed `x₀ : L`, some ordinal `α : Ordinal.{u}` yields a fixed point of
`F`. -/
theorem IsInflationaryOperator.exists_isFixedPt_transfiniteIter {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    ∃ α : Ordinal.{u}, Function.IsFixedPt F (transfiniteIter F x₀ α) := by
  by_contra! hnofix
  have hstrict : StrictMono (transfiniteIter F x₀) := by
    intro α β hαβ
    have hlt_succ : transfiniteIter F x₀ α < transfiniteIter F x₀ (Order.succ α) := by
      rw [transfiniteIter_succ]
      exact (hF.le_apply _).lt_of_ne (Ne.symm (hnofix α))
    exact hlt_succ.trans_le (hF.monotone_transfiniteIter x₀ (Order.succ_le_of_lt hαβ))
  exact not_small_ordinal.{u, u} (small_of_injective hstrict.injective)

end TransfiniteIter

namespace Ideal

section LimitUnions

variable {P : Type u} [SemilatticeSup P] [OrderBot P]

/-- For an inflationary operator `F` on `Order.Ideal P` and a limit ordinal `o`, the carrier set of
`Order.transfiniteIter F I₀ o` is the set-theoretic union $\bigcup_{\alpha < o}
\mathrm{iter}^\alpha(F, I_0)$. -/
theorem coe_transfiniteIter_of_isSuccLimit {F : Order.Ideal P → Order.Ideal P}
    (hF : Order.IsInflationaryOperator F) (I₀ : Order.Ideal P) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    ((Order.transfiniteIter F I₀ o : Order.Ideal P) : Set P) =
      ⋃ α < o, ((Order.transfiniteIter F I₀ α : Order.Ideal P) : Set P) := by
  have : Nonempty (Set.Iio o) := ho.nonempty_Iio.to_subtype
  have hmono : Monotone (fun α : Set.Iio o ↦ Order.transfiniteIter F I₀ α.val) :=
    (hF.monotone_transfiniteIter I₀).comp (Subtype.val_monotone _)
  rw [Order.transfiniteIter_of_isSuccLimit F I₀ ho, coe_iSup_of_directed hmono.directed_le]
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]

/-- Membership in `Order.transfiniteIter F I₀ o` at a limit ordinal `o` for an inflationary operator
`F` on `Order.Ideal P` holds if and only if the element belongs to some earlier stage `α < o`. -/
theorem mem_transfiniteIter_of_isSuccLimit {F : Order.Ideal P → Order.Ideal P}
    (hF : Order.IsInflationaryOperator F) (I₀ : Order.Ideal P) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) {x : P} :
    x ∈ Order.transfiniteIter F I₀ o ↔ ∃ α < o, x ∈ Order.transfiniteIter F I₀ α := by
  simp only [← SetLike.mem_coe, coe_transfiniteIter_of_isSuccLimit hF I₀ ho, Set.mem_iUnion,
    exists_prop]

/-- For an inflationary operator `F` on `Order.Ideal P`, the carrier set of stage `Ordinal.omega0`
is $\bigcup_{n \in \mathbb{N}} F^{[n]}(I_0)$. -/
theorem coe_transfiniteIter_omega0 {F : Order.Ideal P → Order.Ideal P}
    (hF : Order.IsInflationaryOperator F) (I₀ : Order.Ideal P) :
    ((Order.transfiniteIter F I₀ Ordinal.omega0 : Order.Ideal P) : Set P) =
      ⋃ n : ℕ, (F^[n] I₀ : Set P) := by
  have hdir : Directed (· ≤ ·) (fun n : ℕ ↦ F^[n] I₀) := (hF.iterateChain I₀).directed
  rw [Order.transfiniteIter_omega0, coe_iSup_of_directed hdir]

/-- Membership in `Order.transfiniteIter F I₀ Ordinal.omega0` for an inflationary operator `F` on
`Order.Ideal P` holds if and only if `x ∈ F^[n] I₀` for some `n : ℕ`. -/
theorem mem_transfiniteIter_omega0 {F : Order.Ideal P → Order.Ideal P}
    (hF : Order.IsInflationaryOperator F) (I₀ : Order.Ideal P) {x : P} :
    x ∈ Order.transfiniteIter F I₀ Ordinal.omega0 ↔ ∃ n : ℕ, x ∈ F^[n] I₀ := by
  simp_rw [← SetLike.mem_coe, coe_transfiniteIter_omega0 hF I₀, Set.mem_iUnion]

end LimitUnions

end Ideal

section ClosureOrdinal

variable {L : Type u} [CompleteLattice L]

/-- The *closure ordinal* $\mathrm{cl}(F, x_0)$ of an operator `F : L → L` from seed `x₀ : L`,
defined as the least ordinal `α` (via `sInf`) at which `transfiniteIter F x₀ α` is a fixed point of
`F`. -/
noncomputable def closureOrdinal (F : L → L) (x₀ : L) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | Function.IsFixedPt F (transfiniteIter F x₀ α)}

/-- Definitional formula for `Order.closureOrdinal`. -/
theorem closureOrdinal_def (F : L → L) (x₀ : L) :
    closureOrdinal F x₀ =
      sInf {α : Ordinal.{u} | Function.IsFixedPt F (transfiniteIter F x₀ α)} := rfl

/-- For an inflationary operator `F`, `Order.closureOrdinal F x₀` is the least ordinal at which
`Order.transfiniteIter F x₀` reaches a fixed point of `F`. -/
theorem IsInflationaryOperator.isLeast_closureOrdinal {F : L → L} (hF : IsInflationaryOperator F)
    (x₀ : L) :
    IsLeast {α : Ordinal.{u} | Function.IsFixedPt F (transfiniteIter F x₀ α)}
      (closureOrdinal F x₀) :=
  isLeast_csInf (hF.exists_isFixedPt_transfiniteIter x₀)

/-- For an inflationary operator `F`, `transfiniteIter F x₀ (closureOrdinal F x₀)` is a fixed point
of `F`. -/
theorem IsInflationaryOperator.isFixedPt_transfiniteIter_closureOrdinal {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    Function.IsFixedPt F (transfiniteIter F x₀ (closureOrdinal F x₀)) :=
  (hF.isLeast_closureOrdinal x₀).1

/-- Any ordinal `α` whose iterate `transfiniteIter F x₀ α` is fixed by an inflationary operator `F`
bounds `closureOrdinal F x₀` from above. -/
theorem IsInflationaryOperator.closureOrdinal_le_of_isFixedPt {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ : L} {α : Ordinal.{u}}
    (hfix : Function.IsFixedPt F (transfiniteIter F x₀ α)) :
    closureOrdinal F x₀ ≤ α :=
  (hF.isLeast_closureOrdinal x₀).2 hfix

/-- No stage strictly before `closureOrdinal F x₀` is a fixed point of an inflationary operator
`F`. -/
theorem IsInflationaryOperator.not_isFixedPt_transfiniteIter_of_lt_closureOrdinal {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ : L} {α : Ordinal.{u}}
    (hα : α < closureOrdinal F x₀) :
    ¬ Function.IsFixedPt F (transfiniteIter F x₀ α) :=
  fun hfix ↦ hα.not_ge (hF.closureOrdinal_le_of_isFixedPt hfix)

/-- Characterization of `Order.closureOrdinal F x₀` for an inflationary operator `F`: an ordinal
`γ` equals `closureOrdinal F x₀` if and only if stage `γ` is fixed by `F` and no strictly earlier
stage `α < γ` is fixed by `F`. -/
theorem IsInflationaryOperator.closureOrdinal_eq_iff {F : L → L} (hF : IsInflationaryOperator F)
    {x₀ : L} {γ : Ordinal.{u}} :
    closureOrdinal F x₀ = γ ↔
      Function.IsFixedPt F (transfiniteIter F x₀ γ) ∧
        ∀ α < γ, ¬ Function.IsFixedPt F (transfiniteIter F x₀ α) := by
  refine ⟨?_, fun ⟨hfix, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hF.isFixedPt_transfiniteIter_closureOrdinal x₀,
      fun _ hα ↦ hF.not_isFixedPt_transfiniteIter_of_lt_closureOrdinal hα⟩
  · refine le_antisymm (hF.closureOrdinal_le_of_isFixedPt hfix) ?_
    by_contra! hlt
    exact hmin (closureOrdinal F x₀) hlt (hF.isFixedPt_transfiniteIter_closureOrdinal x₀)

/-- For an inflationary operator `F`, `transfiniteIter F x₀ (closureOrdinal F x₀)` is the least
fixed point of `F` above `x₀`. -/
theorem IsInflationaryOperator.isLeast_fixedPt_transfiniteIter_closureOrdinal {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    IsLeast {p : L | x₀ ≤ p ∧ Function.IsFixedPt F p}
      (transfiniteIter F x₀ (closureOrdinal F x₀)) :=
  ⟨⟨hF.le_transfiniteIter x₀ _, hF.isFixedPt_transfiniteIter_closureOrdinal x₀⟩,
    fun _ ⟨hx₀, hp⟩ ↦ hF.transfiniteIter_le_of_isFixedPt hp hx₀ _⟩

/-- For an inflationary operator `F`, `transfiniteIter F x₀ (closureOrdinal F x₀)` coincides with
the Knaster--Tarski closure fixed point `Order.closureFixedPoint F x₀`. -/
theorem IsInflationaryOperator.transfiniteIter_closureOrdinal_eq_closureFixedPoint {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    transfiniteIter F x₀ (closureOrdinal F x₀) = closureFixedPoint F x₀ :=
  le_antisymm
    (hF.transfiniteIter_le_of_isFixedPt (hF.closureFixedPoint_fixed x₀)
      (le_closureFixedPoint F x₀) _)
    (closureFixedPoint_le_of_fixed (hF.le_transfiniteIter x₀ _)
      (hF.isFixedPt_transfiniteIter_closureOrdinal x₀))

/-- For an inflationary operator `F`, `transfiniteIter F x₀ (closureOrdinal F x₀)` agrees with
`OrderHom.nextFixed` applied to `x₀`. -/
theorem IsInflationaryOperator.transfiniteIter_closureOrdinal_eq_nextFixed {F : L → L}
    (hF : IsInflationaryOperator F) (x₀ : L) :
    transfiniteIter F x₀ (closureOrdinal F x₀) = hF.toOrderHom.nextFixed x₀ (hF.le_apply x₀) :=
  (hF.transfiniteIter_closureOrdinal_eq_closureFixedPoint x₀).trans
    (hF.closureFixedPoint_eq_nextFixed x₀)

/-- Starting from `⊥`, `transfiniteIter F ⊥ (closureOrdinal F ⊥)` equals the least fixed point
`OrderHom.lfp` of `F`. -/
theorem IsInflationaryOperator.transfiniteIter_closureOrdinal_bot_eq_lfp {F : L → L}
    (hF : IsInflationaryOperator F) :
    transfiniteIter F ⊥ (closureOrdinal F ⊥) = hF.toOrderHom.lfp :=
  (hF.transfiniteIter_closureOrdinal_eq_closureFixedPoint ⊥).trans
    hF.closureFixedPoint_bot_eq_lfp

/-- **Kleene $\omega$-Closure Stabilization ($\omega$-Scott Form)**: if an inflationary operator
`F : L → L` is $\omega$-Scott-continuous, then stage `Ordinal.omega0` is a fixed point of `F`. -/
theorem IsInflationaryOperator.isFixedPt_transfiniteIter_omega0_of_ωScottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : OmegaCompletePartialOrder.ωScottContinuous F)
    (x₀ : L) :
    Function.IsFixedPt F (transfiniteIter F x₀ Ordinal.omega0) := by
  refine le_antisymm ?_ (hF.le_apply _)
  rw [hF.transfiniteIter_omega0 x₀, hcont.map_ωSup]
  refine OmegaCompletePartialOrder.ωSup_le _ _ fun n ↦ ?_
  change F (F^[n] x₀) ≤ OmegaCompletePartialOrder.ωSup (hF.iterateChain x₀)
  rw [← Function.iterate_succ_apply' F n x₀]
  exact OmegaCompletePartialOrder.le_ωSup (hF.iterateChain x₀) (n + 1)

/-- **Kleene $\omega$-Closure Stabilization (Scott Form)**: if an inflationary operator `F : L → L`
is Scott-continuous, then stage `Ordinal.omega0` is a fixed point of `F`. -/
theorem IsInflationaryOperator.isFixedPt_transfiniteIter_omega0_of_scottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : UpperScottContinuous F) (x₀ : L) :
    Function.IsFixedPt F (transfiniteIter F x₀ Ordinal.omega0) :=
  hF.isFixedPt_transfiniteIter_omega0_of_ωScottContinuous hcont.ωScottContinuous x₀

/-- Any $\omega$-Scott-continuous inflationary operator has closure ordinal at most
`Ordinal.omega0`. -/
theorem IsInflationaryOperator.closureOrdinal_le_omega0_of_ωScottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : OmegaCompletePartialOrder.ωScottContinuous F)
    (x₀ : L) :
    closureOrdinal F x₀ ≤ Ordinal.omega0 :=
  hF.closureOrdinal_le_of_isFixedPt
    (hF.isFixedPt_transfiniteIter_omega0_of_ωScottContinuous hcont x₀)

/-- **Kleene $\omega$-Closure Bound**: any Scott-continuous inflationary operator has closure
ordinal at most `Ordinal.omega0`. -/
theorem IsInflationaryOperator.closureOrdinal_le_omega0_of_scottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : UpperScottContinuous F) (x₀ : L) :
    closureOrdinal F x₀ ≤ Ordinal.omega0 :=
  hF.closureOrdinal_le_omega0_of_ωScottContinuous hcont.ωScottContinuous x₀

/-- If an $\omega$-Scott-continuous inflationary operator grows strictly at every finite stage
(`∀ n : ℕ, F^[n] x₀ < F^[n + 1] x₀`), then its closure ordinal from `x₀` equals `Ordinal.omega0`. -/
theorem IsInflationaryOperator.closureOrdinal_eq_omega0_of_ωScottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : OmegaCompletePartialOrder.ωScottContinuous F) {x₀ : L}
    (hstrict : ∀ n : ℕ, F^[n] x₀ < F^[n + 1] x₀) :
    closureOrdinal F x₀ = Ordinal.omega0 := by
  rw [hF.closureOrdinal_eq_iff]
  refine ⟨hF.isFixedPt_transfiniteIter_omega0_of_ωScottContinuous hcont x₀, fun α hα ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  rw [Function.IsFixedPt, transfiniteIter_natCast, ← Function.iterate_succ_apply' F n x₀]
  exact (hstrict n).ne'

/-- If a Scott-continuous inflationary operator grows strictly at every finite stage
(`∀ n : ℕ, F^[n] x₀ < F^[n + 1] x₀`), then its closure ordinal from `x₀` equals `Ordinal.omega0`. -/
theorem IsInflationaryOperator.closureOrdinal_eq_omega0_of_scottContinuous {F : L → L}
    (hF : IsInflationaryOperator F) (hcont : UpperScottContinuous F) {x₀ : L}
    (hstrict : ∀ n : ℕ, F^[n] x₀ < F^[n + 1] x₀) :
    closureOrdinal F x₀ = Ordinal.omega0 :=
  hF.closureOrdinal_eq_omega0_of_ωScottContinuous hcont.ωScottContinuous hstrict

/-- **Transfinite Closure Criterion for Non-$\omega$-Scott-Continuity**: if `Ordinal.omega0 <
closureOrdinal F x₀` for an inflationary operator `F`, then `F` is not $\omega$-Scott-continuous. -/
theorem IsInflationaryOperator.not_ωScottContinuous_of_omega0_lt_closureOrdinal {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ : L} (h : Ordinal.omega0 < closureOrdinal F x₀) :
    ¬ OmegaCompletePartialOrder.ωScottContinuous F :=
  fun hcont ↦ h.not_ge (hF.closureOrdinal_le_omega0_of_ωScottContinuous hcont x₀)

/-- **Transfinite Closure Criterion for Non-Scott-Continuity**: if `Ordinal.omega0 <
closureOrdinal F x₀` for an inflationary operator `F`, then `F` is not Scott-continuous. -/
theorem IsInflationaryOperator.not_scottContinuous_of_omega0_lt_closureOrdinal {F : L → L}
    (hF : IsInflationaryOperator F) {x₀ : L} (h : Ordinal.omega0 < closureOrdinal F x₀) :
    ¬ UpperScottContinuous F :=
  fun hcont ↦ h.not_ge (hF.closureOrdinal_le_omega0_of_scottContinuous hcont x₀)

end ClosureOrdinal

namespace Ideal

section ClosureBenchmarks

/-- Positive `[Nontrivial]` benchmark: the Scott-continuous lifting `Order.Ideal.map Nat.succ`
on `Order.Ideal ℕ` has closure ordinal `Ordinal.omega0` starting from `⊥`. -/
theorem closureOrdinal_map_natSucc_bot :
    Order.closureOrdinal
        (map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ))
        (⊥ : Order.Ideal ℕ) =
      Ordinal.omega0 := by
  refine isInflationaryOperator_map_natSucc.closureOrdinal_eq_omega0_of_scottContinuous
    scottContinuous_map_natSucc fun n ↦ ?_
  have hit : ∀ k : ℕ,
      (map Nat.succ (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ))^[k]
        (⊥ : Order.Ideal ℕ) = principal k := by
    intro k
    have hbot : (⊥ : Order.Ideal ℕ) = principal 0 := rfl
    rw [hbot, ← map_iterate, map_principal]
    have hsucc : Nat.succ^[k] 0 = k := by
      induction k with
      | zero => rfl
      | succ m ihm => simp [Function.iterate_succ_apply', ihm]
    rw [hsucc]
  rw [hit n, hit (n + 1), principal_lt_principal_iff]
  exact Nat.lt_succ_self n

/-- `WithTop.map Nat.succ` is monotone on `WithTop ℕ`. -/
theorem monotone_withTopMap_natSucc : Monotone (WithTop.map Nat.succ) := by
  intro x y hxy
  cases x with
  | top =>
    rw [top_le_iff.mp hxy]
  | coe m =>
    cases y with
    | top => exact le_top
    | coe n =>
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp hxy))

private lemma le_withTopMap_natSucc (x : WithTop ℕ) : x ≤ WithTop.map Nat.succ x := by
  cases x with
  | top => exact le_rfl
  | coe n => exact WithTop.coe_le_coe.mpr (Nat.le_succ n)

/-- Textbook threshold-triggered successor operator on `Order.Ideal (WithTop ℕ)`: jumps to `⊤`
once an ideal contains every finite `(n : WithTop ℕ)` and otherwise applies
`Order.Ideal.map (WithTop.map Nat.succ)`. -/
noncomputable def gatedWithTopSucc (I : Order.Ideal (WithTop ℕ)) : Order.Ideal (WithTop ℕ) :=
  @ite _ (∀ n : ℕ, (n : WithTop ℕ) ∈ I) (Classical.propDecidable _) ⊤
    (map (WithTop.map Nat.succ) monotone_withTopMap_natSucc I)

/-- Definitional formula for `Order.Ideal.gatedWithTopSucc`. -/
theorem gatedWithTopSucc_def (I : Order.Ideal (WithTop ℕ)) :
    gatedWithTopSucc I =
      @ite _ (∀ n : ℕ, (n : WithTop ℕ) ∈ I) (Classical.propDecidable _) ⊤
        (map (WithTop.map Nat.succ) monotone_withTopMap_natSucc I) := rfl

/-- When `I` contains every finite `(n : WithTop ℕ)`, `gatedWithTopSucc I = ⊤`. -/
theorem gatedWithTopSucc_of_forall {I : Order.Ideal (WithTop ℕ)}
    (h : ∀ n : ℕ, (n : WithTop ℕ) ∈ I) :
    gatedWithTopSucc I = ⊤ := by
  rw [gatedWithTopSucc_def, ite_eq_left h]

/-- When some `(n : WithTop ℕ)` is absent from `I`, `gatedWithTopSucc I` reduces to
`map (WithTop.map Nat.succ) monotone_withTopMap_natSucc I`. -/
theorem gatedWithTopSucc_of_not_forall {I : Order.Ideal (WithTop ℕ)}
    (h : ¬ ∀ n : ℕ, (n : WithTop ℕ) ∈ I) :
    gatedWithTopSucc I = map (WithTop.map Nat.succ) monotone_withTopMap_natSucc I := by
  rw [gatedWithTopSucc_def, ite_eq_right h]

/-- `Order.Ideal.gatedWithTopSucc` is an inflationary operator on `Order.Ideal (WithTop ℕ)`. -/
theorem isInflationaryOperator_gatedWithTopSucc :
    Order.IsInflationaryOperator gatedWithTopSucc := by
  refine ⟨fun I J hIJ ↦ ?_, fun I ↦ ?_⟩
  · by_cases hI : ∀ n : ℕ, (n : WithTop ℕ) ∈ I
    · rw [gatedWithTopSucc_of_forall hI, gatedWithTopSucc_of_forall fun n ↦ hIJ (hI n)]
    · by_cases hJ : ∀ n : ℕ, (n : WithTop ℕ) ∈ J
      · rw [gatedWithTopSucc_of_forall hJ]
        exact le_top
      · rw [gatedWithTopSucc_of_not_forall hI, gatedWithTopSucc_of_not_forall hJ]
        exact map_mono _ monotone_withTopMap_natSucc hIJ
  · by_cases hI : ∀ n : ℕ, (n : WithTop ℕ) ∈ I
    · rw [gatedWithTopSucc_of_forall hI]
      exact le_top
    · rw [gatedWithTopSucc_of_not_forall hI]
      exact le_map_of_inflationary le_withTopMap_natSucc I

/-- Finite iterates of `Order.Ideal.gatedWithTopSucc` from `⊥` walk through the finite principal
ideals `Order.Ideal.principal (n : WithTop ℕ)`. -/
theorem gatedWithTopSucc_iterate_bot (n : ℕ) :
    gatedWithTopSucc^[n] (⊥ : Order.Ideal (WithTop ℕ)) = principal (n : WithTop ℕ) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, gatedWithTopSucc_of_not_forall, map_principal]
    · rfl
    · intro hall
      have hle := mem_principal.mp (hall (k + 1))
      exact Nat.not_succ_le_self k (WithTop.coe_le_coe.mp hle)

/-- At stage `Ordinal.omega0`, `Order.transfiniteIter gatedWithTopSucc ⊥ Ordinal.omega0` equals
`⨆ n : ℕ, principal (n : WithTop ℕ)`. -/
theorem transfiniteIter_gatedWithTopSucc_omega0 :
    Order.transfiniteIter gatedWithTopSucc (⊥ : Order.Ideal (WithTop ℕ)) Ordinal.omega0 =
      ⨆ n : ℕ, principal (n : WithTop ℕ) := by
  rw [Order.transfiniteIter_omega0]
  simp_rw [gatedWithTopSucc_iterate_bot]

/-- At stage `Ordinal.omega0 + 1`, `Order.Ideal.gatedWithTopSucc` fires and reaches
`⊤ : Order.Ideal (WithTop ℕ)`. -/
theorem transfiniteIter_gatedWithTopSucc_omega0_add_one :
    Order.transfiniteIter gatedWithTopSucc (⊥ : Order.Ideal (WithTop ℕ)) (Ordinal.omega0 + 1) =
      ⊤ := by
  rw [Order.transfiniteIter_add_one, transfiniteIter_gatedWithTopSucc_omega0]
  exact gatedWithTopSucc_of_forall fun n ↦
    (mem_iSup_principal_of_monotone WithTop.coe_mono).mpr ⟨n, le_rfl⟩

/-- Negative `[Nontrivial]` benchmark: `Order.Ideal.gatedWithTopSucc` on `Order.Ideal (WithTop ℕ)`
has exact closure ordinal `Ordinal.omega0 + 1` starting from `⊥`. -/
theorem closureOrdinal_gatedWithTopSucc_bot :
    Order.closureOrdinal gatedWithTopSucc (⊥ : Order.Ideal (WithTop ℕ)) = Ordinal.omega0 + 1 := by
  rw [isInflationaryOperator_gatedWithTopSucc.closureOrdinal_eq_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [Function.IsFixedPt, transfiniteIter_gatedWithTopSucc_omega0_add_one]
    exact top_unique (isInflationaryOperator_gatedWithTopSucc.le_apply ⊤)
  · rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hα
    rcases hα.lt_or_eq with hlt | rfl
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
      rw [Function.IsFixedPt, Order.transfiniteIter_natCast,
        ← Function.iterate_succ_apply' gatedWithTopSucc n ⊥,
        gatedWithTopSucc_iterate_bot, gatedWithTopSucc_iterate_bot,
        principal_eq_principal_iff]
      exact fun h ↦ Nat.succ_ne_self n (WithTop.coe_inj.mp h)
    · rw [Function.IsFixedPt, ← Order.transfiniteIter_add_one gatedWithTopSucc ⊥ Ordinal.omega0,
        transfiniteIter_gatedWithTopSucc_omega0_add_one, transfiniteIter_gatedWithTopSucc_omega0]
      intro htop
      have hmem :
          (⊤ : WithTop ℕ) ∈
            (⨆ n : ℕ, principal (n : WithTop ℕ) : Order.Ideal (WithTop ℕ)) :=
        htop ▸ trivial
      obtain ⟨n, hn⟩ := (mem_iSup_principal_of_monotone WithTop.coe_mono).mp hmem
      exact WithTop.coe_ne_top (top_le_iff.mp hn)

/-- Negative `[Nontrivial]` benchmark: the closure ordinal of `Order.Ideal.gatedWithTopSucc` from
`⊥` strictly exceeds `Ordinal.omega0`. -/
theorem omega0_lt_closureOrdinal_gatedWithTopSucc_bot :
    Ordinal.omega0 < Order.closureOrdinal gatedWithTopSucc (⊥ : Order.Ideal (WithTop ℕ)) := by
  rw [closureOrdinal_gatedWithTopSucc_bot, ← Order.succ_eq_add_one]
  exact Order.lt_succ Ordinal.omega0

/-- Negative `[Nontrivial]` benchmark: `Order.Ideal.gatedWithTopSucc` is not
$\omega$-Scott-continuous, witnessed directly via its transfinite closure ordinal exceeding
`Ordinal.omega0`. -/
theorem not_ωScottContinuous_gatedWithTopSucc :
    ¬ OmegaCompletePartialOrder.ωScottContinuous gatedWithTopSucc :=
  isInflationaryOperator_gatedWithTopSucc.not_ωScottContinuous_of_omega0_lt_closureOrdinal
    omega0_lt_closureOrdinal_gatedWithTopSucc_bot

/-- Negative `[Nontrivial]` benchmark: `Order.Ideal.gatedWithTopSucc` is not Scott-continuous,
witnessed directly via its transfinite closure ordinal exceeding `Ordinal.omega0`. -/
theorem not_scottContinuous_gatedWithTopSucc : ¬ UpperScottContinuous gatedWithTopSucc :=
  isInflationaryOperator_gatedWithTopSucc.not_scottContinuous_of_omega0_lt_closureOrdinal
    omega0_lt_closureOrdinal_gatedWithTopSucc_bot

end ClosureBenchmarks

end Ideal

end Order
