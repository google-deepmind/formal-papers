module

public import TauCeti.ModelTheory.RelationalConfiguration.LevelSentence
public import TauCeti.ModelTheory.Scott.CharacteristicSentence
public import TauCeti.ModelTheory.Scott.Height

import TauCeti.SetTheory.Ordinal.Family

/-!
# Quantifier Rank of Canonical Scott Formulas and Stratified Barwise–Karp Equivalence

This module evaluates the exact quantifier ranks and universal upper bounds of infinitary coded
connectives, signed atomic test formulas, first-order and infinitary atomic diagrams, canonical
Scott formulas, level-indexed and canonical Scott sentences, and first-order characteristic
sentences of finite structures, culminating in the stratified Barwise–Karp equivalence theorem at
every countable ordinal $\alpha < \omega_1$.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.qrank_inf`,
  `FirstOrder.Language.BoundedFormulaInf.qrank_sup`,
  `FirstOrder.Language.BoundedFormulaInf.qrank_iff`: quantifier rank of binary connectives.
- `FirstOrder.Language.BoundedFormulaInf.qrank_iInfAlong`,
  `FirstOrder.Language.BoundedFormulaInf.qrank_iSupAlong`: quantifier rank of coded infinitary
  conjunctions and disjunctions along an `IndexCoding`.
- `FirstOrder.Language.BoundedFormulaInf.lift_qrank_lt_omega_one`: after lifting to any ordinal
  universe, every $\mathcal{L}_{\omega_1\omega}$ formula has countable quantifier rank strictly
  below $\omega_1$.
- `TauCeti.AtomicIdx.qrank_toFormula_toInf`,
  `TauCeti.qrank_firstOrderAtomicDiagram_toInf`,
  `TauCeti.qrank_atomicDiagram`: atomic test formulas and atomic diagrams have quantifier rank $0$.
- `TauCeti.lift_qrank_scottFormula_le`, `TauCeti.qrank_scottFormula_le`,
  `TauCeti.lift_qrank_scottFormula_of_nonempty`, `TauCeti.qrank_scottFormula_of_nonempty`,
  `TauCeti.lift_qrank_scottFormula_of_isEmpty`, `TauCeti.qrank_scottFormula_of_isEmpty`: universal
  upper bound and exact quantifier-rank evaluations on nonempty and empty carriers for
  `TauCeti.scottFormula`.
- `TauCeti.RelationalConfiguration.lift_qrank_scottSentenceAtLevel_le`,
  `TauCeti.RelationalConfiguration.qrank_scottSentenceAtLevel_le`,
  `TauCeti.RelationalConfiguration.lift_qrank_scottSentenceAtLevel_of_nonempty`,
  `TauCeti.RelationalConfiguration.qrank_scottSentenceAtLevel_of_nonempty`: quantifier-rank bounds
  and exact evaluations for level sentences of relational configurations.
- `TauCeti.lift_qrank_scottSentenceAt_le`, `TauCeti.qrank_scottSentenceAt_le`,
  `TauCeti.lift_qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0`,
  `TauCeti.qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0`,
  `TauCeti.lift_qrank_scottSentence_le_internalScottRank_add_omega0`,
  `TauCeti.qrank_scottSentence_lt_omega_one`,
  `TauCeti.lift_qrank_scottSentenceAt_of_nonempty`, `TauCeti.qrank_scottSentenceAt_of_nonempty`,
  `TauCeti.lift_qrank_scottSentence_of_nonempty`, `TauCeti.qrank_scottSentence_of_nonempty`,
  `TauCeti.qrank_scottSentenceAt_of_isEmpty`, `TauCeti.qrank_scottSentence_of_isEmpty`,
  `TauCeti.qrank_characteristicSentence_toInf`: quantifier-rank bounds and exact evaluations for
  level-indexed Scott sentences, canonical Scott sentences, and first-order characteristic
  sentences of finite structures.
- `TauCeti.bfEquiv_iff_forall_qrank_le_realize_iff`,
  `TauCeti.bfEquiv_iff_forall_qrank_le_realize_iff_uzero`,
  `TauCeti.bfEquiv_elim0_iff_forall_sentence_qrank_le`,
  `TauCeti.bfEquiv_elim0_iff_forall_sentence_qrank_le_uzero`,
  `TauCeti.nonempty_equiv_iff_forall_sentence_qrank_le_scottHeight`: the stratified Barwise–Karp
  equivalence theorem at countable ordinals and isomorphism characterization at the Scott height.

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u' uι uκ w w' o

open FirstOrder FirstOrder.Language TauCeti Ordinal
open scoped Ordinal

namespace FirstOrder.Language.BoundedFormulaInf

section DerivedConnectives

variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}

/-- The quantifier rank of a binary conjunction is the maximum of the quantifier ranks of its
conjuncts. -/
@[simp, grind =]
theorem qrank_inf {φ ψ : L.BoundedFormulaInf ι α n} :
    (φ ⊓ ψ).qrank = max φ.qrank ψ.qrank := by
  rw [inf_def, qrank_not, qrank_imp, qrank_not]

/-- The quantifier rank of a binary disjunction is the maximum of the quantifier ranks of its
disjuncts. -/
@[simp, grind =]
theorem qrank_sup {φ ψ : L.BoundedFormulaInf ι α n} :
    (φ ⊔ ψ).qrank = max φ.qrank ψ.qrank := by
  rw [sup_def, qrank_imp, qrank_not]

/-- The quantifier rank of a biconditional is the maximum of the quantifier ranks of its two
sides. -/
@[simp, grind =]
theorem qrank_iff {φ ψ : L.BoundedFormulaInf ι α n} :
    (φ.iff ψ).qrank = max φ.qrank ψ.qrank := by
  rw [iff_def, qrank_inf, qrank_imp, qrank_imp, max_comm ψ.qrank φ.qrank, max_self]

end DerivedConnectives

section CodedConnectives

variable {L : Language.{u, v}} {ι : Type uι} {κ : Type uκ} {α : Type u'} {n : ℕ}

private theorem qrank_pad_eq_iSup (c : IndexCoding ι κ)
    {d : L.BoundedFormulaInf κ α n} (hd : d.qrank = 0)
    (φs : ι → L.BoundedFormulaInf κ α n) :
    (⨆ k, (c.pad d φs k).qrank) = ⨆ i, (φs i).qrank := by
  have : Small.{uκ} ι := small_of_injective c.encode_injective
  refine le_antisymm (Ordinal.iSup_le fun k ↦ ?_) (Ordinal.iSup_le fun i ↦ ?_)
  · rcases hdec : c.decode k with _ | i
    · rw [c.pad_of_decode_none hdec, hd]
      exact Ordinal.bot_eq_zero ▸ bot_le
    · rw [c.pad_of_decode_some hdec]
      exact le_ciSup Ordinal.bddAbove_of_small i
  · have hb := Ordinal.le_iSup (fun k ↦ (c.pad d φs k).qrank) (c.encode i)
    rwa [IndexCoding.pad_encode] at hb

/-- The quantifier rank of a coded conjunction along `c` equals the supremum of the quantifier
ranks of its indexed branches, since `⊤`-padding has quantifier rank `0`. -/
@[simp, grind =]
theorem qrank_iInfAlong (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    (iInfAlong c φs).qrank = ⨆ i, (φs i).qrank := by
  rw [iInfAlong_def, qrank_iInf]
  exact qrank_pad_eq_iSup c qrank_top φs

/-- The quantifier rank of a coded disjunction along `c` equals the supremum of the quantifier
ranks of its indexed branches, since `⊥`-padding has quantifier rank `0`. -/
@[simp, grind =]
theorem qrank_iSupAlong (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    (iSupAlong c φs).qrank = ⨆ i, (φs i).qrank := by
  rw [iSupAlong_def, qrank_iSup]
  exact qrank_pad_eq_iSup c qrank_bot φs

end CodedConnectives

section CountableBranching

variable {L : Language.{u, v}} {α : Type u'}

/-- After lifting to any ordinal universe, the quantifier rank of a bounded formula of
$\mathcal{L}_{\omega_1\omega}$ remains strictly below $\omega_1$. -/
theorem lift_qrank_lt_omega_one {n : ℕ} (φ : L.BoundedFormulaω α n) :
    Ordinal.lift.{o} φ.qrank < ω₁ :=
  Ordinal.lift_lt_omega_one.mpr (qrank_lt_omega_one φ)

end CountableBranching

end FirstOrder.Language.BoundedFormulaInf

namespace TauCeti

section AtomicDiagram

private theorem toInf_top_eq {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ} :
    (⊤ : L.BoundedFormula α n).toInf = (⊤ : L.BoundedFormulaInf ι α n) := by
  change (BoundedFormula.falsum.not : L.BoundedFormula α n).toInf = _
  rw [BoundedFormula.toInf_not, BoundedFormula.toInf_falsum, BoundedFormulaInf.top_def]

private theorem toInf_bot_eq {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ} :
    (⊥ : L.BoundedFormula α n).toInf = (⊥ : L.BoundedFormulaInf ι α n) := by
  change (BoundedFormula.falsum : L.BoundedFormula α n).toInf = _
  rw [BoundedFormula.toInf_falsum, BoundedFormulaInf.bot_def]

private theorem toInf_inf_eq {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).toInf = (φ.toInf ⊓ ψ.toInf : L.BoundedFormulaInf ι α n) := by
  change ((φ.imp ψ.not).not : L.BoundedFormula α n).toInf = _
  rw [BoundedFormula.toInf_not, BoundedFormula.toInf_imp, BoundedFormula.toInf_not,
    BoundedFormulaInf.inf_def]

private theorem toInf_sup_eq {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).toInf = (φ.toInf ⊔ ψ.toInf : L.BoundedFormulaInf ι α n) := by
  change (φ.not.imp ψ : L.BoundedFormula α n).toInf = _
  rw [BoundedFormula.toInf_imp, BoundedFormula.toInf_not, BoundedFormulaInf.sup_def]

private theorem qrank_iInf_toInf_eq_zero {L : Language.{u, v}} {ι : Type uι} {α : Type u'}
    {β : Type*} [Finite β] {n : ℕ} {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (BoundedFormula.toInf (ι := ι) (f b)).qrank = 0) :
    (BoundedFormula.toInf (ι := ι) (BoundedFormula.iInf f)).qrank = 0 := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β,
      (BoundedFormula.toInf (ι := ι) ((l.map f).foldr (· ⊓ ·) ⊤)).qrank = 0 from this _
  intro l
  induction l with
  | nil => simp [toInf_top_eq]
  | cons b l ih => simp [toInf_inf_eq, hf b, ih]

private theorem qrank_iSup_toInf_eq_zero {L : Language.{u, v}} {ι : Type uι} {α : Type u'}
    {β : Type*} [Finite β] {n : ℕ} {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (BoundedFormula.toInf (ι := ι) (f b)).qrank = 0) :
    (BoundedFormula.toInf (ι := ι) (BoundedFormula.iSup f)).qrank = 0 := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β,
      (BoundedFormula.toInf (ι := ι) ((l.map f).foldr (· ⊔ ·) ⊥)).qrank = 0 from this _
  intro l
  induction l with
  | nil => simp [toInf_bot_eq]
  | cons b l ih => simp [toInf_sup_eq, hf b, ih]

private theorem AtomicIdx.foRank_toFormula {L : Language.{u, v}} {n : ℕ} (i : AtomicIdx L n) :
    i.toFormula.foRank = 0 := by
  cases i <;> simp

/-- Every atomic test formula in `AtomicIdx L n` embeds into $\mathcal{L}_{I\omega}$ with
quantifier rank $0$. -/
@[grind =]
theorem AtomicIdx.qrank_toFormula_toInf {L : Language.{u, v}} {ι : Type uι} {n : ℕ}
    (i : AtomicIdx L n) :
    (BoundedFormula.toInf (ι := ι) i.toFormula).qrank = 0 := by
  cases i <;> simp

/-- Over a language with finitely many relation symbols, the infinitary embedding of the
first-order atomic diagram of any finite tuple has quantifier rank $0$. -/
@[grind =]
theorem qrank_firstOrderAtomicDiagram_toInf {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {ι : Type uι} {n : ℕ} {M : Type w} [L.Structure M] (a : Fin n → M) :
    (BoundedFormula.toInf (ι := ι) (firstOrderAtomicDiagram (L := L) a)).qrank = 0 := by
  classical
  rw [firstOrderAtomicDiagram_def]
  refine qrank_iInf_toInf_eq_zero fun i ↦ ?_
  by_cases h : i.Holds a <;> simp [h, AtomicIdx.foRank_toFormula]

/-- Over a language with countably many relation symbols, the infinitary atomic diagram of any
finite tuple has quantifier rank $0$. -/
@[simp, grind =]
theorem qrank_atomicDiagram {L : Language.{u, v}} [Countable (Σ k, L.Relations k)]
    {n : ℕ} {M : Type w} [L.Structure M] (a : Fin n → M) :
    (atomicDiagram (L := L) a).qrank = 0 := by
  classical
  rw [atomicDiagram_def, BoundedFormulaInf.qrank_iInfAlong]
  refine Ordinal.iSup_eq_zero_iff.mpr fun i ↦ ?_
  by_cases h : i.Holds a <;> simp [h, AtomicIdx.foRank_toFormula]

end AtomicDiagram

section CountableScottFormula

variable {L : Language.{u, v}} [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M] [Countable M]

/-- For any countable $\mathcal{L}$-structure $M$ over a language with countably many relation
symbols, any $n$-tuple $a \in M^n$, and any ordinal $\alpha$, the lifted quantifier rank of the
canonical Scott formula $\varphi^M_{a,\alpha}$ is at most $\alpha$. -/
theorem lift_qrank_scottFormula_le {n : ℕ} (a : Fin n → M) (α : Ordinal.{o}) :
    Ordinal.lift.{o} (scottFormula (L := L) a α).qrank ≤ α := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero => simp
  | add_one α ih =>
    rw [scottFormula_add_one]
    simp only [BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_iInfAlong,
      BoundedFormulaInf.qrank_ex, BoundedFormulaInf.qrank_all, BoundedFormulaInf.qrank_iSupAlong,
      Order.succ_eq_add_one]
    rw [Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
      Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h)]
    refine max_le ((ih a).trans le_self_add) (max_le ?_ ?_)
    · rw [TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le fun x ↦ by
        rw [Ordinal.lift_add_one]
        exact add_le_add_left (ih (Fin.snoc a x)) 1
    · rw [Ordinal.lift_add_one, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
      exact add_le_add_left (Ordinal.iSup_le fun x ↦ ih (Fin.snoc a x)) 1
  | limit α hlim ih =>
    by_cases hα : α < ω₁
    · have : Countable (Set.Iio α) := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
      rw [scottFormula_limit a hlim hα, BoundedFormulaInf.qrank_iInfAlong,
        TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le fun β ↦ (ih β.val β.property a).trans β.property.le
    · exact (BoundedFormulaInf.lift_qrank_lt_omega_one _).le.trans (not_lt.mp hα)

/-- Universe-$0$ specialization of `lift_qrank_scottFormula_le`: the quantifier rank of
$\varphi^M_{a,\alpha}$ is at most $\alpha$ for every ordinal $\alpha$ in universe $0$. -/
theorem qrank_scottFormula_le {n : ℕ} (a : Fin n → M) (α : Ordinal.{0}) :
    (scottFormula (L := L) a α).qrank ≤ α := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottFormula_le (L := L) a α

/-- On a nonempty countable $\mathcal{L}$-structure $M$, for every tuple $a \in M^n$ and every
countable ordinal $\alpha < \omega_1$, the lifted quantifier rank of $\varphi^M_{a,\alpha}$ equals
$\alpha$. -/
theorem lift_qrank_scottFormula_of_nonempty [Nonempty M] {n : ℕ} (a : Fin n → M)
    {α : Ordinal.{o}} (hα : α < ω₁) :
    Ordinal.lift.{o} (scottFormula (L := L) a α).qrank = α := by
  refine le_antisymm (lift_qrank_scottFormula_le (L := L) a α) ?_
  obtain ⟨x₀⟩ := ‹Nonempty M›
  induction α using Ordinal.limitRecOn generalizing n with
  | zero => exact zero_le
  | add_one α ih =>
    have hα' : α < ω₁ := (lt_add_one α).trans hα
    rw [scottFormula_add_one]
    simp only [BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_iInfAlong,
      BoundedFormulaInf.qrank_ex, Order.succ_eq_add_one]
    have hbranch :
        α + 1 ≤ Ordinal.lift.{o} ((scottFormula (L := L) (Fin.snoc a x₀) α).qrank + 1) := by
      rw [Ordinal.lift_add_one]
      exact add_le_add_left (ih (Fin.snoc a x₀) hα').ge 1
    refine hbranch.trans (Ordinal.lift_le.mpr ?_)
    exact (Ordinal.le_iSup (fun x : M ↦ (scottFormula (L := L) (Fin.snoc a x) α).qrank + 1)
      x₀).trans ((le_max_left _ _).trans (le_max_right _ _))
  | limit α hlim ih =>
    have : Countable (Set.Iio α) := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
    rw [scottFormula_limit a hlim hα, BoundedFormulaInf.qrank_iInfAlong,
      TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine hlim.le_iff_forall_le.mpr fun γ hγ ↦ ?_
    have hγ1 : γ + 1 < α := hlim.add_one_lt hγ
    have hbranch := (ih (γ + 1) hγ1 a (hγ1.trans hα)).ge
    exact (le_self_add.trans hbranch).trans
      (Ordinal.le_iSup (fun β : Set.Iio α ↦ Ordinal.lift.{o} (scottFormula (L := L) a β.val).qrank)
        ⟨γ + 1, hγ1⟩)

/-- Universe-$0$ specialization of `lift_qrank_scottFormula_of_nonempty`: on a nonempty countable
structure $M$, `(scottFormula a α).qrank = α` for every $\alpha < \omega_1$ in universe $0$. -/
theorem qrank_scottFormula_of_nonempty [Nonempty M] {n : ℕ} (a : Fin n → M)
    {α : Ordinal.{0}} (hα : α < ω₁) :
    (scottFormula (L := L) a α).qrank = α := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottFormula_of_nonempty (L := L) a hα

end CountableScottFormula

section EmptyScottFormula

variable {L : Language.{u, v}} [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M] [IsEmpty M]

/-- On an empty $\mathcal{L}$-structure $M$, for the empty tuple $a : \mathrm{Fin}\,0 \to M$ and
every countable ordinal $\alpha < \omega_1$, the lifted quantifier rank of $\varphi^M_{a,\alpha}$
equals $\min(\alpha, 1)$. -/
theorem lift_qrank_scottFormula_of_isEmpty (a : Fin 0 → M)
    {α : Ordinal.{o}} (hα : α < ω₁) :
    Ordinal.lift.{o} (scottFormula (L := L) a α).qrank = min α 1 := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    have hmin : min (α + 1) 1 = 1 := min_eq_right (le_add_of_nonneg_left zero_le)
    rw [hmin]
    refine le_antisymm ?_ ?_
    · rw [scottFormula_add_one]
      simp only [BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_iInfAlong,
        BoundedFormulaInf.qrank_ex, BoundedFormulaInf.qrank_all, BoundedFormulaInf.qrank_iSupAlong,
        Order.succ_eq_add_one, iSup_of_empty, Ordinal.bot_eq_zero, zero_add]
      rw [Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
        Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h), Ordinal.lift_zero, Ordinal.lift_one]
      exact max_le ((ih ((lt_add_one α).trans hα)).le.trans (min_le_right α 1))
        (max_le zero_le le_rfl)
    · rw [scottFormula_add_one]
      simp only [BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_all,
        BoundedFormulaInf.qrank_iSupAlong, Order.succ_eq_add_one, iSup_of_empty,
        Ordinal.bot_eq_zero, zero_add]
      have hle : (1 : Ordinal.{0}) ≤
          max (scottFormula (L := L) a α).qrank
            (max (BoundedFormulaInf.iInfAlong
              (IndexCoding.ofEncodableWith (Encodable.ofCountable M))
              (fun x ↦ (scottFormula (L := L) (Fin.snoc a x) α).ex)).qrank 1) :=
        (le_max_right _ _).trans (le_max_right _ _)
      simpa only [Ordinal.lift_one] using Ordinal.lift_le.{o}.mpr hle
  | limit α hlim ih =>
    have : Countable (Set.Iio α) := (Cardinal.countable_Iio_of_lt_omega_one hα).to_subtype
    have h1lt : (1 : Ordinal.{o}) < α :=
      Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
    rw [min_eq_right h1lt.le, scottFormula_limit a hlim hα, BoundedFormulaInf.qrank_iInfAlong,
      TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine le_antisymm ?_ ?_
    · exact Ordinal.iSup_le fun β ↦
        (ih β.val β.property (β.property.trans hα)).le.trans (min_le_right β.val 1)
    · have hb := Ordinal.le_iSup
        (fun β : Set.Iio α ↦ Ordinal.lift.{o} (scottFormula (L := L) a β.val).qrank) ⟨1, h1lt⟩
      rwa [ih 1 h1lt (h1lt.trans hα), min_self] at hb

/-- Universe-$0$ specialization of `lift_qrank_scottFormula_of_isEmpty`: on an empty structure $M$,
`(scottFormula a α).qrank = min α 1` for every $\alpha < \omega_1$ in universe $0$. -/
theorem qrank_scottFormula_of_isEmpty (a : Fin 0 → M)
    {α : Ordinal.{0}} (hα : α < ω₁) :
    (scottFormula (L := L) a α).qrank = min α 1 := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottFormula_of_isEmpty (L := L) a hα

end EmptyScottFormula

namespace RelationalConfiguration

section LevelSentence

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {V : Type w} [Countable V]

/-- For any relational configuration $c$ on a countable carrier $V$ and any ordinal $\alpha$, the
lifted quantifier rank of the level sentence `c.scottSentenceAtLevel α` is at most $\alpha$. -/
theorem lift_qrank_scottSentenceAtLevel_le (c : RelationalConfiguration L V) (α : Ordinal.{o}) :
    Ordinal.lift.{o} (c.scottSentenceAtLevel α).qrank ≤ α := by
  rw [scottSentenceAtLevel_def]
  let _ := c.toStructure
  exact lift_qrank_scottFormula_le (L := L) (Fin.elim0 : Fin 0 → V) α

/-- Universe-$0$ specialization of `lift_qrank_scottSentenceAtLevel_le`. -/
theorem qrank_scottSentenceAtLevel_le (c : RelationalConfiguration L V) (α : Ordinal.{0}) :
    (c.scottSentenceAtLevel α).qrank ≤ α := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottSentenceAtLevel_le c α

/-- On a nonempty countable carrier $V$, for any relational configuration $c$ and any countable
ordinal $\alpha < \omega_1$, the lifted quantifier rank of `c.scottSentenceAtLevel α` equals
$\alpha$. -/
theorem lift_qrank_scottSentenceAtLevel_of_nonempty [Nonempty V] (c : RelationalConfiguration L V)
    {α : Ordinal.{o}} (hα : α < ω₁) :
    Ordinal.lift.{o} (c.scottSentenceAtLevel α).qrank = α := by
  rw [scottSentenceAtLevel_def]
  let _ := c.toStructure
  exact lift_qrank_scottFormula_of_nonempty (L := L) (Fin.elim0 : Fin 0 → V) hα

/-- Universe-$0$ specialization of `lift_qrank_scottSentenceAtLevel_of_nonempty`. -/
theorem qrank_scottSentenceAtLevel_of_nonempty [Nonempty V] (c : RelationalConfiguration L V)
    {α : Ordinal.{0}} (hα : α < ω₁) :
    (c.scottSentenceAtLevel α).qrank = α := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottSentenceAtLevel_of_nonempty c hα

end LevelSentence

end RelationalConfiguration

section CountableScottSentenceAt

variable {L : Language.{u, v}} [Countable (Σ k, L.Relations k)]
variable (M : Type w) [L.Structure M] [Countable M]

/-- For any countable $\mathcal{L}$-structure $M$ over a language with countably many relation
symbols and any ordinal $\alpha$, the lifted quantifier rank of the level-$\alpha$ Scott sentence
`scottSentenceAt M α` is at most $\alpha + \omega$. -/
theorem lift_qrank_scottSentenceAt_le (α : Ordinal.{o}) :
    Ordinal.lift.{o} (scottSentenceAt (L := L) M α).qrank ≤ α + ω := by
  rw [scottSentenceAt_def, BoundedFormulaInf.qrank_inf,
    Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h)]
  refine max_le
    ((lift_qrank_scottFormula_le (L := L) (Fin.elim0 : Fin 0 → M) α).trans le_self_add) ?_
  rw [BoundedFormulaInf.qrank_iInfAlong, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun p ↦ ?_
  rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp, Ordinal.lift_add,
    Ordinal.lift_natCast, Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h)]
  have hfin : (1 : Ordinal.{o}) + p.1 ≤ ω := by
    exact_mod_cast (Ordinal.natCast_lt_omega0 (1 + p.1)).le
  calc max (Ordinal.lift.{o} (scottFormula (L := L) p.2 α).qrank)
          (Ordinal.lift.{o} (scottFormula (L := L) p.2 (α + 1)).qrank) + p.1
      ≤ (α + 1) + p.1 := add_le_add_left
        (max_le ((lift_qrank_scottFormula_le (L := L) p.2 α).trans le_self_add)
          (lift_qrank_scottFormula_le (L := L) p.2 (α + 1))) p.1
    _ = α + (1 + (p.1 : Ordinal.{o})) := by rw [add_assoc]
    _ ≤ α + ω := add_le_add_right hfin α

/-- Universe-$0$ specialization of `lift_qrank_scottSentenceAt_le`. -/
theorem qrank_scottSentenceAt_le (α : Ordinal.{0}) :
    (scottSentenceAt (L := L) M α).qrank ≤ α + ω := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottSentenceAt_le (L := L) M α

/-- On a nonempty countable $\mathcal{L}$-structure $M$, for every countable ordinal
$\alpha < \omega_1$, the lifted quantifier rank of `scottSentenceAt M α` equals
$\alpha + \omega$. -/
theorem lift_qrank_scottSentenceAt_of_nonempty [Nonempty M] {α : Ordinal.{o}} (hα : α < ω₁) :
    Ordinal.lift.{o} (scottSentenceAt (L := L) M α).qrank = α + ω := by
  refine le_antisymm (lift_qrank_scottSentenceAt_le (L := L) M α) ?_
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hsucc : α + 1 < ω₁ := (Cardinal.isSuccLimit_omega 1).add_one_lt hα
  have hsup : α + ω = ⨆ n : ℕ, α + (n : Ordinal.{o}) := by
    rw [← Ordinal.add_iSup, Ordinal.iSup_natCast]
  rw [hsup]
  refine Ordinal.iSup_le fun n ↦ ?_
  let a : Fin n → M := fun _ ↦ x₀
  have hbranch : α + n ≤ Ordinal.lift.{o}
      (((scottFormula (L := L) a α).imp (scottFormula (L := L) a (α + 1))).alls).qrank := by
    rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp, Ordinal.lift_add,
      Ordinal.lift_natCast, Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
      lift_qrank_scottFormula_of_nonempty (L := L) a hα,
      lift_qrank_scottFormula_of_nonempty (L := L) a hsucc,
      max_eq_right le_self_add, add_assoc]
    exact add_le_add_right le_add_self α
  refine hbranch.trans ?_
  rw [scottSentenceAt_def, BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_iInfAlong]
  exact Ordinal.lift_le.mpr ((Ordinal.le_iSup
    (fun p : Σ k, Fin k → M ↦
      (((scottFormula (L := L) p.2 α).imp (scottFormula (L := L) p.2 (α + 1))).alls).qrank)
      ⟨n, a⟩).trans (le_max_right _ _))

/-- Universe-$0$ specialization of `lift_qrank_scottSentenceAt_of_nonempty`. -/
theorem qrank_scottSentenceAt_of_nonempty [Nonempty M] {α : Ordinal.{0}} (hα : α < ω₁) :
    (scottSentenceAt (L := L) M α).qrank = α + ω := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottSentenceAt_of_nonempty (L := L) M hα

end CountableScottSentenceAt

section EmptyScottSentenceAt

variable {L : Language.{u, v}} [Countable (Σ k, L.Relations k)]
variable (M : Type w) [L.Structure M] [IsEmpty M]

/-- On an empty $\mathcal{L}$-structure $M$, for every countable ordinal $\alpha < \omega_1$, the
quantifier rank of `scottSentenceAt M α` equals $1$. -/
theorem qrank_scottSentenceAt_of_isEmpty {α : Ordinal.{o}} (hα : α < ω₁) :
    (scottSentenceAt (L := L) M α).qrank = 1 := by
  have hsucc : α + 1 < ω₁ := (Cardinal.isSuccLimit_omega 1).add_one_lt hα
  rw [← Ordinal.lift_inj.{o, 0}, Ordinal.lift_one]
  rw [scottSentenceAt_def, BoundedFormulaInf.qrank_inf, BoundedFormulaInf.qrank_iInfAlong,
    Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
    TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine le_antisymm (max_le ?_ (Ordinal.iSup_le fun p ↦ ?_)) ?_
  · exact (lift_qrank_scottFormula_of_isEmpty (L := L) (Fin.elim0 : Fin 0 → M) hα).le.trans
      (min_le_right α 1)
  · rcases p with ⟨_ | n, a⟩
    · rw [BoundedFormulaInf.qrank_alls, Nat.cast_zero, add_zero, BoundedFormulaInf.qrank_imp,
        Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
        lift_qrank_scottFormula_of_isEmpty (L := L) a hα,
        lift_qrank_scottFormula_of_isEmpty (L := L) a hsucc]
      exact max_le (min_le_right α 1) (min_le_right (α + 1) 1)
    · exact isEmptyElim (a 0)
  · refine le_trans ?_ (le_max_right _ _)
    have hb := Ordinal.le_iSup
      (fun p : Σ k, Fin k → M ↦
        Ordinal.lift.{o}
          (((scottFormula (L := L) p.2 α).imp (scottFormula (L := L) p.2 (α + 1))).alls).qrank)
      ⟨0, Fin.elim0⟩
    refine le_trans ?_ hb
    rw [BoundedFormulaInf.qrank_alls, Nat.cast_zero, add_zero, BoundedFormulaInf.qrank_imp,
      Monotone.map_max (fun _ _ h ↦ Ordinal.lift_le.mpr h),
      lift_qrank_scottFormula_of_isEmpty (L := L) (Fin.elim0 : Fin 0 → M) hsucc,
      min_eq_right (le_add_of_nonneg_left zero_le)]
    exact le_max_right _ _

end EmptyScottSentenceAt

section CanonicalScottSentence

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]

/-- For any countable relational $\mathcal{L}$-structure $M$ over a language with countably many
relation symbols, the lifted quantifier rank of its canonical Scott sentence `scottSentence M` is
at most $\alpha_{\mathrm{stab}}(M) + \omega$. -/
theorem lift_qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0
    (M : Type w) [L.Structure M] [Countable M] :
    Ordinal.lift.{w} (scottSentence (L := L) M).qrank ≤
      selfStabilizationOrdinal (L := L) M + ω := by
  rw [scottSentence_def]
  exact lift_qrank_scottSentenceAt_le (L := L) M (selfStabilizationOrdinal (L := L) M)

/-- Universe-$0$ specialization of
`lift_qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0` for countable structures in
`Type`. -/
theorem qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0
    (M : Type) [L.Structure M] [Countable M] :
    (scottSentence (L := L) M).qrank ≤ selfStabilizationOrdinal (L := L) M + ω := by
  simpa only [Ordinal.lift_uzero] using
    lift_qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0 (L := L) M

/-- For any countable relational $\mathcal{L}$-structure $M$ over a language with countably many
relation symbols, the lifted quantifier rank of `scottSentence M` is at most
$\mathrm{SR}_{\mathrm{int}}(M) + \omega$. -/
theorem lift_qrank_scottSentence_le_internalScottRank_add_omega0
    (M : Type w) [L.Structure M] [Countable M] :
    Ordinal.lift.{w} (scottSentence (L := L) M).qrank ≤
      internalScottRank (L := L) M + ω :=
  (lift_qrank_scottSentence_le_selfStabilizationOrdinal_add_omega0 (L := L) M).trans
    (add_le_add_left (selfStabilizationOrdinal_le_internalScottRank (L := L)) ω)

/-- The canonical Scott sentence of any countable relational $\mathcal{L}$-structure over a
language with countably many relation symbols has countable quantifier rank strictly below
$\omega_1$. -/
theorem qrank_scottSentence_lt_omega_one
    (M : Type w) [L.Structure M] [Countable M] :
    (scottSentence (L := L) M).qrank < ω₁ :=
  BoundedFormulaInf.qrank_lt_omega_one _

/-- On a nonempty countable relational $\mathcal{L}$-structure $M$ over a language with countably
many relation symbols, the lifted quantifier rank of `scottSentence M` equals
$\alpha_{\mathrm{stab}}(M) + \omega$. -/
theorem lift_qrank_scottSentence_of_nonempty
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] :
    Ordinal.lift.{w} (scottSentence (L := L) M).qrank =
      selfStabilizationOrdinal (L := L) M + ω := by
  rw [scottSentence_def]
  exact lift_qrank_scottSentenceAt_of_nonempty (L := L) M
    (selfStabilizationOrdinal_lt_omega_one (L := L) M)

/-- Universe-$0$ specialization of `lift_qrank_scottSentence_of_nonempty` for nonempty countable
structures in `Type`. -/
theorem qrank_scottSentence_of_nonempty
    (M : Type) [L.Structure M] [Countable M] [Nonempty M] :
    (scottSentence (L := L) M).qrank = selfStabilizationOrdinal (L := L) M + ω := by
  simpa only [Ordinal.lift_uzero] using lift_qrank_scottSentence_of_nonempty (L := L) M

/-- On an empty relational $\mathcal{L}$-structure $M$ over a language with countably many relation
symbols, the canonical Scott sentence `scottSentence M` has quantifier rank $1$. -/
theorem qrank_scottSentence_of_isEmpty
    (M : Type w) [L.Structure M] [IsEmpty M] :
    (scottSentence (L := L) M).qrank = 1 := by
  rw [scottSentence_def]
  exact qrank_scottSentenceAt_of_isEmpty (L := L) M
    (selfStabilizationOrdinal_lt_omega_one (L := L) M)

end CanonicalScottSentence

section CharacteristicSentence

/-- Over a language with finitely many relation symbols, the infinitary embedding of the
first-order characteristic sentence `characteristicSentence M` of a finite structure $M$ has
quantifier rank $|M| + 1$ (including when $M$ is empty). -/
@[grind =]
theorem qrank_characteristicSentence_toInf {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {ι : Type uι} (M : Type w) [L.Structure M] [Finite M] :
    (BoundedFormula.toInf (ι := ι) (characteristicSentence (L := L) M)).qrank =
      (Nat.card M + 1 : ℕ) := by
  rw [characteristicSentence_def, BoundedFormula.toInf_exs, BoundedFormulaInf.qrank_exs,
    toInf_inf_eq, BoundedFormulaInf.qrank_inf,
    qrank_firstOrderAtomicDiagram_toInf, BoundedFormula.toInf_all,
    BoundedFormulaInf.qrank_all, qrank_iSup_toInf_eq_zero]
  · simp [Order.succ_eq_add_one, Nat.cast_add_one_comm]
  · intro i
    change (BoundedFormula.toInf (ι := ι) (BoundedFormula.equal _ _)).qrank = 0
    simp

end CharacteristicSentence

section StratifiedBarwiseKarp

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {M : Type w} [L.Structure M] [Countable M]
variable {N : Type w'} [L.Structure N]

/-- **Stratified Barwise–Karp equivalence for tuples**: at any countable ordinal
$\alpha < \omega_1$, an $n$-tuple $a$ in a countable relational $\mathcal{L}$-structure $M$ and an
$n$-tuple $b$ in an arbitrary $\mathcal{L}$-structure $N$ satisfy
$a \equiv^{\mathrm{bf}}_{\alpha} b$ if and only if they agree on every bounded
$\mathcal{L}_{\omega_1\omega}$-formula with $n$ bound variables and no free variables of lifted
quantifier rank at most $\alpha$. -/
theorem bfEquiv_iff_forall_qrank_le_realize_iff {n : ℕ} {α : Ordinal.{o}} (hα : α < ω₁)
    (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := L) α n a b ↔
      ∀ ψ : L.BoundedFormulaω Empty n, Ordinal.lift.{o} ψ.qrank ≤ α →
        (ψ.Realize Empty.elim a ↔ ψ.Realize Empty.elim b) := by
  refine ⟨fun hab ψ hψ ↦ ?_, fun h ↦ ?_⟩
  · refine hab.realize_iff_of_qrank_le ψ ?_ Empty.elim Empty.elim
    simpa only [Ordinal.lift_uzero] using hψ
  · have hreal := h (scottFormula (L := L) a α) (lift_qrank_scottFormula_le (L := L) a α)
    rwa [realize_scottFormula_iff_bfEquiv a a hα, realize_scottFormula_iff_bfEquiv a b hα,
      iff_true_intro (BFEquiv.refl α a), true_iff] at hreal

/-- Universe-$0$ specialization of `bfEquiv_iff_forall_qrank_le_realize_iff` avoiding `Ordinal.lift`
on the quantifier rank. -/
theorem bfEquiv_iff_forall_qrank_le_realize_iff_uzero {n : ℕ} {α : Ordinal.{0}} (hα : α < ω₁)
    (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := L) α n a b ↔
      ∀ ψ : L.BoundedFormulaω Empty n, ψ.qrank ≤ α →
        (ψ.Realize Empty.elim a ↔ ψ.Realize Empty.elim b) := by
  simpa only [Ordinal.lift_uzero] using bfEquiv_iff_forall_qrank_le_realize_iff hα a b

/-- **Stratified Barwise–Karp equivalence for sentences**: at any countable ordinal
$\alpha < \omega_1$, the empty tuples of a countable relational $\mathcal{L}$-structure $M$ and an
arbitrary $\mathcal{L}$-structure $N$ are back-and-forth equivalent at depth $\alpha$ if and only
if $M$ and $N$ satisfy the same $\mathcal{L}_{\omega_1\omega}$-sentences of lifted quantifier rank
at most $\alpha$. -/
theorem bfEquiv_elim0_iff_forall_sentence_qrank_le {α : Ordinal.{o}} (hα : α < ω₁) :
    BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ σ : L.Sentenceω, Ordinal.lift.{o} σ.qrank ≤ α →
        (SentenceInf.Realize σ M ↔ SentenceInf.Realize σ N) := by
  rw [bfEquiv_iff_forall_qrank_le_realize_iff hα]
  refine forall_congr' fun σ ↦ imp_congr_right fun _ ↦ ?_
  simp only [SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0]

/-- Universe-$0$ specialization of `bfEquiv_elim0_iff_forall_sentence_qrank_le` avoiding
`Ordinal.lift` on the quantifier rank. -/
theorem bfEquiv_elim0_iff_forall_sentence_qrank_le_uzero {α : Ordinal.{0}} (hα : α < ω₁) :
    BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ σ : L.Sentenceω, σ.qrank ≤ α →
        (SentenceInf.Realize σ M ↔ SentenceInf.Realize σ N) := by
  simpa only [Ordinal.lift_uzero] using bfEquiv_elim0_iff_forall_sentence_qrank_le hα

/-- Two countable relational $\mathcal{L}$-structures $M$ and $N$ (in arbitrary universes) over a
language with countably many relation symbols are isomorphic if and only if they satisfy the same
$\mathcal{L}_{\omega_1\omega}$-sentences of lifted quantifier rank at most `scottHeight M`. -/
theorem nonempty_equiv_iff_forall_sentence_qrank_le_scottHeight [Countable N] :
    Nonempty (M ≃[L] N) ↔
      ∀ σ : L.Sentenceω, Ordinal.lift.{w} σ.qrank ≤ scottHeight (L := L) M →
        (SentenceInf.Realize σ M ↔ SentenceInf.Realize σ N) :=
  nonempty_equiv_iff_bfEquiv_scottHeight.trans
    (bfEquiv_elim0_iff_forall_sentence_qrank_le (scottHeight_lt_omega_one (L := L) M))

end StratifiedBarwiseKarp

end TauCeti
