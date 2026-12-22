module

public import PaperLib.Algebra.SkewBrace.Nilpotency
public import Mathlib.Order.JordanHolder
public import Mathlib.Order.RelSeries

import Mathlib.Order.Atoms.Finite

/-!
# Chief Factors, Butterfly Dichotomy, and Refined Jordan–Hölder Theorem for Skew Left Braces

This module develops minimal ideals, chief steps, chief series, $s$-factors, $c$-factors, factor
quotients, the butterfly dichotomy and centrality invariance for chief factors, and the refined
Jordan–Hölder theorem for chief series of skew left braces.

## Main declarations

- `SkewLeftBrace.Ideal.IsMinimal`, `SkewLeftBrace.Ideal.isAtom_iff_isMinimal`,
  `SkewLeftBrace.Ideal.IsChiefStep`, `SkewLeftBrace.Ideal.IsChiefSeries`:
  minimal ideals (atoms of `Ideal A`), chief covering steps $J \lessdot I$ in `Ideal A`, and chief
  series from $\bot$ to $\top$.
- `SkewLeftBrace.Ideal.IsSFactor`, `SkewLeftBrace.Ideal.IsCFactor`:
  $s$-factors ($I / J \le \mathrm{Soc}(A / J)$) and $c$-factors ($I / J \le \zeta(A / J)$) with
  global commutator and centralizer characterizations.
- `SkewLeftBrace.Ideal.FactorQuotient`, `SkewLeftBrace.Ideal.factorQuotientEquivMapQuotient`,
  `SkewLeftBrace.Ideal.exists_isChiefSeries`, `SkewLeftBrace.Ideal.exists_isChiefSeries_mem`:
  factor quotients $I / J$ (`I ⧸ (J.comap I.subtype).toAddSubgroup`), canonical isomorphism with
  `I.map (Ideal.Quotient.mk_surjective J)`, and existence of chief series passing through any
  prescribed ideal $S$ in finite skew left braces.
- `SkewLeftBrace.Ideal.IsChiefStep.sup_ne_iff_inf_eq`,
  `SkewLeftBrace.Ideal.IsChiefStep.sup_left`, `SkewLeftBrace.Ideal.IsChiefStep.sup_equiv`,
  `SkewLeftBrace.Ideal.IsChiefStep.factorCentralizer_sup`,
  `SkewLeftBrace.Ideal.IsChiefStep.isSFactor_sup_iff`,
  `SkewLeftBrace.Ideal.IsChiefStep.isCFactor_sup_iff`,
  `SkewLeftBrace.Ideal.IsChiefStep.inf_left`, `SkewLeftBrace.Ideal.IsChiefStep.inf_equiv`,
  `SkewLeftBrace.Ideal.IsChiefStep.factorCentralizer_inf`,
  `SkewLeftBrace.Ideal.IsChiefStep.isSFactor_inf_iff`,
  `SkewLeftBrace.Ideal.IsChiefStep.isCFactor_inf_iff`:
  butterfly dichotomy and centrality invariance for chief factors.
- `SkewLeftBrace.Ideal.FactorEquiv`, `SkewLeftBrace.Ideal.jordanHolder_interval`,
  `SkewLeftBrace.Ideal.jordanHolder_chiefSeries_mem`,
  `SkewLeftBrace.Ideal.jordanHolder_chiefSeries`,
  `SkewLeftBrace.Ideal.jordanHolder_chiefSeries_top`:
  chief-factor equivalence and the endpoint-matched, split-at-$S$, and full refined Jordan–Hölder
  theorems for chief series.
- `SkewLeftBrace.Ideal.exists_nontrivial_chiefSeries_length_two_zmod6`,
  `SkewLeftBrace.Ideal.exists_nontrivial_chiefStep_isSFactor_not_isCFactor`:
  domain-authentic `[Nontrivial]` witnesses on $\mathbb{Z}/6\mathbb{Z}$ and
  $\mathbb{Z}/3\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}$.

## References

* L. Gong, M. Damele, V. Pérez-Calabuig, A. Rodríguez-DurÃ, *On $π$-nilpotencies of finite skew
  braces*, arXiv:2610.37042 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SkewLeftBrace.Ideal

open PaperLib
open PaperLib.SkewLeftBrace
open PaperLib.SkewLeftBrace.Ideal

/-! ### 1. Minimal Ideals, Chief Steps, Chief Series, $s$-Factors, and $c$-Factors -/

section Definitions

variable {A : Type*} [SkewLeftBrace A]

/-- An ideal $M$ of a skew left brace $A$ is **minimal** if $M \ne \bot$ and every ideal $K \le M$
equals $\bot$ or $M$. -/
def IsMinimal (M : Ideal A) : Prop :=
  M ≠ ⊥ ∧ ∀ K : Ideal A, K ≤ M → K = ⊥ ∨ K = M

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.IsMinimal`. -/
theorem isMinimal_def (M : Ideal A) :
    IsMinimal M = (M ≠ ⊥ ∧ ∀ K : Ideal A, K ≤ M → K = ⊥ ∨ K = M) :=
  rfl

/-- Logical characterization of `SkewLeftBrace.Ideal.IsMinimal`. -/
@[simp, grind =]
theorem isMinimal_iff {M : Ideal A} :
    IsMinimal M ↔ M ≠ ⊥ ∧ ∀ K : Ideal A, K ≤ M → K = ⊥ ∨ K = M :=
  Iff.rfl

/-- Every minimal ideal is nonzero ($M \ne \bot$). -/
theorem IsMinimal.ne_bot {M : Ideal A} (hM : IsMinimal M) : M ≠ ⊥ :=
  hM.1

/-- Every ideal contained in a minimal ideal $M$ equals $\bot$ or $M$. -/
theorem IsMinimal.eq_bot_or_eq_self {M K : Ideal A} (hM : IsMinimal M) (hKM : K ≤ M) :
    K = ⊥ ∨ K = M :=
  hM.2 K hKM

/-- An ideal $M$ of $A$ is minimal if and only if $M$ is an atom in the lattice `Ideal A`. -/
theorem isMinimal_iff_isAtom {M : Ideal A} :
    IsMinimal M ↔ IsAtom M := by
  rw [isMinimal_iff, IsAtom]
  refine and_congr_right fun _ ↦ ⟨fun h K hKM ↦ (h K hKM.le).resolve_right hKM.ne,
    fun h K hKM ↦ ?_⟩
  rcases eq_or_lt_of_le hKM with rfl | hlt
  · exact Or.inr rfl
  · exact Or.inl (h K hlt)

/-- Atoms of the lattice `Ideal A` are precisely the minimal ideals of $A$. -/
@[simp, grind =]
theorem isAtom_iff_isMinimal {M : Ideal A} :
    IsAtom M ↔ IsMinimal M :=
  isMinimal_iff_isAtom.symm

/-- A pair $(J, I)$ of ideals of $A$ is a **chief step** (`Ideal.IsChiefStep J I`, i.e., $I / J$ is
a chief factor of $A$) if $I$ covers $J$ in the lattice `Ideal A` ($J \lessdot I$). -/
def IsChiefStep (J I : Ideal A) : Prop :=
  J ⋖ I

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.IsChiefStep`. -/
theorem isChiefStep_def (J I : Ideal A) :
    IsChiefStep J I = (J ⋖ I) :=
  rfl

/-- `SkewLeftBrace.Ideal.IsChiefStep J I` holds if and only if $J \lessdot I$ in `Ideal A`. -/
@[simp, grind =]
theorem isChiefStep_iff {J I : Ideal A} :
    IsChiefStep J I ↔ J ⋖ I :=
  Iff.rfl

/-- Every chief step $J \lessdot I$ satisfies the strict inclusion $J < I$. -/
theorem IsChiefStep.lt {J I : Ideal A} (h : IsChiefStep J I) : J < I :=
  h.1

/-- Every chief step $J \lessdot I$ satisfies $J \le I$. -/
theorem IsChiefStep.le {J I : Ideal A} (h : IsChiefStep J I) : J ≤ I :=
  h.1.le

/-- Every chief step $J \lessdot I$ satisfies $J \ne I$. -/
theorem IsChiefStep.ne {J I : Ideal A} (h : IsChiefStep J I) : J ≠ I :=
  h.1.ne

/-- Any ideal $K$ with $J \le K \le I$ along a chief step $J \lessdot I$ equals $J$ or $I$. -/
theorem IsChiefStep.eq_or_eq {J I K : Ideal A} (h : IsChiefStep J I)
    (hJK : J ≤ K) (hKI : K ≤ I) :
    K = J ∨ K = I :=
  CovBy.eq_or_eq h hJK hKI

/-- Order-theoretic characterization of `IsChiefStep`: $J < I$ and every intermediate ideal
$J \le K \le I$ equals $J$ or $I$. -/
theorem isChiefStep_iff_lt_and_forall_le {J I : Ideal A} :
    IsChiefStep J I ↔ J < I ∧ ∀ K : Ideal A, J ≤ K → K ≤ I → K = J ∨ K = I := by
  rw [isChiefStep_iff, covBy_iff_lt_and_eq_or_eq]

/-- Quotient correspondence for chief steps: for $J \le I$, $(J, I)$ is a chief step in `Ideal A`
if and only if $I / J$ is a minimal ideal of $A / J$. -/
theorem isChiefStep_iff_isMinimal_map {J I : Ideal A} (hJI : J ≤ I) :
    IsChiefStep J I ↔ IsMinimal (I.map (Ideal.Quotient.mk_surjective J)) := by
  rw [isChiefStep_iff, covBy_iff_atom_Ici hJI, ← (quotientOrderIso J).symm.isAtom_iff,
    isAtom_iff_isMinimal, quotientOrderIso_symm_apply]

/-- $(\bot, M)$ is a chief step in `Ideal A` if and only if $M$ is a minimal ideal of $A$. -/
@[grind =]
theorem isChiefStep_bot_iff {M : Ideal A} :
    IsChiefStep ⊥ M ↔ IsMinimal M := by
  rw [isChiefStep_iff, bot_covBy_iff, isAtom_iff_isMinimal]

/-- A composition series in `Ideal A` is a **chief series** of $A$ if it starts at $\bot$ and ends
at $\top$. -/
def IsChiefSeries (s : CompositionSeries (Ideal A)) : Prop :=
  s.head = ⊥ ∧ s.last = ⊤

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.IsChiefSeries`. -/
theorem isChiefSeries_def (s : CompositionSeries (Ideal A)) :
    IsChiefSeries s = (s.head = ⊥ ∧ s.last = ⊤) :=
  rfl

/-- `SkewLeftBrace.Ideal.IsChiefSeries s` holds if and only if `s.head = ⊥` and `s.last = ⊤`. -/
@[simp, grind =]
theorem isChiefSeries_iff {s : CompositionSeries (Ideal A)} :
    IsChiefSeries s ↔ s.head = ⊥ ∧ s.last = ⊤ :=
  Iff.rfl

/-- Every step of a composition series in `Ideal A` is a chief step. -/
theorem isChiefStep_step (s : CompositionSeries (Ideal A)) (i : Fin s.length) :
    IsChiefStep (s i.castSucc) (s i.succ) :=
  s.step i

/-- For ideals $I, J$ of $A$, the factor $I / J$ is an **$s$-factor** (`Ideal.IsSFactor I J`) if
$J \le I$ and $I / J \le \mathrm{Soc}(A / J)$. -/
def IsSFactor (I J : Ideal A) : Prop :=
  J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ socle (A ⧸ J.toAddSubgroup)

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.IsSFactor`. -/
theorem isSFactor_def (I J : Ideal A) :
    IsSFactor I J =
      (J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ socle (A ⧸ J.toAddSubgroup)) :=
  rfl

/-- Quotient-socle characterization of `SkewLeftBrace.Ideal.IsSFactor`. -/
@[simp, grind =]
theorem isSFactor_iff {I J : Ideal A} :
    IsSFactor I J ↔
      J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ socle (A ⧸ J.toAddSubgroup) :=
  Iff.rfl

/-- Global star-and-additive-commutator characterization of $s$-factors: $I / J$ is an $s$-factor
of $A$ if and only if $J \le I$, $I \ast A \le J_+$, and $[I, A]_+ \le J_+$. -/
theorem isSFactor_iff_starSubgroup_and_addCommSubgroup {I J : Ideal A} :
    IsSFactor I J ↔
      J ≤ I ∧ starSubgroup (I : Set A) Set.univ ≤ J.toAddSubgroup ∧
        addCommSubgroup (I : Set A) Set.univ ≤ J.toAddSubgroup := by
  rw [isSFactor_iff, map_quotient_le_socle_iff]

/-- Every $s$-factor $I / J$ satisfies $J \le I$. -/
theorem IsSFactor.le {I J : Ideal A} (h : IsSFactor I J) : J ≤ I :=
  h.1

/-- For ideals $I, J$ of $A$, the factor $I / J$ is a **$c$-factor** (`Ideal.IsCFactor I J`) if
$J \le I$ and $I / J \le \zeta(A / J)$. -/
def IsCFactor (I J : Ideal A) : Prop :=
  J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ center (A ⧸ J.toAddSubgroup)

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.IsCFactor`. -/
theorem isCFactor_def (I J : Ideal A) :
    IsCFactor I J =
      (J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ center (A ⧸ J.toAddSubgroup)) :=
  rfl

/-- Quotient-center characterization of `SkewLeftBrace.Ideal.IsCFactor`. -/
@[simp, grind =]
theorem isCFactor_iff {I J : Ideal A} :
    IsCFactor I J ↔
      J ≤ I ∧ I.map (Ideal.Quotient.mk_surjective J) ≤ center (A ⧸ J.toAddSubgroup) :=
  Iff.rfl

/-- Ideal-commutator characterization of $c$-factors: $I / J$ is a $c$-factor of $A$ if and only if
$J \le I$ and $[I, \top]^A \le J$. -/
theorem isCFactor_iff_idealCommutator_top_le {I J : Ideal A} :
    IsCFactor I J ↔ J ≤ I ∧ idealCommutator I ⊤ ≤ J := by
  rw [isCFactor_iff, map_quotient_le_center_iff]

/-- Factor-centralizer characterization of $c$-factors: $I / J$ is a $c$-factor of $A$ if and only
if $J \le I$ and $\top \le C_A(I / J)$. -/
theorem isCFactor_iff_top_le_factorCentralizer {I J : Ideal A} :
    IsCFactor I J ↔ J ≤ I ∧ ⊤ ≤ factorCentralizer I J := by
  rw [isCFactor_iff_idealCommutator_top_le, le_factorCentralizer_iff, idealCommutator_symm]

/-- Factor-centralizer equality characterization of $c$-factors: $I / J$ is a $c$-factor of $A$ if
and only if $J \le I$ and $C_A(I / J) = \top$. -/
theorem isCFactor_iff_factorCentralizer_eq_top {I J : Ideal A} :
    IsCFactor I J ↔ J ≤ I ∧ factorCentralizer I J = ⊤ := by
  rw [isCFactor_iff_top_le_factorCentralizer, top_le_iff]

/-- Every $c$-factor $I / J$ satisfies $J \le I$. -/
theorem IsCFactor.le {I J : Ideal A} (h : IsCFactor I J) : J ≤ I :=
  h.1

/-- Every $c$-factor of $A$ is an $s$-factor of $A$. -/
theorem IsCFactor.isSFactor {I J : Ideal A} (h : IsCFactor I J) : IsSFactor I J :=
  ⟨h.1, h.2.trans center_le_socle⟩

/-! ### 2. Factor Quotients and Existence of Chief Series -/

/-- The canonical **factor quotient** `Ideal.FactorQuotient I J` ($I / (I \cap J)$, equal to $I / J$
when $J \le I$), realized as `I ⧸ (J.comap I.subtype).toAddSubgroup`. -/
abbrev FactorQuotient (I J : Ideal A) : Type _ :=
  I ⧸ (J.comap I.subtype).toAddSubgroup

/-- Canonical skew left brace isomorphism identifying the factor quotient
`I ⧸ (J.comap I.subtype).toAddSubgroup` with the image ideal
`I.map (Ideal.Quotient.mk_surjective J)` inside `A ⧸ J.toAddSubgroup`. -/
noncomputable def factorQuotientEquivMapQuotient (I J : Ideal A) :
    SkewLeftBraceEquiv (I ⧸ (J.comap I.subtype).toAddSubgroup)
      (I.map (Ideal.Quotient.mk_surjective J)) :=
  quotientEquivOfKerSurj (J.comap I.subtype)
    { toFun := fun x ↦ ⟨Ideal.Quotient.mk J x.val, ⟨x.val, x.property, rfl⟩⟩
      map_zero' := Subtype.ext (Ideal.Quotient.mk J).map_zero
      map_add' := fun x y ↦ Subtype.ext ((Ideal.Quotient.mk J).map_add x.val y.val)
      map_one' := Subtype.ext (Ideal.Quotient.mk J).map_one
      map_mul' := fun x y ↦ Subtype.ext ((Ideal.Quotient.mk J).map_mul x.val y.val) }
    (fun x ↦ by
      rw [Subtype.ext_iff]
      change Ideal.Quotient.mk J x.val = 0 ↔ x.val ∈ J
      exact Ideal.Quotient.mk_eq_zero_iff J)
    (fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩)

/-- `factorQuotientEquivMapQuotient I J` sends the coset of `x : I` to `Quotient.mk J x.1`. -/
@[grind =]
theorem factorQuotientEquivMapQuotient_mk (I J : Ideal A) (x : I) :
    (factorQuotientEquivMapQuotient I J (Ideal.Quotient.mk (J.comap I.subtype) x) :
        A ⧸ J.toAddSubgroup) =
      Ideal.Quotient.mk J x.val :=
  rfl

/-- On a finite skew left brace $A$, the ideal lattice `Ideal A` is finite. -/
instance instFiniteIdeal [Finite A] : Finite (Ideal A) :=
  Finite.of_injective (fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

variable (A) in
/-- Every finite skew left brace $A$ admits a chief series passing through any given ideal $S$. -/
theorem exists_isChiefSeries_mem [Finite A] (S : Ideal A) :
    ∃ (ℐ : CompositionSeries (Ideal A)) (j : Fin (ℐ.length + 1)),
      IsChiefSeries ℐ ∧ ℐ j = S := by
  by_cases hnt : Nontrivial A
  · have hbot_lt_top : (⊥ : Ideal A) < ⊤ := by
      refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
      obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
      have ha : a = 0 := mem_bot.mp (hEq ▸ mem_top a)
      have hb : b = 0 := mem_bot.mp (hEq ▸ mem_top b)
      exact hab (ha.trans hb.symm)
    by_cases hSbot : S = ⊥
    · subst hSbot
      let s₀ : LTSeries (Ideal A) :=
        { length := 1
          toFun := ![⊥, ⊤]
          step := fun i ↦ by fin_cases i; exact hbot_lt_top }
      obtain ⟨ℐ, _, _, hhead, hlast⟩ :=
        s₀.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
      exact ⟨ℐ, 0, ⟨hhead, hlast⟩, hhead⟩
    · by_cases hStop : S = ⊤
      · subst hStop
        let s₀ : LTSeries (Ideal A) :=
          { length := 1
            toFun := ![⊥, ⊤]
            step := fun i ↦ by fin_cases i; exact hbot_lt_top }
        obtain ⟨ℐ, _, _, hhead, hlast⟩ :=
          s₀.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
        exact ⟨ℐ, Fin.last ℐ.length, ⟨hhead, hlast⟩, hlast⟩
      · have hbot_lt_S : ⊥ < S := bot_lt_iff_ne_bot.mpr hSbot
        have hS_lt_top : S < ⊤ := lt_top_iff_ne_top.mpr hStop
        let s₀ : LTSeries (Ideal A) :=
          { length := 2
            toFun := ![⊥, S, ⊤]
            step := fun i ↦ by
              fin_cases i
              · exact hbot_lt_S
              · exact hS_lt_top }
        obtain ⟨ℐ, emb, hemb, hhead, hlast⟩ :=
          s₀.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
        exact ⟨ℐ, emb 1, ⟨hhead, hlast⟩, congr_fun hemb 1⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hbot_eq_top : (⊥ : Ideal A) = ⊤ := ext fun a ↦ by
      simp [Subsingleton.elim a 0]
    have hS_eq_bot : S = ⊥ := ext fun a ↦ by
      simp [Subsingleton.elim a 0]
    exact ⟨RelSeries.singleton _ ⊥, 0, ⟨rfl, hbot_eq_top⟩, hS_eq_bot.symm⟩

variable (A) in
/-- Every finite skew left brace admits a chief series. -/
theorem exists_isChiefSeries [Finite A] :
    ∃ ℐ : CompositionSeries (Ideal A), IsChiefSeries ℐ := by
  obtain ⟨ℐ, _, hℐ, _⟩ := exists_isChiefSeries_mem A ⊥
  exact ⟨ℐ, hℐ⟩

end Definitions

/-! ### 3. Butterfly Dichotomy and Centrality Invariance for Chief Factors -/

section ButterflyDichotomy

variable {A : Type*} [SkewLeftBrace A]

private lemma starSubgroup_ideal_sup_univ_le (K L : Ideal A) :
    starSubgroup ((K ⊔ L : Ideal A) : Set A) Set.univ ≤
      starSubgroup (K : Set A) Set.univ ⊔ starSubgroup (L : Set A) Set.univ := by
  rw [starSubgroup_le_iff]
  intro w hw a _
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp (coe_sup_mul K L ▸ hw)
  rw [mul_star]
  exact add_mem
    (add_mem
      (AddSubgroup.mem_sup_left (star_mem_starSubgroup hu (Set.mem_univ _)))
      (AddSubgroup.mem_sup_right (star_mem_starSubgroup hv (Set.mem_univ _))))
    (AddSubgroup.mem_sup_left (star_mem_starSubgroup hu (Set.mem_univ _)))

private lemma addCommSubgroup_ideal_sup_univ_le_iff {K L M : Ideal A} :
    addCommSubgroup ((K ⊔ L : Ideal A) : Set A) Set.univ ≤ M.toAddSubgroup ↔
      addCommSubgroup (K : Set A) Set.univ ≤ M.toAddSubgroup ∧
        addCommSubgroup (L : Set A) Set.univ ≤ M.toAddSubgroup := by
  rw [addCommSubgroup_le_iff, addCommSubgroup_le_iff, addCommSubgroup_le_iff]
  refine ⟨fun h ↦ ⟨fun u hu a ha ↦ h u ((le_sup_left : K ≤ K ⊔ L) hu) a ha,
      fun v hv a ha ↦ h v ((le_sup_right : L ≤ K ⊔ L) hv) a ha⟩,
    fun ⟨hK, hL⟩ w hw a _ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp (coe_sup_add K L ▸ hw)
  have hcomm : (u + v) + a - (u + v) - a =
      (u + (v + a - v - a) + -u) + (u + a - u - a) := by
    simp [sub_eq_add_neg, neg_add_rev, add_assoc]
  rw [mem_toAddSubgroup, hcomm]
  exact M.add_mem' (M.add_conj_mem (hL v hv a (Set.mem_univ a)) u) (hK u hu a (Set.mem_univ a))

namespace IsChiefStep

/-- **Butterfly dichotomy** for a chief step $V \lessdot U$ and an ideal $I$:
$U \sqcup I \ne V \sqcup I \iff U \sqcap I = V \sqcap I$. -/
theorem sup_ne_iff_inf_eq {V U : Ideal A} (hVU : IsChiefStep V U) (I : Ideal A) :
    U ⊔ I ≠ V ⊔ I ↔ U ⊓ I = V ⊓ I := by
  have hVMU : V ≤ V ⊔ (U ⊓ I) := le_sup_left
  have hMU : V ⊔ (U ⊓ I) ≤ U := sup_le hVU.le inf_le_left
  constructor
  · intro hsup
    rcases hVU.eq_or_eq hVMU hMU with hV | hU
    · refine le_antisymm ?_ (inf_le_inf_right I hVU.le)
      have hle : U ⊓ I ≤ V := le_sup_right.trans hV.le
      exact le_inf hle inf_le_right
    · exfalso
      apply hsup
      refine le_antisymm ?_ (sup_le_sup_right hVU.le I)
      have hUI : (U ⊓ I) ⊔ I = I := sup_of_le_right inf_le_right
      refine le_of_eq ?_
      calc
        U ⊔ I = (V ⊔ (U ⊓ I)) ⊔ I := by rw [hU]
        _ = V ⊔ ((U ⊓ I) ⊔ I) := sup_assoc V (U ⊓ I) I
        _ = V ⊔ I := by rw [hUI]
  · intro hinf hsup
    have hmod : U ⊓ (V ⊔ I) = V ⊔ (U ⊓ I) := by
      rw [inf_comm, sup_inf_assoc_of_le I hVU.le, inf_comm]
    have hUeq : U = V := by
      calc
        U = U ⊓ (U ⊔ I) := (inf_of_le_left le_sup_left).symm
        _ = U ⊓ (V ⊔ I) := by rw [hsup]
        _ = V ⊔ (U ⊓ I) := hmod
        _ = V ⊔ (V ⊓ I) := by rw [hinf]
        _ = V := sup_of_le_left inf_le_left
    exact hVU.ne hUeq.symm

/-- **Butterfly dichotomy (disjunction form)**: for a chief step $V \lessdot U$ and any ideal $I$,
either $U \sqcup I = V \sqcup I$ or $U \sqcap I = V \sqcap I$. -/
theorem sup_eq_or_inf_eq {V U : Ideal A} (hVU : IsChiefStep V U) (I : Ideal A) :
    U ⊔ I = V ⊔ I ∨ U ⊓ I = V ⊓ I := by
  by_cases h : U ⊔ I = V ⊔ I
  · exact Or.inl h
  · exact Or.inr ((hVU.sup_ne_iff_inf_eq I).mp h)

/-- **Butterfly Branch 1 (step preservation)**: if $V \lessdot U$ is a chief step and
$U \sqcup I \ne V \sqcup I$, then $(V \sqcup I, U \sqcup I)$ is a chief step. -/
theorem sup_left {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊔ I ≠ V ⊔ I) :
    IsChiefStep (V ⊔ I) (U ⊔ I) := by
  rw [isChiefStep_iff_lt_and_forall_le]
  refine ⟨lt_of_le_of_ne (sup_le_sup_right hVU.le I) hne.symm, fun W hVW hWU ↦ ?_⟩
  have hVUW : V ≤ U ⊓ W := le_inf hVU.le (le_sup_left.trans hVW)
  have hUWU : U ⊓ W ≤ U := inf_le_left
  rcases hVU.eq_or_eq hVUW hUWU with hV | hU
  · left
    have hIW : I ≤ W := le_sup_right.trans hVW
    calc
      W = (U ⊔ I) ⊓ W := (inf_of_le_right hWU).symm
      _ = (I ⊔ U) ⊓ W := by rw [sup_comm]
      _ = I ⊔ (U ⊓ W) := sup_inf_assoc_of_le U hIW
      _ = I ⊔ V := by rw [hV]
      _ = V ⊔ I := sup_comm _ _
  · right
    have hIW : I ≤ W := le_sup_right.trans hVW
    have hUW : U ≤ W := by rw [← hU]; exact inf_le_right
    exact le_antisymm hWU (sup_le hUW hIW)

private lemma comap_sup_left_eq_comap {V U I : Ideal A} (hVU : V ≤ U) (hinf : U ⊓ I = V ⊓ I) :
    (V ⊔ I : Ideal A).comap U.subtype = V.comap U.subtype := by
  ext x
  simp only [mem_comap, subtype_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ (le_sup_left : V ≤ V ⊔ I) hx⟩
  have hx' : x.val ∈ U ⊓ (V ⊔ I) := ⟨x.property, hx⟩
  have hmod : U ⊓ (V ⊔ I) = V ⊔ (U ⊓ I) := by
    rw [inf_comm, sup_inf_assoc_of_le I hVU, inf_comm]
  rw [hmod, hinf, sup_of_le_left inf_le_left] at hx'
  exact hx'

/-- **Butterfly Branch 1 (factor isomorphism)**: if $V \lessdot U$ is a chief step and
$U \sqcup I \ne V \sqcup I$, then $U / V \simeq (U \sqcup I) / (V \sqcup I)$ as skew left braces. -/
theorem sup_equiv {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊔ I ≠ V ⊔ I) :
    Nonempty (SkewLeftBraceEquiv
      (U ⧸ (V.comap U.subtype).toAddSubgroup)
      ((U ⊔ I : Ideal A) ⧸
        ((V ⊔ I : Ideal A).comap (U ⊔ I : Ideal A).subtype).toAddSubgroup)) := by
  have hinf : U ⊓ I = V ⊓ I := (hVU.sup_ne_iff_inf_eq I).mp hne
  have hsup_eq : U ⊔ (V ⊔ I) = U ⊔ I := by
    rw [← sup_assoc, sup_of_le_left hVU.le]
  have hcomap_eq : (V ⊔ I : Ideal A).comap U.subtype = V.comap U.subtype :=
    comap_sup_left_eq_comap hVU.le hinf
  let e1 : SkewLeftBraceEquiv
      (U ⧸ ((V ⊔ I : Ideal A).comap U.subtype).toAddSubgroup)
      ((U ⊔ (V ⊔ I) : Ideal A) ⧸
        ((V ⊔ I : Ideal A).comap (U ⊔ (V ⊔ I) : Ideal A).subtype).toAddSubgroup) :=
    quotientInfEquivSupQuotient U (V ⊔ I)
  rw [← hcomap_eq]
  refine ⟨e1.trans ?_⟩
  refine quotientEquivOfKerSurj ((V ⊔ I : Ideal A).comap (U ⊔ (V ⊔ I) : Ideal A).subtype)
    ((Ideal.Quotient.mk ((V ⊔ I : Ideal A).comap (U ⊔ I : Ideal A).subtype)).comp
      { toFun := fun x ↦ ⟨x.val, hsup_eq ▸ x.property⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl })
    (fun x ↦ Ideal.Quotient.mk_eq_zero_iff _)
    (fun q ↦ Quotient.inductionOn q fun x ↦ ⟨⟨x.val, hsup_eq.symm ▸ x.property⟩, rfl⟩)

/-- **Butterfly Branch 1 (centralizer invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcup I \ne V \sqcup I$, then $C_A((U \sqcup I) / (V \sqcup I)) = C_A(U / V)$. -/
theorem factorCentralizer_sup {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊔ I ≠ V ⊔ I) :
    factorCentralizer (U ⊔ I) (V ⊔ I) = factorCentralizer U V := by
  have hinf : U ⊓ I = V ⊓ I := (hVU.sup_ne_iff_inf_eq I).mp hne
  have hmod : U ⊓ (V ⊔ I) = V := by
    calc
      U ⊓ (V ⊔ I) = (V ⊔ I) ⊓ U := inf_comm _ _
      _ = V ⊔ (I ⊓ U) := sup_inf_assoc_of_le I hVU.le
      _ = V ⊔ (U ⊓ I) := by rw [inf_comm I U]
      _ = V ⊔ (V ⊓ I) := by rw [hinf]
      _ = V := sup_of_le_left inf_le_left
  have hiff : ∀ X : Ideal A,
      idealCommutator X (U ⊔ I) ≤ V ⊔ I ↔ idealCommutator X U ≤ V := by
    intro X
    rw [idealCommutator_sup_right, sup_le_iff]
    constructor
    · rintro ⟨hXU, _⟩
      have hle : idealCommutator X U ≤ U ⊓ (V ⊔ I) :=
        le_inf (idealCommutator_le_right X U) hXU
      rwa [hmod] at hle
    · intro hXU
      refine ⟨hXU.trans le_sup_left, ?_⟩
      exact (idealCommutator_le_right X I).trans le_sup_right
  refine le_antisymm ?_ ?_
  · rw [le_factorCentralizer_iff, ← hiff]
    exact idealCommutator_factorCentralizer_le (U ⊔ I) (V ⊔ I)
  · rw [le_factorCentralizer_iff, hiff]
    exact idealCommutator_factorCentralizer_le U V

/-- **Butterfly Branch 1 ($s$-factor invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcup I \ne V \sqcup I$, then $(U \sqcup I) / (V \sqcup I)$ is an $s$-factor if and only if
$U / V$ is an $s$-factor. -/
theorem isSFactor_sup_iff {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊔ I ≠ V ⊔ I) :
    IsSFactor (U ⊔ I) (V ⊔ I) ↔ IsSFactor U V := by
  have hinf : U ⊓ I = V ⊓ I := (hVU.sup_ne_iff_inf_eq I).mp hne
  have hmod : U ⊓ (V ⊔ I) = V := by
    calc
      U ⊓ (V ⊔ I) = (V ⊔ I) ⊓ U := inf_comm _ _
      _ = V ⊔ (I ⊓ U) := sup_inf_assoc_of_le I hVU.le
      _ = V ⊔ (U ⊓ I) := by rw [inf_comm I U]
      _ = V ⊔ (V ⊓ I) := by rw [hinf]
      _ = V := sup_of_le_left inf_le_left
  rw [isSFactor_iff_starSubgroup_and_addCommSubgroup,
    isSFactor_iff_starSubgroup_and_addCommSubgroup]
  refine ⟨fun ⟨_, hstar, hcomm⟩ ↦ ⟨hVU.le, ?_, ?_⟩,
    fun ⟨_, hstar, hcomm⟩ ↦ ⟨sup_le_sup_right hVU.le I, ?_, ?_⟩⟩
  · rw [starSubgroup_le_iff]
    intro u hu a _
    have hmem1 : star u a ∈ U := U.star_mem_right hu a
    have hmem2 : star u a ∈ V ⊔ I :=
      starSubgroup_le_iff.mp hstar u ((le_sup_left : U ≤ U ⊔ I) hu) a (Set.mem_univ a)
    have hmem : star u a ∈ U ⊓ (V ⊔ I) := ⟨hmem1, hmem2⟩
    rwa [hmod] at hmem
  · rw [addCommSubgroup_le_iff]
    intro u hu a _
    have hcomm_eq : u + a - u - a = u + (a + (-u) + -a) := by
      simp [sub_eq_add_neg, add_assoc]
    have hmem1 : u + a - u - a ∈ U := hcomm_eq ▸ U.add_mem' hu (U.add_conj_mem (neg_mem hu) a)
    have hmem2 : u + a - u - a ∈ V ⊔ I :=
      addCommSubgroup_le_iff.mp hcomm u ((le_sup_left : U ≤ U ⊔ I) hu) a (Set.mem_univ a)
    have hmem : u + a - u - a ∈ U ⊓ (V ⊔ I) := ⟨hmem1, hmem2⟩
    rwa [hmod] at hmem
  · refine (starSubgroup_ideal_sup_univ_le U I).trans (sup_le ?_ ?_)
    · exact hstar.trans (show V.toAddSubgroup ≤ (V ⊔ I : Ideal A).toAddSubgroup from
        (le_sup_left : V ≤ V ⊔ I))
    · rw [starSubgroup_le_iff]
      intro x hx a _
      exact (le_sup_right : I ≤ V ⊔ I) (I.star_mem_right hx a)
  · rw [addCommSubgroup_ideal_sup_univ_le_iff]
    refine ⟨hcomm.trans (show V.toAddSubgroup ≤ (V ⊔ I : Ideal A).toAddSubgroup from
        (le_sup_left : V ≤ V ⊔ I)),
      addCommSubgroup_le_iff.mpr fun x hx a _ ↦ ?_⟩
    have hcomm_eq : x + a - x - a = x + (a + (-x) + -a) := by
      simp [sub_eq_add_neg, add_assoc]
    exact (le_sup_right : I ≤ V ⊔ I)
      (hcomm_eq ▸ I.add_mem' hx (I.add_conj_mem (neg_mem hx) a))

/-- **Butterfly Branch 1 ($c$-factor invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcup I \ne V \sqcup I$, then $(U \sqcup I) / (V \sqcup I)$ is a $c$-factor if and only if
$U / V$ is a $c$-factor. -/
theorem isCFactor_sup_iff {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊔ I ≠ V ⊔ I) :
    IsCFactor (U ⊔ I) (V ⊔ I) ↔ IsCFactor U V := by
  rw [isCFactor_iff_factorCentralizer_eq_top, isCFactor_iff_factorCentralizer_eq_top,
    hVU.factorCentralizer_sup hne]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hVU.le, h⟩,
    fun ⟨_, h⟩ ↦ ⟨sup_le_sup_right hVU.le I, h⟩⟩

/-- **Butterfly Branch 2 (step preservation)**: if $V \lessdot U$ is a chief step and
$U \sqcap I \ne V \sqcap I$, then $(V \sqcap I, U \sqcap I)$ is a chief step. -/
theorem inf_left {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊓ I ≠ V ⊓ I) :
    IsChiefStep (V ⊓ I) (U ⊓ I) := by
  rw [isChiefStep_iff_lt_and_forall_le]
  refine ⟨lt_of_le_of_ne (inf_le_inf_right I hVU.le) hne.symm, fun W hVW hWU ↦ ?_⟩
  have hVVW : V ≤ V ⊔ W := le_sup_left
  have hVWU : V ⊔ W ≤ U := sup_le hVU.le (hWU.trans inf_le_left)
  rcases hVU.eq_or_eq hVVW hVWU with hV | hU
  · left
    have hWV : W ≤ V := le_sup_right.trans hV.le
    exact le_antisymm (le_inf hWV (hWU.trans inf_le_right)) hVW
  · right
    have hWI : W ≤ I := hWU.trans inf_le_right
    calc
      W = W ⊔ (V ⊓ I) := (sup_of_le_left hVW).symm
      _ = (W ⊔ V) ⊓ I := (sup_inf_assoc_of_le V hWI).symm
      _ = (V ⊔ W) ⊓ I := by rw [sup_comm]
      _ = U ⊓ I := by rw [hU]

/-- **Butterfly Branch 2 (factor isomorphism)**: if $V \lessdot U$ is a chief step and
$U \sqcap I \ne V \sqcap I$, then $(U \sqcap I) / (V \sqcap I) \simeq U / V$ as skew left braces.
-/
theorem inf_equiv {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊓ I ≠ V ⊓ I) :
    Nonempty (SkewLeftBraceEquiv
      ((U ⊓ I : Ideal A) ⧸
        ((V ⊓ I : Ideal A).comap (U ⊓ I : Ideal A).subtype).toAddSubgroup)
      (U ⧸ (V.comap U.subtype).toAddSubgroup)) := by
  have hsup : U ⊔ I = V ⊔ I := by
    by_contra hsup_ne
    exact hne ((hVU.sup_ne_iff_inf_eq I).mp hsup_ne)
  have hV_sup_UI : (U ⊓ I) ⊔ V = U := by
    calc
      (U ⊓ I) ⊔ V = V ⊔ (U ⊓ I) := sup_comm _ _
      _ = V ⊔ (I ⊓ U) := by rw [inf_comm]
      _ = (V ⊔ I) ⊓ U := (sup_inf_assoc_of_le I hVU.le).symm
      _ = (U ⊔ I) ⊓ U := by rw [hsup]
      _ = U := inf_of_le_right le_sup_left
  have hcomap_eq : (V ⊓ I : Ideal A).comap (U ⊓ I : Ideal A).subtype =
      V.comap (U ⊓ I : Ideal A).subtype := by
    ext x
    simp only [mem_comap, subtype_apply, mem_inf]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property.2⟩⟩
  rw [hcomap_eq]
  let e1 : SkewLeftBraceEquiv
      ((U ⊓ I : Ideal A) ⧸ (V.comap (U ⊓ I : Ideal A).subtype).toAddSubgroup)
      (((U ⊓ I) ⊔ V : Ideal A) ⧸
        (V.comap ((U ⊓ I) ⊔ V : Ideal A).subtype).toAddSubgroup) :=
    quotientInfEquivSupQuotient (U ⊓ I) V
  refine ⟨e1.trans ?_⟩
  refine quotientEquivOfKerSurj (V.comap ((U ⊓ I) ⊔ V : Ideal A).subtype)
    ((Ideal.Quotient.mk (V.comap U.subtype)).comp
      { toFun := fun x ↦ ⟨x.val, hV_sup_UI.le x.property⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl })
    (fun x ↦ Ideal.Quotient.mk_eq_zero_iff _)
    (fun q ↦ Quotient.inductionOn q fun x ↦ ⟨⟨x.val, hV_sup_UI.ge x.property⟩, rfl⟩)

/-- **Butterfly Branch 2 (centralizer invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcap I \ne V \sqcap I$, then $C_A((U \sqcap I) / (V \sqcap I)) = C_A(U / V)$. -/
theorem factorCentralizer_inf {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊓ I ≠ V ⊓ I) :
    factorCentralizer (U ⊓ I) (V ⊓ I) = factorCentralizer U V := by
  have hsup : U ⊔ I = V ⊔ I := by
    by_contra hsup_ne
    exact hne ((hVU.sup_ne_iff_inf_eq I).mp hsup_ne)
  have hU_eq : U = V ⊔ (U ⊓ I) := by
    calc
      U = U ⊓ (U ⊔ I) := (inf_of_le_left le_sup_left).symm
      _ = U ⊓ (V ⊔ I) := by rw [hsup]
      _ = (V ⊔ I) ⊓ U := inf_comm _ _
      _ = V ⊔ (I ⊓ U) := sup_inf_assoc_of_le I hVU.le
      _ = V ⊔ (U ⊓ I) := by rw [inf_comm]
  have hiff : ∀ X : Ideal A,
      idealCommutator X (U ⊓ I) ≤ V ⊓ I ↔ idealCommutator X U ≤ V := by
    intro X
    constructor
    · intro hXUI
      calc
        idealCommutator X U = idealCommutator X (V ⊔ (U ⊓ I)) := by rw [← hU_eq]
        _ = idealCommutator X V ⊔ idealCommutator X (U ⊓ I) :=
          idealCommutator_sup_right X V (U ⊓ I)
        _ ≤ V := sup_le (idealCommutator_le_right X V) (hXUI.trans inf_le_left)
    · intro hXU
      exact le_inf ((idealCommutator_mono le_rfl inf_le_left).trans hXU)
        ((idealCommutator_le_right X (U ⊓ I)).trans inf_le_right)
  refine le_antisymm ?_ ?_
  · rw [le_factorCentralizer_iff, ← hiff]
    exact idealCommutator_factorCentralizer_le (U ⊓ I) (V ⊓ I)
  · rw [le_factorCentralizer_iff, hiff]
    exact idealCommutator_factorCentralizer_le U V

/-- **Butterfly Branch 2 ($s$-factor invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcap I \ne V \sqcap I$, then $(U \sqcap I) / (V \sqcap I)$ is an $s$-factor if and only if
$U / V$ is an $s$-factor. -/
theorem isSFactor_inf_iff {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊓ I ≠ V ⊓ I) :
    IsSFactor (U ⊓ I) (V ⊓ I) ↔ IsSFactor U V := by
  have hsup : U ⊔ I = V ⊔ I := by
    by_contra hsup_ne
    exact hne ((hVU.sup_ne_iff_inf_eq I).mp hsup_ne)
  have hU_eq : U = V ⊔ (U ⊓ I) := by
    calc
      U = U ⊓ (U ⊔ I) := (inf_of_le_left le_sup_left).symm
      _ = U ⊓ (V ⊔ I) := by rw [hsup]
      _ = (V ⊔ I) ⊓ U := inf_comm _ _
      _ = V ⊔ (I ⊓ U) := sup_inf_assoc_of_le I hVU.le
      _ = V ⊔ (U ⊓ I) := by rw [inf_comm]
  rw [isSFactor_iff_starSubgroup_and_addCommSubgroup,
    isSFactor_iff_starSubgroup_and_addCommSubgroup]
  refine ⟨fun ⟨_, hstar, hcomm⟩ ↦ ⟨hVU.le, ?_, ?_⟩,
    fun ⟨_, hstar, hcomm⟩ ↦ ⟨inf_le_inf_right I hVU.le, ?_, ?_⟩⟩
  · have hsub : starSubgroup (U : Set A) Set.univ ≤
        starSubgroup (V : Set A) Set.univ ⊔
          starSubgroup ((U ⊓ I : Ideal A) : Set A) Set.univ := by
      conv_lhs => rw [hU_eq]
      exact starSubgroup_ideal_sup_univ_le V (U ⊓ I)
    refine hsub.trans (sup_le ?_ (hstar.trans (show (V ⊓ I : Ideal A).toAddSubgroup ≤
        V.toAddSubgroup from (inf_le_left : V ⊓ I ≤ V))))
    rw [starSubgroup_le_iff]
    exact fun v hv a _ ↦ V.star_mem_right hv a
  · conv_lhs => rw [hU_eq]
    rw [addCommSubgroup_ideal_sup_univ_le_iff]
    refine ⟨addCommSubgroup_le_iff.mpr fun v hv a _ ↦ ?_,
      hcomm.trans (show (V ⊓ I : Ideal A).toAddSubgroup ≤ V.toAddSubgroup from
        (inf_le_left : V ⊓ I ≤ V))⟩
    have hcomm_eq : v + a - v - a = v + (a + (-v) + -a) := by
      simp [sub_eq_add_neg, add_assoc]
    exact hcomm_eq ▸ V.add_mem' hv (V.add_conj_mem (neg_mem hv) a)
  · rw [starSubgroup_le_iff]
    intro x hx a _
    exact ⟨starSubgroup_le_iff.mp hstar x hx.1 a (Set.mem_univ a),
      ((U ⊓ I).star_mem_right hx a).2⟩
  · rw [addCommSubgroup_le_iff]
    intro x hx a _
    have hcomm_eq : x + a - x - a = x + (a + (-x) + -a) := by
      simp [sub_eq_add_neg, add_assoc]
    exact ⟨addCommSubgroup_le_iff.mp hcomm x hx.1 a (Set.mem_univ a),
      (hcomm_eq ▸ (U ⊓ I).add_mem' hx ((U ⊓ I).add_conj_mem (neg_mem hx) a)).2⟩

/-- **Butterfly Branch 2 ($c$-factor invariance)**: if $V \lessdot U$ is a chief step and
$U \sqcap I \ne V \sqcap I$, then $(U \sqcap I) / (V \sqcap I)$ is a $c$-factor if and only if
$U / V$ is a $c$-factor. -/
theorem isCFactor_inf_iff {V U : Ideal A} (hVU : IsChiefStep V U) {I : Ideal A}
    (hne : U ⊓ I ≠ V ⊓ I) :
    IsCFactor (U ⊓ I) (V ⊓ I) ↔ IsCFactor U V := by
  rw [isCFactor_iff_factorCentralizer_eq_top, isCFactor_iff_factorCentralizer_eq_top,
    hVU.factorCentralizer_inf hne]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hVU.le, h⟩,
    fun ⟨_, h⟩ ↦ ⟨inf_le_inf_right I hVU.le, h⟩⟩

end IsChiefStep

end ButterflyDichotomy

/-! ### 4. Refined Jordan–Hölder Theorem for Chief Series -/

section JordanHolder

variable {A : Type*} [SkewLeftBrace A]

/-- Two pairs `(V₁, U₁)` and `(V₂, U₂)` of ideals of $A$ are **chief-factor equivalent**
(`Ideal.FactorEquiv`) if their factor quotients `U₁ / (U₁ ⊓ V₁)` and
`U₂ / (U₂ ⊓ V₂)` are isomorphic as skew left braces, they share the same factor centralizer
in $A$, and they agree on being $s$-factors and $c$-factors. -/
def FactorEquiv (p q : Ideal A × Ideal A) : Prop :=
  Nonempty (SkewLeftBraceEquiv
      (p.2 ⧸ (p.1.comap p.2.subtype).toAddSubgroup)
      (q.2 ⧸ (q.1.comap q.2.subtype).toAddSubgroup)) ∧
    factorCentralizer p.2 p.1 = factorCentralizer q.2 q.1 ∧
    (IsSFactor p.2 p.1 ↔ IsSFactor q.2 q.1) ∧
    (IsCFactor p.2 p.1 ↔ IsCFactor q.2 q.1)

/-- Explicit equational unfolding of `SkewLeftBrace.Ideal.FactorEquiv`. -/
theorem factorEquiv_def (p q : Ideal A × Ideal A) :
    FactorEquiv p q =
      (Nonempty (SkewLeftBraceEquiv
          (p.2 ⧸ (p.1.comap p.2.subtype).toAddSubgroup)
          (q.2 ⧸ (q.1.comap q.2.subtype).toAddSubgroup)) ∧
        factorCentralizer p.2 p.1 = factorCentralizer q.2 q.1 ∧
        (IsSFactor p.2 p.1 ↔ IsSFactor q.2 q.1) ∧
        (IsCFactor p.2 p.1 ↔ IsCFactor q.2 q.1)) :=
  rfl

/-- Logical characterization of `SkewLeftBrace.Ideal.FactorEquiv`. -/
@[simp, grind =]
theorem factorEquiv_iff {p q : Ideal A × Ideal A} :
    FactorEquiv p q ↔
      Nonempty (SkewLeftBraceEquiv
          (p.2 ⧸ (p.1.comap p.2.subtype).toAddSubgroup)
          (q.2 ⧸ (q.1.comap q.2.subtype).toAddSubgroup)) ∧
        factorCentralizer p.2 p.1 = factorCentralizer q.2 q.1 ∧
        (IsSFactor p.2 p.1 ↔ IsSFactor q.2 q.1) ∧
        (IsCFactor p.2 p.1 ↔ IsCFactor q.2 q.1) :=
  Iff.rfl

private lemma factorEquiv_refl (p : Ideal A × Ideal A) : FactorEquiv p p :=
  ⟨⟨SkewLeftBraceEquiv.refl _⟩, rfl, Iff.rfl, Iff.rfl⟩

private lemma factorEquiv_symm {p q : Ideal A × Ideal A} (h : FactorEquiv p q) :
    FactorEquiv q p :=
  ⟨h.1.map SkewLeftBraceEquiv.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private lemma factorEquiv_trans {p q r : Ideal A × Ideal A}
    (hpq : FactorEquiv p q) (hqr : FactorEquiv q r) : FactorEquiv p r :=
  ⟨let ⟨e1⟩ := hpq.1; let ⟨e2⟩ := hqr.1; ⟨e1.trans e2⟩,
   hpq.2.1.trans hqr.2.1,
   hpq.2.2.1.trans hqr.2.2.1,
   hpq.2.2.2.trans hqr.2.2.2⟩

private lemma factorEquiv_second_iso {x y : Ideal A}
    (hx : JordanHolderLattice.IsMaximal x (x ⊔ y)) :
    FactorEquiv (x, x ⊔ y) (x ⊓ y, y) := by
  have hstep : IsChiefStep x (x ⊔ y) := hx
  have hne : (x ⊔ y) ⊓ y ≠ x ⊓ y := by
    intro hEq
    have hy_le : y ≤ x := by
      calc
        y = (x ⊔ y) ⊓ y := (inf_of_le_right le_sup_right).symm
        _ = x ⊓ y := hEq
        _ ≤ x := inf_le_left
    exact hstep.ne (sup_of_le_left hy_le).symm
  have h1 : (x ⊔ y) ⊓ y = y := inf_of_le_right le_sup_right
  have hrel : FactorEquiv (x ⊓ y, (x ⊔ y) ⊓ y) (x, x ⊔ y) :=
    ⟨hstep.inf_equiv hne, hstep.factorCentralizer_inf hne,
      hstep.isSFactor_inf_iff hne, hstep.isCFactor_inf_iff hne⟩
  have hsymm := factorEquiv_symm hrel
  rwa [h1] at hsymm

private lemma factorEquiv_of_iso {p q : Ideal A × Ideal A}
    (h : JordanHolderLattice.Iso p q) : FactorEquiv p q :=
  JordanHolderLattice.Iso.rel FactorEquiv
    (fun {_} ↦ factorEquiv_refl _)
    (fun {_ _} ↦ factorEquiv_symm)
    (fun {_ _ _} ↦ factorEquiv_trans)
    (fun {_ _} ↦ factorEquiv_second_iso)
    h

/-- **Endpoint-matched Refined Jordan–Hölder Theorem**: any two composition series `s₁ s₂` in
`Ideal A` with the same head and last element have equal length and admit a bijection
`σ : Fin s₁.length ≃ Fin s₂.length` pairing `FactorEquiv` chief factors. -/
theorem jordanHolder_interval (s₁ s₂ : CompositionSeries (Ideal A))
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.length = s₂.length ∧
      ∃ σ : Fin s₁.length ≃ Fin s₂.length, ∀ l : Fin s₁.length,
        FactorEquiv (s₁ l.castSucc, s₁ l.succ) (s₂ (σ l).castSucc, s₂ (σ l).succ) := by
  obtain ⟨σ, hσ⟩ := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  exact ⟨by simpa using Fintype.card_congr σ, σ, fun l ↦ factorEquiv_of_iso (hσ l)⟩

private def splitPerm {n a : ℕ} (ha : a ≤ n)
    (σ_lo : Fin a ≃ Fin a) (σ_hi : Fin (n - a) ≃ Fin (n - a)) :
    Equiv.Perm (Fin n) :=
  let e1 : Fin n ≃ Fin a ⊕ Fin (n - a) :=
    (finCongr (Nat.add_sub_of_le ha).symm).trans finSumFinEquiv.symm
  e1.trans ((Equiv.sumCongr σ_lo σ_hi).trans e1.symm)

private lemma splitPerm_lt {n a : ℕ} (ha : a ≤ n)
    (σ_lo : Fin a ≃ Fin a) (σ_hi : Fin (n - a) ≃ Fin (n - a))
    (l : Fin n) (hl : l.val < a) :
    (splitPerm ha σ_lo σ_hi l).val = (σ_lo ⟨l.val, hl⟩).val := by
  dsimp [splitPerm]
  have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le ha).symm l) =
      Sum.inl ⟨l.val, hl⟩ := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    ext
    simp [Fin.castAdd]
  rw [h1]
  simp [finSumFinEquiv_apply_left, Fin.castAdd]

private lemma splitPerm_ge {n a : ℕ} (ha : a ≤ n)
    (σ_lo : Fin a ≃ Fin a) (σ_hi : Fin (n - a) ≃ Fin (n - a))
    (l : Fin n) (hl : ¬ l.val < a) :
    (splitPerm ha σ_lo σ_hi l).val = a + (σ_hi ⟨l.val - a, by omega⟩).val := by
  dsimp [splitPerm]
  have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le ha).symm l) =
      Sum.inr ⟨l.val - a, by omega⟩ := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    ext
    simp only [Fin.natAdd, Fin.val_cast, finCongr_apply]
    omega
  rw [h1]
  simp [finSumFinEquiv_apply_right, Fin.natAdd]

/-- **Refined Jordan–Hölder Theorem for Chief Series (split at an ideal $S$)**: given an
ideal $S$ and chief series `ℐ, 𝒥` of $A$ with `ℐ j = S` and `𝒥 i = S`, we have
`i.1 = j.1`, `ℐ.length = 𝒥.length`, and a permutation `σ : Equiv.Perm (Fin ℐ.length)`
preserving `{l | l.1 < j.1}` such that every paired step `(ℐ l.castSucc, ℐ l.succ)` and
`(𝒥 (cast (σ l)).castSucc, 𝒥 (cast (σ l)).succ)` has isomorphic factor quotients, equal
factor centralizers in $A$, and matching $s$-factor and $c$-factor status. -/
theorem jordanHolder_chiefSeries_mem (S : Ideal A)
    (ℐ 𝒥 : CompositionSeries (Ideal A))
    (hℐ : IsChiefSeries ℐ) (h𝒥 : IsChiefSeries 𝒥)
    (j : Fin (ℐ.length + 1)) (i : Fin (𝒥.length + 1))
    (hj : ℐ j = S) (hi : 𝒥 i = S) :
    i.val = j.val ∧ ℐ.length = 𝒥.length ∧
      ∃ (hlen : ℐ.length = 𝒥.length) (σ : Equiv.Perm (Fin ℐ.length)),
        (∀ l : Fin ℐ.length, l.val < j.val ↔ (σ l).val < j.val) ∧
        ∀ l : Fin ℐ.length,
          let Iₗ := ℐ l.succ
          let Iₗ' := ℐ l.castSucc
          let Jσ := 𝒥 ((σ l).cast hlen).succ
          let Jσ' := 𝒥 ((σ l).cast hlen).castSucc
          Nonempty (SkewLeftBraceEquiv
              (Iₗ ⧸ (Iₗ'.comap Iₗ.subtype).toAddSubgroup)
              (Jσ ⧸ (Jσ'.comap Jσ.subtype).toAddSubgroup)) ∧
            factorCentralizer Iₗ Iₗ' = factorCentralizer Jσ Jσ' ∧
            (IsSFactor Iₗ Iₗ' ↔ IsSFactor Jσ Jσ') ∧
            (IsCFactor Iₗ Iₗ' ↔ IsCFactor Jσ Jσ') := by
  have hhead_lo : (ℐ.take j).head = (𝒥.take i).head := by simp [hℐ.1, h𝒥.1]
  have hlast_lo : (ℐ.take j).last = (𝒥.take i).last := by simp [hj, hi]
  obtain ⟨hlen_lo, σ_lo, hσ_lo⟩ :=
    jordanHolder_interval (ℐ.take j) (𝒥.take i) hhead_lo hlast_lo
  have hhead_hi : (ℐ.drop j).head = (𝒥.drop i).head := by simp [hj, hi]
  have hlast_hi : (ℐ.drop j).last = (𝒥.drop i).last := by simp [hℐ.2, h𝒥.2]
  obtain ⟨hlen_hi, σ_hi, hσ_hi⟩ :=
    jordanHolder_interval (ℐ.drop j) (𝒥.drop i) hhead_hi hlast_hi
  have htake_I : (ℐ.take j).length = j.val := RelSeries.take_length ℐ j
  have htake_J : (𝒥.take i).length = i.val := RelSeries.take_length 𝒥 i
  have hdrop_I : (ℐ.drop j).length = ℐ.length - j.val := RelSeries.drop_length ℐ j
  have hdrop_J : (𝒥.drop i).length = 𝒥.length - i.val := RelSeries.drop_length 𝒥 i
  have hij : i.val = j.val := by rw [← htake_I, ← htake_J, hlen_lo]
  have hlen_hi' : ℐ.length - j.val = 𝒥.length - i.val := by rw [← hdrop_I, ← hdrop_J, hlen_hi]
  have hjle : j.val ≤ ℐ.length := Nat.le_of_lt_succ j.isLt
  have hile : i.val ≤ 𝒥.length := Nat.le_of_lt_succ i.isLt
  have hlen : ℐ.length = 𝒥.length := by omega
  let σ_lo' : Fin j.val ≃ Fin j.val :=
    (finCongr htake_I.symm).trans (σ_lo.trans (finCongr (htake_J.trans hij)))
  let σ_hi' : Fin (ℐ.length - j.val) ≃ Fin (ℐ.length - j.val) :=
    (finCongr hdrop_I.symm).trans (σ_hi.trans (finCongr (hdrop_J.trans hlen_hi'.symm)))
  let σ : Equiv.Perm (Fin ℐ.length) := splitPerm hjle σ_lo' σ_hi'
  refine ⟨hij, hlen, hlen, σ, fun l ↦ ?_, fun l ↦ ?_⟩
  · by_cases hl : l.val < j.val
    · have hval : (σ l).val = (σ_lo' ⟨l.val, hl⟩).val := splitPerm_lt hjle σ_lo' σ_hi' l hl
      exact ⟨fun _ ↦ hval ▸ (σ_lo' ⟨l.val, hl⟩).isLt, fun _ ↦ hl⟩
    · have hval : (σ l).val = j.val + (σ_hi' ⟨l.val - j.val, by omega⟩).val :=
        splitPerm_ge hjle σ_lo' σ_hi' l hl
      exact ⟨fun h ↦ (hl h).elim, fun h ↦ by omega⟩
  · by_cases hl : l.val < j.val
    · have hval : (σ l).val = (σ_lo ⟨l.val, by rw [htake_I]; exact hl⟩).val := by
        rw [splitPerm_lt hjle σ_lo' σ_hi' l hl]
        rfl
      have hrel := hσ_lo ⟨l.val, by rw [htake_I]; exact hl⟩
      have hI1 :
          (ℐ.take j) (⟨l.val, by rw [htake_I]; exact hl⟩ : Fin (ℐ.take j).length).succ =
            ℐ l.succ := by
        change ℐ ⟨l.val + 1, _⟩ = ℐ l.succ
        congr 1
      have hI0 :
          (ℐ.take j) (⟨l.val, by rw [htake_I]; exact hl⟩ : Fin (ℐ.take j).length).castSucc =
            ℐ l.castSucc := by
        change ℐ ⟨l.val, _⟩ = ℐ l.castSucc
        congr 1
      have hJ1 : (𝒥.take i) (σ_lo ⟨l.val, by rw [htake_I]; exact hl⟩).succ =
          𝒥 ((σ l).cast hlen).succ := by
        change 𝒥 ⟨(σ_lo ⟨l.val, by rw [htake_I]; exact hl⟩).val + 1, _⟩ =
          𝒥 ((σ l).cast hlen).succ
        congr 1
        ext
        simp [hval]
      have hJ0 : (𝒥.take i) (σ_lo ⟨l.val, by rw [htake_I]; exact hl⟩).castSucc =
          𝒥 ((σ l).cast hlen).castSucc := by
        change 𝒥 ⟨(σ_lo ⟨l.val, by rw [htake_I]; exact hl⟩).val, _⟩ =
          𝒥 ((σ l).cast hlen).castSucc
        congr 1
        ext
        simp [hval]
      dsimp only at hrel ⊢
      rw [hI1, hI0, hJ1, hJ0] at hrel
      exact hrel
    · have hval : (σ l).val = j.val + (σ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩).val := by
        rw [splitPerm_ge hjle σ_lo' σ_hi' l hl]
        rfl
      have hrel := hσ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩
      have hI1 :
          (ℐ.drop j) (⟨l.val - j.val, by rw [hdrop_I]; omega⟩ : Fin (ℐ.drop j).length).succ =
            ℐ l.succ := by
        change ℐ ⟨l.val - j.val + 1 + j.val, _⟩ = ℐ l.succ
        congr 1
        ext
        dsimp
        omega
      have hI0 :
          (ℐ.drop j)
              (⟨l.val - j.val, by rw [hdrop_I]; omega⟩ : Fin (ℐ.drop j).length).castSucc =
            ℐ l.castSucc := by
        change ℐ ⟨l.val - j.val + j.val, _⟩ = ℐ l.castSucc
        congr 1
        ext
        dsimp
        omega
      have hJ1 : (𝒥.drop i) (σ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩).succ =
          𝒥 ((σ l).cast hlen).succ := by
        change 𝒥 ⟨(σ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩).val + 1 + i.val, _⟩ =
          𝒥 ((σ l).cast hlen).succ
        congr 1
        ext
        dsimp
        omega
      have hJ0 : (𝒥.drop i) (σ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩).castSucc =
          𝒥 ((σ l).cast hlen).castSucc := by
        change 𝒥 ⟨(σ_hi ⟨l.val - j.val, by rw [hdrop_I]; omega⟩).val + i.val, _⟩ =
          𝒥 ((σ l).cast hlen).castSucc
        congr 1
        ext
        dsimp
        omega
      dsimp only at hrel ⊢
      rw [hI1, hI0, hJ1, hJ0] at hrel
      exact hrel

/-- **Refined Jordan–Hölder Theorem for Chief Series**: any two chief series `ℐ, 𝒥` of $A$
have the same length and admit a permutation `σ : Equiv.Perm (Fin ℐ.length)` pairing
`FactorEquiv` chief factors. -/
theorem jordanHolder_chiefSeries (ℐ 𝒥 : CompositionSeries (Ideal A))
    (hℐ : IsChiefSeries ℐ) (h𝒥 : IsChiefSeries 𝒥) :
    ℐ.length = 𝒥.length ∧
      ∃ (hlen : ℐ.length = 𝒥.length) (σ : Equiv.Perm (Fin ℐ.length)),
        ∀ l : Fin ℐ.length,
          FactorEquiv (ℐ l.castSucc, ℐ l.succ)
            (𝒥 ((σ l).cast hlen).castSucc, 𝒥 ((σ l).cast hlen).succ) := by
  obtain ⟨_, hlen, hlen', σ, _, hσ⟩ :=
    jordanHolder_chiefSeries_mem ⊤ ℐ 𝒥 hℐ h𝒥
      (Fin.last ℐ.length) (Fin.last 𝒥.length) hℐ.2 h𝒥.2
  exact ⟨hlen, hlen', σ, hσ⟩

/-- **Refined Jordan–Hölder Theorem for Chief Series (explicit factor properties)**: any two
chief series `ℐ, 𝒥` of $A$ have the same length and admit a permutation
`σ : Equiv.Perm (Fin ℐ.length)` pairing isomorphic chief factors with identical factor
centralizers in $A$ and matching $s$-factor and $c$-factor status. -/
theorem jordanHolder_chiefSeries_top (ℐ 𝒥 : CompositionSeries (Ideal A))
    (hℐ : IsChiefSeries ℐ) (h𝒥 : IsChiefSeries 𝒥) :
    ℐ.length = 𝒥.length ∧
      ∃ (hlen : ℐ.length = 𝒥.length) (σ : Equiv.Perm (Fin ℐ.length)),
        ∀ l : Fin ℐ.length,
          let Iₗ := ℐ l.succ
          let Iₗ' := ℐ l.castSucc
          let Jσ := 𝒥 ((σ l).cast hlen).succ
          let Jσ' := 𝒥 ((σ l).cast hlen).castSucc
          Nonempty (SkewLeftBraceEquiv
              (Iₗ ⧸ (Iₗ'.comap Iₗ.subtype).toAddSubgroup)
              (Jσ ⧸ (Jσ'.comap Jσ.subtype).toAddSubgroup)) ∧
            factorCentralizer Iₗ Iₗ' = factorCentralizer Jσ Jσ' ∧
            (IsSFactor Iₗ Iₗ' ↔ IsSFactor Jσ Jσ') ∧
            (IsCFactor Iₗ Iₗ' ↔ IsCFactor Jσ Jσ') := by
  obtain ⟨hlen, hlen', σ, hσ⟩ := jordanHolder_chiefSeries ℐ 𝒥 hℐ h𝒥
  exact ⟨hlen, hlen', σ, fun l ↦ factorEquiv_iff.mp (hσ l)⟩

end JordanHolder

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma toSubgroup_injective_ideal {A : Type*} [SkewLeftBrace A] :
    Function.Injective (Ideal.toSubgroup : Ideal A → Subgroup A) :=
  fun _ _ h ↦ ext fun a ↦ SetLike.ext_iff.mp h a

/-- **Witness 1 (chief series length & proper ideal splitting)**: in the trivial skew left brace on
$\mathbb{Z}/6\mathbb{Z}$, there exists a nontrivial proper ideal $S$ (the order-$3$ subgroup), and a
chief series passing through $S$ of length `2` with `S` at index `1` whose chief factors are both
$c$-factors (and hence $s$-factors). -/
theorem exists_nontrivial_chiefSeries_length_two_zmod6 :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Ideal A)
      (ℐ : CompositionSeries (Ideal A)) (j : Fin (ℐ.length + 1)),
      Nontrivial A ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧ IsChiefSeries ℐ ∧ ℐ j = S ∧
        ℐ.length = 2 ∧ j.val = 1 ∧
        (∀ l : Fin ℐ.length, IsCFactor (ℐ l.succ) (ℐ l.castSucc)) := by
  let S_add : AddSubgroup (TrivialSkewLeftBrace (ZMod 6)) :=
    AddSubgroup.zmultiples (TrivialSkewLeftBrace.ofAdd (2 : ZMod 6))
  have hS_lam :
      ∀ a : TrivialSkewLeftBrace (ZMod 6), ∀ x ∈ S_add, lambdaFun a x ∈ S_add := by
    intro a x hx
    rwa [lambdaFun_apply, TrivialSkewLeftBrace.isTrivial, neg_add_cancel_left]
  let S : Ideal (TrivialSkewLeftBrace (ZMod 6)) :=
    { toSubbrace := Subbrace.ofLambdaInvariant S_add hS_lam
      add_normal' := fun n hn g ↦ by
        change g + n + -g ∈ S_add
        have hcomm : g + n = n + g := TrivialSkewLeftBrace.ext (add_comm g.toAdd n.toAdd)
        rw [hcomm, add_assoc, add_neg_cancel, add_zero]
        exact hn
      lambda_mem' := hS_lam
      star_right_mem' := fun u _ a ↦ by
        change star u a ∈ S_add
        rw [star_apply, TrivialSkewLeftBrace.isTrivial, neg_add_cancel_left, sub_self]
        exact S_add.zero_mem }
  have hS_ne_bot : S ≠ ⊥ := by
    intro h
    have hmem : TrivialSkewLeftBrace.ofAdd (2 : ZMod 6) ∈
        (⊥ : Ideal (TrivialSkewLeftBrace (ZMod 6))) :=
      h ▸ AddSubgroup.mem_zmultiples (TrivialSkewLeftBrace.ofAdd (2 : ZMod 6))
    have h2 : (2 : ZMod 6) = 0 := congrArg TrivialSkewLeftBrace.toAdd (mem_bot.mp hmem)
    revert h2; decide
  have hS_ne_top : S ≠ ⊤ := by
    intro h
    have hmem : TrivialSkewLeftBrace.ofAdd (1 : ZMod 6) ∈ S :=
      h ▸ mem_top (TrivialSkewLeftBrace.ofAdd (1 : ZMod 6))
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hmod : (k : ZMod 6) * 2 = 1 := by
      have h1 : k • (2 : ZMod 6) = 1 := congrArg TrivialSkewLeftBrace.toAdd hk
      simpa [zsmul_eq_mul] using h1
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_mul] at hval
    have h2val : (2 : ZMod 6).val = 2 := rfl
    have h1val : (1 : ZMod 6).val = 1 := rfl
    rw [h2val, h1val] at hval
    omega
  have hcardZ6 : Nat.card (TrivialSkewLeftBrace (ZMod 6)) = 6 := by
    rw [Nat.card_congr (TrivialSkewLeftBrace.equiv (ZMod 6)), Nat.card_zmod]
  have hcardS : Nat.card S = 3 := by
    let f : ZMod 3 → S := fun x ↦
      ⟨TrivialSkewLeftBrace.ofAdd (2 * (x.val : ZMod 6)),
        ⟨(x.val : ℤ), by
          apply TrivialSkewLeftBrace.ext
          change (x.val : ℤ) • (2 : ZMod 6) = 2 * (x.val : ZMod 6)
          simp [zsmul_eq_mul, mul_comm]⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨y, k, hk⟩ ↦ ?_⟩
      · have hval : (2 * (x.val : ZMod 6)) = 2 * (y.val : ZMod 6) :=
          congrArg TrivialSkewLeftBrace.toAdd (congrArg Subtype.val hxy)
        have hnat : (2 * x.val) % 6 = (2 * y.val) % 6 := by
          have hmv := congrArg ZMod.val hval
          rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_mul, ZMod.val_natCast] at hmv
          have h2 : (2 : ZMod 6).val = 2 := rfl
          rw [h2] at hmv
          have hx3 : x.val < 3 := x.val_lt
          have hy3 : y.val < 3 := y.val_lt
          have hx6 : x.val % 6 = x.val := Nat.mod_eq_of_lt (by omega)
          have hy6 : y.val % 6 = y.val := Nat.mod_eq_of_lt (by omega)
          rwa [hx6, hy6] at hmv
        have hx3 : x.val < 3 := x.val_lt
        have hy3 : y.val < 3 := y.val_lt
        have hxy_val : x.val = y.val := by omega
        exact ZMod.val_injective 3 hxy_val
      · refine ⟨(k : ZMod 3), Subtype.ext ?_⟩
        apply TrivialSkewLeftBrace.ext
        change 2 * ((k : ZMod 3).val : ZMod 6) = y.toAdd
        have hk' : k • (2 : ZMod 6) = y.toAdd := congrArg TrivialSkewLeftBrace.toAdd hk
        rw [← hk', zsmul_eq_mul, mul_comm]
        have hk3 : (((k : ZMod 3).val : ℤ)) = k % 3 := ZMod.val_intCast (n := 3) k
        have hk6 : (((k : ZMod 6).val : ℤ)) = k % 6 := ZMod.val_intCast (n := 6) k
        apply ZMod.val_injective 6
        rw [ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast]
        have h2 : (2 : ZMod 6).val = 2 := rfl
        rw [h2]
        omega
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_zmod]
  have hS_min : IsMinimal S := by
    refine ⟨hS_ne_bot, fun K hKS ↦ ?_⟩
    have hdvd : Nat.card K ∣ 3 := by
      rw [← hcardS]
      exact Subgroup.card_dvd_of_le (show K.toSubgroup ≤ S.toSubgroup from hKS)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · left
      apply toSubgroup_injective_ideal
      exact (Subgroup.eq_bot_iff_card K.toSubgroup).mpr h1
    · right
      apply toSubgroup_injective_ideal
      exact Subgroup.eq_of_le_of_card_ge hKS (by change Nat.card S ≤ Nat.card K; rw [hcardS, h3])
  have hS_top : IsChiefStep S ⊤ := by
    rw [isChiefStep_iff_lt_and_forall_le]
    refine ⟨lt_top_iff_ne_top.mpr hS_ne_top, fun K hSK _ ↦ ?_⟩
    have h3dvd : 3 ∣ Nat.card K := by
      rw [← hcardS]
      exact Subgroup.card_dvd_of_le (show S.toSubgroup ≤ K.toSubgroup from hSK)
    have hdvd6 : Nat.card K ∣ 6 := by
      have hsub := Subgroup.card_dvd_of_le
        (show K.toSubgroup ≤ (⊤ : Subgroup (TrivialSkewLeftBrace (ZMod 6))) from le_top)
      change Nat.card K ∣ Nat.card (⊤ : Subgroup (TrivialSkewLeftBrace (ZMod 6))) at hsub
      rwa [Nat.card_congr (Subgroup.topEquiv.toEquiv), hcardZ6] at hsub
    have hK_le6 : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hK_pos : 0 < Nat.card K := Nat.card_pos
    have hcard_cases : Nat.card K = 3 ∨ Nat.card K = 6 := by
      obtain ⟨m, hm⟩ := h3dvd
      have hm_le : m ≤ 2 := by nlinarith
      have hm_pos : 1 ≤ m := by nlinarith
      interval_cases m
      · left; omega
      · right; omega
    rcases hcard_cases with h3 | h6
    · left
      apply toSubgroup_injective_ideal
      exact (Subgroup.eq_of_le_of_card_ge hSK
        (by change Nat.card K ≤ Nat.card S; rw [hcardS, h3])).symm
    · right
      apply toSubgroup_injective_ideal
      exact Subgroup.eq_top_of_card_eq K.toSubgroup
        (by change Nat.card K = Nat.card (TrivialSkewLeftBrace (ZMod 6)); rw [hcardZ6, h6])
  let ℐ : CompositionSeries (Ideal (TrivialSkewLeftBrace (ZMod 6))) :=
    { length := 2
      toFun := ![⊥, S, ⊤]
      step := fun i ↦ by
        fin_cases i
        · exact isChiefStep_bot_iff.mpr hS_min
        · exact hS_top }
  have hnt : Nontrivial (TrivialSkewLeftBrace (ZMod 6)) :=
    ⟨TrivialSkewLeftBrace.ofAdd 0, TrivialSkewLeftBrace.ofAdd 1, fun h ↦ by
      have h01 : (0 : ZMod 6) = 1 := congrArg TrivialSkewLeftBrace.toAdd h
      revert h01; decide⟩
  refine ⟨TrivialSkewLeftBrace (ZMod 6), inferInstance, S, ℐ, 1, hnt, hS_ne_bot,
    hS_ne_top, ⟨rfl, rfl⟩, rfl, rfl, rfl, fun l ↦ ?_⟩
  rw [isCFactor_iff_idealCommutator_top_le]
  refine ⟨(ℐ.step l).le, ?_⟩
  have htop_comm : idealCommutator (⊤ : Ideal (TrivialSkewLeftBrace (ZMod 6))) ⊤ = ⊥ := by
    rw [← le_bot_iff, ← map_quotient_le_center_iff (A := TrivialSkewLeftBrace (ZMod 6))
      (I := ⊤) (J := ⊥)]
    intro q hq
    rw [mem_center_iff_star_eq_zero]
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ⊥ y
      obtain ⟨x, _, rfl⟩ := hq
      rw [← (Ideal.Quotient.mk ⊥).map_star, Ideal.Quotient.mk_eq_zero_iff]
      have hxs : star x a = 0 := by
        rw [star_apply, TrivialSkewLeftBrace.isTrivial, neg_add_cancel_left, sub_self]
      rw [hxs]; exact zero_mem _
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ⊥ y
      obtain ⟨x, _, rfl⟩ := hq
      rw [← (Ideal.Quotient.mk ⊥).map_star, Ideal.Quotient.mk_eq_zero_iff]
      have hxs : star a x = 0 := by
        rw [star_apply, TrivialSkewLeftBrace.isTrivial, neg_add_cancel_left, sub_self]
      rw [hxs]; exact zero_mem _
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ⊥ y
      obtain ⟨x, _, rfl⟩ := hq
      rw [← (Ideal.Quotient.mk ⊥).map_add, ← (Ideal.Quotient.mk ⊥).map_sub,
        ← (Ideal.Quotient.mk ⊥).map_sub, Ideal.Quotient.mk_eq_zero_iff]
      have hcomm : x + a - x - a = 0 := by
        have hxa : x + a = a + x := TrivialSkewLeftBrace.ext (add_comm x.toAdd a.toAdd)
        rw [hxa, add_sub_cancel_right, sub_self]
      rw [hcomm]; exact zero_mem _
  exact (idealCommutator_mono le_top le_rfl).trans (htop_comm.le.trans bot_le)

@[ext]
private structure SemidirectZ3Z2JH where
  val : ZMod 3 × ZMod 2
  deriving DecidableEq

private def semidirectZ3Z2JHEquiv : SemidirectZ3Z2JH ≃ ZMod 3 × ZMod 2 where
  toFun := SemidirectZ3Z2JH.val
  invFun := SemidirectZ3Z2JH.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private instance : Fintype SemidirectZ3Z2JH :=
  Fintype.ofEquiv (ZMod 3 × ZMod 2) semidirectZ3Z2JHEquiv.symm

private instance : AddCommGroup SemidirectZ3Z2JH where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg SemidirectZ3Z2JH.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg SemidirectZ3Z2JH.mk (zero_add x.val)
  add_zero x := congrArg SemidirectZ3Z2JH.mk (add_zero x.val)
  neg_add_cancel x := congrArg SemidirectZ3Z2JH.mk (neg_add_cancel x.val)
  add_comm x y := congrArg SemidirectZ3Z2JH.mk (add_comm x.val y.val)

private instance : SkewLeftBrace SemidirectZ3Z2JH where
  one := ⟨0⟩
  mul x y := ⟨(x.val.1 + (if x.val.2 = 0 then y.val.1 else -y.val.1), x.val.2 + y.val.2)⟩
  inv x := ⟨(if x.val.2 = 0 then -x.val.1 else x.val.1, -x.val.2)⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_add := by decide

private instance : Nontrivial SemidirectZ3Z2JH :=
  ⟨⟨(1, 0)⟩, ⟨(0, 0)⟩, by decide⟩

/-- **Witness 2 (separation of $s$-factors from $c$-factors on a chief step)**: in the
$6$-element semidirect skew left brace $\mathbb{Z}/3\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}$, the
order-$3$ ideal $M = \mathbb{Z}/3\mathbb{Z} \times \{0\}$ gives a chief step $\bot \lessdot M$
which is an $s$-factor (since $M \le \mathrm{Soc}(A)$) yet *not* a $c$-factor (since
$\lambda_{(0, 1)}(1, 0) = (2, 0) \ne (1, 0)$). -/
theorem exists_nontrivial_chiefStep_isSFactor_not_isCFactor :
    ∃ (A : Type) (_ : SkewLeftBrace A) (M : Ideal A),
      Nontrivial A ∧ IsChiefStep ⊥ M ∧ IsSFactor M ⊥ ∧ ¬ IsCFactor M ⊥ := by
  let M_add : AddSubgroup SemidirectZ3Z2JH :=
    { carrier := {x : SemidirectZ3Z2JH | x.val.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.val.2 + b.val.2 = 0
        rw [ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change -a.val.2 = 0
        rw [ha, neg_zero] }
  have hM_lam : ∀ a : SemidirectZ3Z2JH, ∀ x ∈ M_add, lambdaFun a x ∈ M_add := by
    intro a x hx
    change (-a.val.2 + (a.val.2 + x.val.2)) = 0
    rw [hx, add_zero, neg_add_cancel]
  let M : Ideal SemidirectZ3Z2JH :=
    { toSubbrace := Subbrace.ofLambdaInvariant M_add hM_lam
      add_normal' := fun n hn g ↦ by
        change g.val.2 + n.val.2 + -g.val.2 = 0
        rw [hn, add_zero, add_neg_cancel]
      lambda_mem' := hM_lam
      star_right_mem' := fun u _ a ↦ by
        change (star u a).val.2 = 0
        rw [star_apply, sub_eq_add_neg]
        change (-u.val.2 + (u.val.2 + a.val.2)) + -a.val.2 = 0
        rw [neg_add_cancel_left, add_neg_cancel] }
  have hM_ne_bot : M ≠ ⊥ := by
    intro h
    have hmem : (⟨(1, 0)⟩ : SemidirectZ3Z2JH) ∈ (⊥ : Ideal SemidirectZ3Z2JH) :=
      h ▸ (rfl : (0 : ZMod 2) = 0)
    rw [mem_bot] at hmem
    revert hmem; decide
  have hcardM : Nat.card M = 3 := by
    let e : M ≃ ZMod 3 :=
      { toFun := fun x ↦ x.val.val.1
        invFun := fun z ↦ ⟨⟨(z, 0)⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩⟩, hb⟩ ↦ by
          have hb0 : b = 0 := hb
          subst hb0
          rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  have hM_min : IsMinimal M := by
    refine ⟨hM_ne_bot, fun K hKM ↦ ?_⟩
    have hdvd : Nat.card K ∣ 3 := by
      rw [← hcardM]
      exact Subgroup.card_dvd_of_le (show K.toSubgroup ≤ M.toSubgroup from hKM)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · left
      apply toSubgroup_injective_ideal
      exact (Subgroup.eq_bot_iff_card K.toSubgroup).mpr h1
    · right
      apply toSubgroup_injective_ideal
      exact Subgroup.eq_of_le_of_card_ge hKM
        (by change Nat.card M ≤ Nat.card K; rw [hcardM, h3])
  have hSFactor : IsSFactor M ⊥ := by
    rw [isSFactor_iff_starSubgroup_and_addCommSubgroup]
    refine ⟨bot_le, starSubgroup_le_iff.mpr fun u hu a _ ↦ ?_,
      addCommSubgroup_le_iff.mpr fun u _ a _ ↦ ?_⟩
    · have hu0 : u.val.2 = 0 := hu
      apply SemidirectZ3Z2JH.ext
      have hmul : (u * a).val = (u.val.1 + a.val.1, u.val.2 + a.val.2) := by
        change (u.val.1 + (if u.val.2 = 0 then a.val.1 else -a.val.1), u.val.2 + a.val.2) = _
        split_ifs
        rfl
      rw [star_apply, sub_eq_add_neg]
      change (-u.val + (u * a).val) + -a.val = (0 : ZMod 3 × ZMod 2)
      rw [hmul]
      ext <;> dsimp <;> ring
    · have hcomm : u + a - u - a = 0 := by
        rw [add_comm u a, add_sub_cancel_right, sub_self]
      exact hcomm
  have hnot_CFactor : ¬ IsCFactor M ⊥ := by
    intro hCF
    rw [isCFactor_iff_idealCommutator_top_le] at hCF
    have hmem :
        star (⟨(0, 1)⟩ : SemidirectZ3Z2JH) ⟨(1, 0)⟩ ∈ (⊥ : Ideal SemidirectZ3Z2JH) :=
      hCF.2 (star_mem_idealCommutator_right (show (⟨(1, 0)⟩ : SemidirectZ3Z2JH) ∈ M from rfl)
        (show (⟨(0, 1)⟩ : SemidirectZ3Z2JH) ∈ (⊤ : Ideal _) from mem_top _))
    rw [mem_bot] at hmem
    revert hmem; decide
  exact ⟨SemidirectZ3Z2JH, inferInstance, M, inferInstance, isChiefStep_bot_iff.mpr hM_min,
    hSFactor, hnot_CFactor⟩

end Witnesses

end SkewLeftBrace.Ideal
