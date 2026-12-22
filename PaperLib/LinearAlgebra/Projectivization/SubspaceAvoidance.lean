module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Projective Subspace Avoidance over Finite Fields

Over a finite field `F` of cardinality `q := Nat.card F`, a subset `S ⊆ ℙ F V` of an
`N`-dimensional projective space (`Module.finrank F V = N + 1`) whose cardinality is strictly
smaller than `#ℙ^n(F) = (q ^ (n + 1) - 1) / (q - 1)` (`n ≤ N`) can always be avoided by an
`n`-codimensional projective subspace `L : Projectivization.Subspace F V`
(`Module.finrank F L.submodule = N + 1 - n`, `Disjoint (L : Set (ℙ F V)) S`). This module
proves projective subspace avoidance over arbitrary finite fields, derives its linear-subspace,
surjective quotient-map, and prime-field (`ZMod p`) specializations, establishes sharpness when `S`
is an `n`-dimensional projective subspace via Grassmann's intersection law, and exhibits concrete
non-vacuity witnesses over `ZMod 3`.

## Main declarations

* `Projectivization.Subspace.equivProjectivizationSubmodule`,
  `Projectivization.Subspace.coe_equivProjectivizationSubmodule_apply`,
  `Projectivization.Subspace.equivProjectivizationSubmodule_mk`,
  `Projectivization.Subspace.equivProjectivizationSubmodule_symm_mk`,
  `Projectivization.Subspace.map_subtype_equivProjectivizationSubmodule_symm`: canonical
  equivalence `ℙ K L.submodule ≃ L` induced by `L.submodule.subtype` and its `@[simp]` API.
* `Projectivization.card_eq_pow_finrank_sub_one_div`,
  `Projectivization.sub_one_mul_card_eq_pow_finrank_sub_one`,
  `Projectivization.Subspace.card_eq_pow_finrank_sub_one_div`,
  `Projectivization.Subspace.sub_one_mul_card_eq_pow_finrank_sub_one`: finite projective space and
  projective subspace point-counting formulas in terms of `Nat.card F` and `Module.finrank`.
* `Projectivization.exists_subspace_disjoint_of_card_lt`,
  `Projectivization.exists_subspace_disjoint_of_ncard_lt`: projective subspace avoidance theorem
  producing `L : Subspace F V` of `finrank` `N + 1 - n` disjoint from `S`.
* `Projectivization.exists_submodule_disjoint_of_card_lt`,
  `Projectivization.exists_surjective_linearMap_ker_disjoint_of_card_lt`,
  `Projectivization.exists_subspace_disjoint_of_card_lt_zmod`,
  `Projectivization.exists_surjective_linearMap_ker_disjoint_of_card_lt_zmod`: linear-submodule,
  surjective linear-map, and prime-field (`ZMod p`) corollaries.
* `Projectivization.not_exists_subspace_disjoint_of_subspace_finrank`,
  `Projectivization.exists_subspace_disjoint_fin_three_zmod_three`,
  `Projectivization.not_exists_subspace_disjoint_line_fin_three_zmod_three`: Grassmann sharpness
  at `#S = #ℙ^n(F)` and `[Nontrivial]` witnesses over `ZMod 3`.

## References

* Julian Lawrence Demeio, *Ramified descent*, arXiv:2112.00843 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

namespace Subspace

section EquivSubmodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma rep_mem_submodule {L : Subspace K V} {p : ℙ K V} (hp : p ∈ L) :
    p.rep ∈ L.submodule :=
  (mem_submodule_iff L p.rep_ne_zero).mpr (by rwa [p.mk_rep])

private lemma subtype_rep_ne_zero {L : Subspace K V} {p : ℙ K V} (hp : p ∈ L) :
    (⟨p.rep, rep_mem_submodule hp⟩ : L.submodule) ≠ 0 :=
  fun h ↦ p.rep_ne_zero (congr_arg Subtype.val h)

/-- Canonical equivalence between the projectivization `ℙ K L.submodule` of the underlying
`K`-submodule of `L : Subspace K V` and the subtype `L` of points in `ℙ K V`. -/
noncomputable def equivProjectivizationSubmodule (L : Subspace K V) : ℙ K L.submodule ≃ L where
  toFun q :=
    ⟨Projectivization.map L.submodule.subtype L.submodule.subtype_injective q, by
      induction q using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, ← mem_submodule_iff L]
      exact v.property⟩
  invFun p :=
    Projectivization.mk K (⟨p.val.rep, rep_mem_submodule p.property⟩ : L.submodule)
      (subtype_rep_ne_zero p.property)
  left_inv q := by
    induction q using Projectivization.ind with | h v hv =>
    dsimp only [Projectivization.map_mk]
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K (L.submodule.subtype v)
      (map_zero L.submodule.subtype ▸ L.submodule.subtype_injective.ne hv)
    exact (Projectivization.mk_eq_mk_iff K _ _ _ hv).mpr
      ⟨c, Subtype.ext (by simpa only [Units.smul_def, SetLike.val_smul,
        Submodule.coe_subtype] using hc)⟩
  right_inv p := by
    rcases p with ⟨p, hp⟩
    exact Subtype.ext p.mk_rep

/-- Definitional unfolding of the forward map of `equivProjectivizationSubmodule`. -/
theorem equivProjectivizationSubmodule_def (L : Subspace K V) (q : ℙ K L.submodule) :
    (equivProjectivizationSubmodule L q : ℙ K V) =
      Projectivization.map L.submodule.subtype L.submodule.subtype_injective q := by rfl

/-- Evaluating `equivProjectivizationSubmodule L` on `q` applies `Projectivization.map` along
`L.submodule.subtype`. -/
@[simp, grind =] theorem coe_equivProjectivizationSubmodule_apply (L : Subspace K V)
    (q : ℙ K L.submodule) :
    (equivProjectivizationSubmodule L q : ℙ K V) =
      Projectivization.map L.submodule.subtype L.submodule.subtype_injective q := by rfl

/-- Evaluating `equivProjectivizationSubmodule L` on `[v]` for `v : L.submodule` produces
`[v.1] ∈ L`. -/
theorem equivProjectivizationSubmodule_mk (L : Subspace K V) {v : L.submodule} (hv : v ≠ 0) :
    equivProjectivizationSubmodule L (Projectivization.mk K v hv) =
      ⟨Projectivization.mk K v.val (fun h ↦ hv (Subtype.ext h)),
        (mem_submodule_iff L (fun h ↦ hv (Subtype.ext h))).mp v.property⟩ := by
  apply Subtype.ext
  rfl

/-- Evaluating `(equivProjectivizationSubmodule L).symm` on `[v] ∈ L` recovers `[⟨v, _⟩]`. -/
@[simp, grind =] theorem equivProjectivizationSubmodule_symm_mk (L : Subspace K V)
    {v : V} (hv : v ≠ 0) (hp : Projectivization.mk K v hv ∈ L) :
    (equivProjectivizationSubmodule L).symm ⟨Projectivization.mk K v hv, hp⟩ =
      Projectivization.mk K (⟨v, (mem_submodule_iff L hv).mpr hp⟩ : L.submodule)
        (fun h ↦ hv (congr_arg Subtype.val h)) := by
  apply (equivProjectivizationSubmodule L).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Mapping `(equivProjectivizationSubmodule L).symm p` along `L.submodule.subtype` recovers
`(p : ℙ K V)`. -/
@[simp, grind =] theorem map_subtype_equivProjectivizationSubmodule_symm (L : Subspace K V)
    (p : L) :
    Projectivization.map L.submodule.subtype L.submodule.subtype_injective
      ((equivProjectivizationSubmodule L).symm p) = (p : ℙ K V) := by
  rw [← coe_equivProjectivizationSubmodule_apply, Equiv.apply_symm_apply]

end EquivSubmodule

end Subspace

/-! ### Finite Projective Space and Subspace Cardinality -/

section Cardinality

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over a finite field `F`, the point cardinality of a finite-dimensional projective space `ℙ F V`
equals `(Nat.card F ^ Module.finrank F V - 1) / (Nat.card F - 1)`. -/
theorem card_eq_pow_finrank_sub_one_div [Finite F] [FiniteDimensional F V] :
    Nat.card (ℙ F V) = (Nat.card F ^ Module.finrank F V - 1) / (Nat.card F - 1) := by
  rw [card'' F V, Module.natCard_eq_pow_finrank (K := F) (V := V)]

/-- Over any field `F`, `(Nat.card F - 1) * Nat.card (ℙ F V) = Nat.card F ^ finrank F V - 1`
for any finite-dimensional `F`-vector space `V`. -/
theorem sub_one_mul_card_eq_pow_finrank_sub_one [FiniteDimensional F V] :
    (Nat.card F - 1) * Nat.card (ℙ F V) = Nat.card F ^ Module.finrank F V - 1 := by
  rw [mul_comm, ← card F V, Module.natCard_eq_pow_finrank (K := F) (V := V)]

namespace Subspace

/-- Over a finite field `F`, the point cardinality `Nat.card (L : Set (ℙ F V))` of a projective
subspace `L : Subspace F V` with finite-dimensional underlying submodule equals
`(Nat.card F ^ Module.finrank F L.submodule - 1) / (Nat.card F - 1)`. -/
theorem card_eq_pow_finrank_sub_one_div [Finite F] (L : Subspace F V)
    [Module.Finite F L.submodule] :
    Nat.card (L : Set (ℙ F V)) =
      (Nat.card F ^ Module.finrank F L.submodule - 1) / (Nat.card F - 1) := by
  change Nat.card L = _
  rw [← Nat.card_congr (equivProjectivizationSubmodule L),
    Projectivization.card_eq_pow_finrank_sub_one_div]

/-- Fraction-free cardinality identity for a projective subspace `L : Subspace F V` with
finite-dimensional underlying submodule over any field `F`. -/
theorem sub_one_mul_card_eq_pow_finrank_sub_one (L : Subspace F V)
    [Module.Finite F L.submodule] :
    (Nat.card F - 1) * Nat.card (L : Set (ℙ F V)) =
      Nat.card F ^ Module.finrank F L.submodule - 1 := by
  change (Nat.card F - 1) * Nat.card L = _
  rw [← Nat.card_congr (equivProjectivizationSubmodule L),
    Projectivization.sub_one_mul_card_eq_pow_finrank_sub_one]

end Subspace

end Cardinality

/-! ### Projective Subspace Avoidance via Linear Projection -/

section SubspaceAvoidance

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma surjective_linearProjection_of_forall_inter_nonempty [FiniteDimensional F V]
    {L : Subspace F V} {S : Set (ℙ F V)} [Nonempty (ℙ F (V ⧸ L.submodule))]
    (hdisj : Disjoint (L : Set (ℙ F V)) S)
    (hinter : ∀ M : Subspace F V,
      Module.finrank F M.submodule = Module.finrank F L.submodule + 1 →
      ((M : Set (ℙ F V)) ∩ S).Nonempty) :
    Function.Surjective (fun x : S ↦ linearProjection L.submodule.mkQ x.val) := by
  intro q
  induction q using ind with | h y hy =>
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective L.submodule y
  have hvL : v ∉ L.submodule := fun h ↦ hy (by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h)
  let U : Submodule F V := L.submodule ⊔ (F ∙ v)
  have hdimU : Module.finrank F U = Module.finrank F L.submodule + 1 :=
    Submodule.finrank_sup_span_singleton hvL
  obtain ⟨p, hpU, hpS⟩ := hinter U.projectivization (by
    rw [Subspace.submodule.apply_symm_apply]
    exact hdimU)
  have hp_not_L : p ∉ L := fun hpL ↦ Set.disjoint_left.mp hdisj hpL hpS
  refine ⟨⟨p, hpS⟩, ?_⟩
  induction p using ind with | h u hu =>
  dsimp only
  have huL : u ∉ L.submodule := fun h ↦ hp_not_L ((Subspace.mem_submodule_iff L hu).mp h)
  have huQ : L.submodule.mkQ u ≠ 0 := fun h ↦
    huL ((Submodule.Quotient.mk_eq_zero L.submodule).mp h)
  rw [linearProjection_mk L.submodule.mkQ hu huQ]
  have huU : u ∈ L.submodule ⊔ (F ∙ v) := (Submodule.mk_mem_projectivization_iff U hu).mp hpU
  obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.mp huU
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at huL
    exact huL hl
  have hmap : L.submodule.mkQ (l + c • v) = c • L.submodule.mkQ v := by
    rw [map_add, Submodule.mkQ_apply L.submodule l,
      (Submodule.Quotient.mk_eq_zero L.submodule).mpr hl, zero_add, map_smul]
  exact (mk_eq_mk_iff' F _ _ huQ hy).mpr ⟨c, hmap.symm⟩

/-- **Projective subspace avoidance**: over a finite field `F`, if `V` is an `(N + 1)`-dimensional
`F`-vector space, `n ≤ N`, and `S ⊆ ℙ F V` satisfies
`Nat.card S < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)`, then there exists a projective
subspace `L : Subspace F V` of projective codimension `n`
(`Module.finrank F L.submodule = N + 1 - n`) disjoint from `S`. -/
theorem exists_subspace_disjoint_of_card_lt [Finite F] {N n : ℕ}
    (hV : Module.finrank F V = N + 1) (hn : n ≤ N) {S : Set (ℙ F V)}
    (hS : Nat.card S < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)) :
    ∃ L : Subspace F V,
      Module.finrank F L.submodule = N + 1 - n ∧ Disjoint (L : Set (ℙ F V)) S := by
  classical
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  let P : ℕ → Prop := fun k ↦
    ∀ M : Subspace F V, Module.finrank F M.submodule = k + 1 → ((M : Set (ℙ F V)) ∩ S).Nonempty
  by_cases hS_empty : S = ∅
  · subst hS_empty
    obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
      (h := N + 1 - n) (by rw [finrank_top, hV]; omega)
    exact ⟨U.projectivization, by rw [Subspace.submodule.apply_symm_apply, hU],
      Set.disjoint_empty _⟩
  have hS_nonempty : S.Nonempty := Set.ne_empty_iff_nonempty.mp hS_empty
  have hPN : P N := by
    intro M hM
    have htop : M = ⊤ := Subspace.submodule.injective <|
      (Submodule.eq_top_of_finrank_eq (hM.trans hV.symm)).trans Subspace.submodule.map_top.symm
    obtain ⟨p, hp⟩ := hS_nonempty
    exact ⟨p, by rw [htop, Subspace.coe_top]; trivial, hp⟩
  have hexP : ∃ k, P k := ⟨N, hPN⟩
  let k := Nat.find hexP
  have hkP : P k := Nat.find_spec hexP
  have hk_le : k ≤ N := Nat.find_min' hexP hPN
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · exfalso
    have hall : S = Set.univ := Set.eq_univ_of_forall fun p ↦ by
      obtain ⟨x, hxM, hxS⟩ := hkP (Subspace.span {p}) (by
        rw [Subspace.submodule_span_singleton, p.finrank_submodule, hk0])
      have hxp : x = p := by
        have hx_mem : x ∈ (Subspace.span {p}).submodule.projectivization := by
          rw [Subspace.submodule.symm_apply_apply]
          exact hxM
        have hle : x.submodule ≤ p.submodule := by
          have := (Submodule.mem_projectivization_iff_submodule_le
            (Subspace.span {p}).submodule x).mp hx_mem
          rwa [Subspace.submodule_span_singleton] at this
        exact submodule_injective (Submodule.eq_of_le_of_finrank_eq hle
          (x.finrank_submodule.trans p.finrank_submodule.symm))
      exact hxp ▸ hxS
    have hcardS : Nat.card S = (Nat.card F ^ (N + 1) - 1) / (Nat.card F - 1) := by
      rw [hall, Nat.card_coe_set_eq, Set.ncard_univ, card_eq_pow_finrank_sub_one_div, hV]
    have hmono : (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1) ≤
        (Nat.card F ^ (N + 1) - 1) / (Nat.card F - 1) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by omega) (by omega)) 1)
    omega
  · have hk1_lt : k - 1 < k := by omega
    have hnot : ¬ P (k - 1) := Nat.find_min hexP hk1_lt
    dsimp only [P] at hnot
    push Not at hnot
    obtain ⟨L, hL_dim, hL_empty⟩ := hnot
    have hL_disj : Disjoint (L : Set (ℙ F V)) S :=
      Set.disjoint_iff_inter_eq_empty.mpr hL_empty
    have hL_dim' : Module.finrank F L.submodule = k := by omega
    have hquot_dim : Module.finrank F (V ⧸ L.submodule) = N + 1 - k := by
      have := Submodule.finrank_quotient_add_finrank L.submodule
      omega
    have hquot_pos : 0 < Module.finrank F (V ⧸ L.submodule) := by omega
    have : Nontrivial (V ⧸ L.submodule) := Module.nontrivial_of_finrank_pos hquot_pos
    have hsurj : Function.Surjective (fun x : S ↦ linearProjection L.submodule.mkQ x.val) :=
      surjective_linearProjection_of_forall_inter_nonempty hL_disj (by
        intro M hM
        exact hkP M (by omega))
    have hle_card : Nat.card (ℙ F (V ⧸ L.submodule)) ≤ Nat.card S :=
      Nat.card_le_card_of_surjective _ hsurj
    rw [card_eq_pow_finrank_sub_one_div, hquot_dim] at hle_card
    have hlt_div :
        (Nat.card F ^ (N + 1 - k) - 1) / (Nat.card F - 1) <
          (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1) :=
      lt_of_le_of_lt hle_card hS
    have hdim_lt : N + 1 - k < n + 1 := by
      by_contra hge
      have hpow : Nat.card F ^ (n + 1) ≤ Nat.card F ^ (N + 1 - k) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1) ≤
          (Nat.card F ^ (N + 1 - k) - 1) / (Nat.card F - 1) :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1)
      omega
    have hsub_le : N + 1 - n ≤ Module.finrank F L.submodule := by omega
    obtain ⟨U, hUL, hU_dim⟩ := Submodule.exists_le_and_finrank_eq L.submodule hsub_le
    refine ⟨U.projectivization, by rw [Subspace.submodule.apply_symm_apply, hU_dim], ?_⟩
    have hU_sub : (U.projectivization : Set (ℙ F V)) ⊆ (L : Set (ℙ F V)) := by
      have hle : U.projectivization ≤ L := by
        rw [← Subspace.submodule.symm_apply_apply L]
        exact Submodule.projectivization.monotone hUL
      exact hle
    exact hL_disj.mono_left hU_sub

/-- Spelling of `exists_subspace_disjoint_of_card_lt` in terms of `Set.ncard`. -/
theorem exists_subspace_disjoint_of_ncard_lt [Finite F] {N n : ℕ}
    (hV : Module.finrank F V = N + 1) (hn : n ≤ N) {S : Set (ℙ F V)}
    (hS : S.ncard < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)) :
    ∃ L : Subspace F V,
      Module.finrank F L.submodule = N + 1 - n ∧ Disjoint (L : Set (ℙ F V)) S :=
  exists_subspace_disjoint_of_card_lt hV hn (by rwa [Nat.card_coe_set_eq])

end SubspaceAvoidance

/-! ### Linear-Algebraic, Quotient, and Prime-Field Corollaries -/

section Corollaries

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Linear-submodule avoidance**: under the hypotheses of `exists_subspace_disjoint_of_card_lt`,
there exists a linear subspace `U : Submodule F V` of dimension `N + 1 - n` containing no nonzero
representative of any point of `S`. -/
theorem exists_submodule_disjoint_of_card_lt [Finite F] {N n : ℕ}
    (hV : Module.finrank F V = N + 1) (hn : n ≤ N) {S : Set (ℙ F V)}
    (hS : Nat.card S < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)) :
    ∃ U : Submodule F V, Module.finrank F U = N + 1 - n ∧
      ∀ v (hv : v ≠ 0), mk F v hv ∈ S → v ∉ U := by
  obtain ⟨L, hL_dim, hdisj⟩ := exists_subspace_disjoint_of_card_lt hV hn hS
  refine ⟨L.submodule, hL_dim, fun v hv hvS hvL ↦ ?_⟩
  exact Set.disjoint_left.mp hdisj ((Subspace.mem_submodule_iff L hv).mp hvL) hvS

/-- **Surjective linear map avoiding a small projective set**: over a finite field `F`, if
`Module.finrank F V = N + 1`, `Module.finrank F W = n` with `n ≤ N` (and `[FiniteDimensional F W]`
so that `n = 0` forces `W` to be trivial rather than infinite-dimensional), and
`Nat.card S < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)`, then there exists a surjective
linear map `f : V →ₗ[F] W` that vanishes on no representative of any point of `S`. -/
theorem exists_surjective_linearMap_ker_disjoint_of_card_lt [Finite F] [FiniteDimensional F W]
    {N n : ℕ} (hV : Module.finrank F V = N + 1) (hW : Module.finrank F W = n) (hn : n ≤ N)
    {S : Set (ℙ F V)} (hS : Nat.card S < (Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)) :
    ∃ f : V →ₗ[F] W, Function.Surjective f ∧
      ∀ v (hv : v ≠ 0), mk F v hv ∈ S → f v ≠ 0 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  obtain ⟨U, hU_dim, hU_avoid⟩ := exists_submodule_disjoint_of_card_lt hV hn hS
  have hquot_dim : Module.finrank F (V ⧸ U) = Module.finrank F W := by
    have := Submodule.finrank_quotient_add_finrank U
    omega
  let e : (V ⧸ U) ≃ₗ[F] W := LinearEquiv.ofFinrankEq (V ⧸ U) W hquot_dim
  refine ⟨e.toLinearMap.comp U.mkQ, e.surjective.comp (Submodule.mkQ_surjective U),
    fun v hv hvS hfv ↦ hU_avoid v hv hvS ?_⟩
  have hmkQ : U.mkQ v = 0 := e.injective (hfv.trans (map_zero e).symm)
  exact (Submodule.Quotient.mk_eq_zero U).mp hmkQ

end Corollaries

section PrimeField

variable {p : ℕ} [Fact p.Prime] {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- Prime-field specialization of projective subspace avoidance over `ZMod p` (`[Fact p.Prime]`):
if `Module.finrank (ZMod p) V = N + 1`, `n ≤ N`, and `Nat.card S < (p ^ (n + 1) - 1) / (p - 1)`,
then there exists `L : Subspace (ZMod p) V` of `finrank` `N + 1 - n` disjoint from `S`. -/
theorem exists_subspace_disjoint_of_card_lt_zmod {N n : ℕ}
    (hV : Module.finrank (ZMod p) V = N + 1) (hn : n ≤ N) {S : Set (ℙ (ZMod p) V)}
    (hS : Nat.card S < (p ^ (n + 1) - 1) / (p - 1)) :
    ∃ L : Subspace (ZMod p) V,
      Module.finrank (ZMod p) L.submodule = N + 1 - n ∧
      Disjoint (L : Set (ℙ (ZMod p) V)) S := by
  refine exists_subspace_disjoint_of_card_lt hV hn ?_
  simpa only [Nat.card_zmod] using hS

/-- Prime-field specialization of `exists_surjective_linearMap_ker_disjoint_of_card_lt` over
`ZMod p` (`[Fact p.Prime]`). -/
theorem exists_surjective_linearMap_ker_disjoint_of_card_lt_zmod [FiniteDimensional (ZMod p) W]
    {N n : ℕ} (hV : Module.finrank (ZMod p) V = N + 1)
    (hW : Module.finrank (ZMod p) W = n) (hn : n ≤ N) {S : Set (ℙ (ZMod p) V)}
    (hS : Nat.card S < (p ^ (n + 1) - 1) / (p - 1)) :
    ∃ f : V →ₗ[ZMod p] W, Function.Surjective f ∧
      ∀ v (hv : v ≠ 0), mk (ZMod p) v hv ∈ S → f v ≠ 0 := by
  refine exists_surjective_linearMap_ker_disjoint_of_card_lt hV hW hn ?_
  simpa only [Nat.card_zmod] using hS

end PrimeField

/-! ### Sharpness and Concrete Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness of projective subspace avoidance**: in an `(N + 1)`-dimensional vector space `V`
over any division ring `K`, if `M : Subspace K V` is an `n`-dimensional projective subspace
(`Module.finrank K M.submodule = n + 1` with `n ≤ N`; over a finite field `F`, `M` has exact point
cardinality `(Nat.card F ^ (n + 1) - 1) / (Nat.card F - 1)`), then *no* `n`-codimensional
projective subspace `L : Subspace K V` (`Module.finrank K L.submodule = N + 1 - n`) is disjoint
from `M`. -/
theorem not_exists_subspace_disjoint_of_subspace_finrank
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {N n : ℕ} (hV : Module.finrank K V = N + 1) (hn : n ≤ N)
    {M : Subspace K V} (hM : Module.finrank K M.submodule = n + 1) :
    ¬ ∃ L : Subspace K V,
      Module.finrank K L.submodule = N + 1 - n ∧
      Disjoint (L : Set (ℙ K V)) (M : Set (ℙ K V)) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  rintro ⟨L, hL, hdisj⟩
  have hinter : ((L : Set (ℙ K V)) ∩ M).Nonempty :=
    Subspace.nonempty_inter_of_finrank_lt_add (by omega)
  obtain ⟨p, hpL, hpM⟩ := hinter
  exact Set.disjoint_left.mp hdisj hpL hpM

private lemma stdBasis_zmod3_ne_zero (i : Fin 3) :
    (Pi.single i (1 : ZMod 3) : Fin 3 → ZMod 3) ≠ 0 := by
  intro h
  have hi := congr_fun h i
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hi

/-- Concrete `[Nontrivial]` non-vacuity witness over `ZMod 3` (`N = 2`, `n = 1`): in the
projective plane `ℙ (ZMod 3) (Fin 3 → ZMod 3)`, there exists a `3`-element set `S` of distinct
points (`Nat.card S = 3 < (Nat.card (ZMod 3) ^ 2 - 1) / (Nat.card (ZMod 3) - 1) = 4`) together
with a projective line `L : Subspace (ZMod 3) (Fin 3 → ZMod 3)` (`finrank = 2`) disjoint from
`S`. -/
theorem exists_subspace_disjoint_fin_three_zmod_three :
    ∃ (S : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)))
      (L : Subspace (ZMod 3) (Fin 3 → ZMod 3)),
      Nat.card S = 3 ∧
      Nat.card S < (Nat.card (ZMod 3) ^ (1 + 1) - 1) / (Nat.card (ZMod 3) - 1) ∧
      Module.finrank (ZMod 3) L.submodule = 2 ∧
      Disjoint (L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) S := by
  let p : Fin 3 → ℙ (ZMod 3) (Fin 3 → ZMod 3) :=
    fun i ↦ mk (ZMod 3) (Pi.single i 1) (stdBasis_zmod3_ne_zero i)
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 3) _ _ (stdBasis_zmod3_ne_zero i)
      (stdBasis_zmod3_ne_zero j)).mp hij
    have hi := congr_fun hc i
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, Pi.single_eq_same,
      zero_ne_one] at hi
  let S : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) := Set.range p
  have hcardS : Nat.card S = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hp_inj, Nat.card_fin]
  have hlt : Nat.card S < (Nat.card (ZMod 3) ^ (1 + 1) - 1) / (Nat.card (ZMod 3) - 1) := by
    rw [hcardS, Nat.card_zmod]
    decide
  have hfin : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 2 + 1 := by
    rw [Module.finrank_fin_fun]
  obtain ⟨L, hL_dim, hdisj⟩ := exists_subspace_disjoint_of_card_lt hfin (by decide : 1 ≤ 2) hlt
  exact ⟨S, L, hcardS, hlt, hL_dim, hdisj⟩

/-- Concrete `[Nontrivial]` sharpness witness over `ZMod 3` (`N = 2`, `n = 1`): there exists a
projective line `M : Subspace (ZMod 3) (Fin 3 → ZMod 3)` (`finrank = 2`) of exact cardinality
`Nat.card (M : Set _) = 4 = (3 ^ 2 - 1) / (3 - 1)` that intersects every projective line `L`
(`finrank = 2`). -/
theorem not_exists_subspace_disjoint_line_fin_three_zmod_three :
    ∃ M : Subspace (ZMod 3) (Fin 3 → ZMod 3),
      Module.finrank (ZMod 3) M.submodule = 2 ∧
      Nat.card (M : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) = 4 ∧
      ¬ ∃ L : Subspace (ZMod 3) (Fin 3 → ZMod 3),
        Module.finrank (ZMod 3) L.submodule = 2 ∧
        Disjoint (L : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)))
          (M : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) := by
  let p₀ : ℙ (ZMod 3) (Fin 3 → ZMod 3) :=
    mk (ZMod 3) (Pi.single 0 1) (stdBasis_zmod3_ne_zero 0)
  let p₁ : ℙ (ZMod 3) (Fin 3 → ZMod 3) :=
    mk (ZMod 3) (Pi.single 1 1) (stdBasis_zmod3_ne_zero 1)
  have hp01 : p₀ ≠ p₁ := by
    intro heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 3) _ _ (stdBasis_zmod3_ne_zero 0)
      (stdBasis_zmod3_ne_zero 1)).mp heq
    have h0 := congr_fun hc 0
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [Pi.smul_apply, Pi.single_eq_of_ne h01, smul_zero, Pi.single_eq_same,
      zero_ne_one] at h0
  have hM_dim : Module.finrank (ZMod 3) (joinLine p₀ p₁).submodule = 1 + 1 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hp01
  have hfin : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 2 + 1 := by
    rw [Module.finrank_fin_fun]
  refine ⟨joinLine p₀ p₁, hM_dim, ?_,
    not_exists_subspace_disjoint_of_subspace_finrank hfin (by decide : 1 ≤ 2) hM_dim⟩
  rw [Subspace.card_eq_pow_finrank_sub_one_div, hM_dim, Nat.card_zmod]
  decide

end SharpnessAndWitnesses

end Projectivization
