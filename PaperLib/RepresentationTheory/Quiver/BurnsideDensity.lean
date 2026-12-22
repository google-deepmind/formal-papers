module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import PaperLib.RepresentationTheory.Quiver.Quotient
public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule

import Mathlib.Data.Finsupp.Ext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Burnside Density, Schur Dimension Criterion, and Base Cases for Quiver Representations

This module connects simple quiver representations over a field `k` to module simplicity and
Burnside-type surjectivity of the path-algebra action `TauCeti.QuiverRep.toEnd`, proves a
dimension-counting Schur splitting criterion, and constructs Burnside-surjective representations in
the rank-one and multiple-loop one-vertex base cases.

## Main declarations

* `Module.lsmul_surjective_of_finrank_sq_lt_two_mul_finrank`: for a simple left `A`-module `V` of
  finite `k`-dimension, if `(Module.finrank k V) ^ 2 < 2 * Module.finrank k
  (Algebra.lsmul k k V).range`, then `Algebra.lsmul k k V` is surjective onto `Module.End k V`.
* `TauCeti.QuiverRep.simple_of_forall_subrep_eq_bot_or_eq_top`: a nonzero quiver representation
  whose only subrepresentations are `⊥` and `⊤` is simple in `TauCeti.QuiverRep k Q`.
* `TauCeti.QuiverRep.simple_of_toEnd_surjective`: surjectivity of `TauCeti.QuiverRep.toEnd k Q M`
  on a nonzero representation `M` implies `CategoryTheory.Simple M`.
* `TauCeti.QuiverRep.isSimpleModule_toEnd_range_of_simple`: a simple quiver representation `M`
  makes `DirectSum Q (vertexSpace k Q M)` a simple module over
  `(TauCeti.QuiverRep.toEnd k Q M).range`.
* `TauCeti.RepSpace.IsPosBurnsideSurjective`, `TauCeti.RepSpace.isPosBurnsideSurjective_iff`,
  `TauCeti.RepSpace.IsPosBurnsideSurjective.toEnd_surjective`,
  `TauCeti.RepSpace.IsPosBurnsideSurjective.simple`,
  `TauCeti.RepSpace.isPosBurnsideSurjective_of_toEnd_surjective`: positive-length path Burnside
  surjectivity and its equivalence with `Function.Surjective (toEnd k Q x.toQuiverRep)` when `x`
  is nonvanishing on arrows.
* `TauCeti.RepSpace.extendByZeroFullSubquiver`: extension by zero of a representation from a full
  subquiver `Quiver.FullSubquiver S` to `Q`, preserving simplicity and dimension vector.
* `Quiver.exists_posBurnside_of_dim_eq_one`, `Quiver.exists_posBurnside_of_subsingleton`:
  Burnside-surjective constructions in the rank-one strongly connected case and the one-vertex
  multi-loop case.

## Source correspondence

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, Theorem 1 (base cases and Burnside-surjectivity setup).

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits

/-! ### 1. Schur Dimension-Counting Burnside Criterion -/

namespace Module

section SchurDimCriterion

/-- For any simple `A`-module `V` over a field `k` with `FiniteDimensional k V`, if the image of
`A` in `Module.End k V` has `k`-dimension strictly greater than `(dim_k V)^2 / 2`, then
`Algebra.lsmul k k V : A →ₐ[k] Module.End k V` is surjective. -/
theorem lsmul_surjective_of_finrank_sq_lt_two_mul_finrank {k A V : Type*}
    [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [FiniteDimensional k V] [IsSimpleModule A V]
    (hdim : Module.finrank k V ^ 2 <
      2 * Module.finrank k (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).range) :
    Function.Surjective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) := by
  classical
  let D := Module.End A V
  have hunit : ∀ f : D, IsUnit f ∨ f = 0 := fun f ↦ by
    by_cases hf : f = 0
    · exact Or.inr hf
    · left
      rw [Module.End.isUnit_iff]
      have hker : LinearMap.ker f = ⊥ := by
        rcases eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
        · exact hk
        · exfalso; apply hf; ext v
          have hv : v ∈ LinearMap.ker f := hk ▸ Submodule.mem_top
          exact LinearMap.mem_ker.mp hv
      have hrange : LinearMap.range f = ⊤ := by
        rcases eq_bot_or_eq_top (LinearMap.range f) with hr | hr
        · exfalso; apply hf; ext v
          have hv : f v ∈ (⊥ : Submodule A V) := hr ▸ LinearMap.mem_range_self f v
          exact (Submodule.mem_bot A).mp hv
        · exact hr
      exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  have hex_v : ∃ v : V, v ≠ 0 := by
    by_contra hno
    push Not at hno
    exact bot_ne_top (Submodule.ext fun v ↦
      ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ (Submodule.mem_bot A).mpr (hno v)⟩)
  obtain ⟨v₀, hv₀⟩ := hex_v
  have : Nontrivial V := ⟨⟨v₀, 0, hv₀⟩⟩
  have : Nontrivial D := ⟨⟨1, 0, fun h10 ↦ hv₀ (congrArg (fun f : D ↦ f v₀) h10)⟩⟩
  let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero hunit
  let : SMulCommClass D k V := ⟨fun f c v ↦ by
    change f (c • v) = c • f v
    rw [← algebraMap_smul A c v, ← algebraMap_smul A c (f v)]
    exact f.map_smul _ v⟩
  let S := (Algebra.lsmul k k V : A →ₐ[k] Module.End k V).range
  let toEndD : S →ₗ[k] Module.End D V :=
    { toFun := fun s ↦
        { toFun := fun v ↦ s.val v
          map_add' := fun u v ↦ s.val.map_add u v
          map_smul' := fun d v ↦ by
            obtain ⟨a, ha⟩ := s.property
            have ha' : ∀ w : V, s.val w = a • w := fun w ↦ by
              rw [← ha]; rfl
            change s.val (d v) = d (s.val v)
            rw [ha', ha']
            exact (d.map_smul a v).symm }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoEndD_inj : Function.Injective toEndD := fun s₁ s₂ h ↦ Subtype.ext <| LinearMap.ext
    fun v ↦ LinearMap.congr_fun h v
  let b := Module.Free.chooseBasis D V
  let ι := Module.Free.ChooseBasisIndex D V
  have hfin_D_V : Module.Finite k D ∧ Module.Finite D V := by
    let toEndK : D →ₗ[k] Module.End k V :=
      { toFun := fun f ↦ f.restrictScalars k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfinD : Module.Finite k D := Module.Finite.of_injective toEndK fun f g h ↦
      LinearMap.ext fun v ↦ LinearMap.congr_fun h v
    have hVfin : Module.Finite D V := Module.Finite.of_restrictScalars_finite k D V
    exact ⟨hfinD, hVfin⟩
  have : Module.Finite k D := hfin_D_V.1
  have : Module.Finite D V := hfin_D_V.2
  have : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hconstr : (ι → V) ≃ₗ[k] Module.End D V := b.constr k
  have hfin_endD : Module.finrank k (Module.End D V) = Fintype.card ι * Module.finrank k V := by
    rw [← hconstr.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hS_le : Module.finrank k S ≤ Module.finrank k (Module.End D V) :=
    LinearMap.finrank_le_finrank_of_injective htoEndD_inj
  have hmul_eq : Module.finrank k D * Module.finrank D V = Module.finrank k V :=
    Module.finrank_mul_finrank k D V
  have hcard_ι : Fintype.card ι = Module.finrank D V :=
    (Module.finrank_eq_card_basis b).symm
  have hprod : Module.finrank k D * Module.finrank k S ≤ Module.finrank k V ^ 2 := by
    calc
      Module.finrank k D * Module.finrank k S
          ≤ Module.finrank k D * Module.finrank k (Module.End D V) :=
            Nat.mul_le_mul_left _ hS_le
      _ = Module.finrank k D * (Module.finrank D V * Module.finrank k V) := by
            rw [hfin_endD, hcard_ι]
      _ = (Module.finrank k D * Module.finrank D V) * Module.finrank k V := by ring
      _ = Module.finrank k V ^ 2 := by rw [hmul_eq, sq]
  have hD_pos : 0 < Module.finrank k D := Module.finrank_pos
  have hD_lt2 : Module.finrank k D < 2 := by
    by_contra! hge2
    have hle1 : 2 * Module.finrank k S ≤ Module.finrank k D * Module.finrank k S :=
      Nat.mul_le_mul_right _ hge2
    linarith
  have hD_eq1 : Module.finrank k D = 1 := by omega
  have hsplit : Module.IsSchurSplit k A V :=
    (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one).mpr ⟨‹_›, hD_eq1⟩
  exact hsplit.lsmul_surjective

end SchurDimCriterion

end Module

/-! ### 2. Simple Quiver Representations, `toEnd`, and `IsPosBurnsideSurjective` -/

namespace TauCeti.QuiverRep

section SimplicityCriteria

universe u v w t

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- A nonzero quiver representation `M` whose only subrepresentations are `⊥` and `⊤` is simple
in `TauCeti.QuiverRep k Q`. -/
theorem simple_of_forall_subrep_eq_bot_or_eq_top {M : QuiverRep.{u, v, w, t} k Q}
    (hne : ¬ IsZero M) (hsub : ∀ N : QuiverSubrep M, N = ⊥ ∨ N = ⊤) : Simple M := by
  refine Simple.mk fun {Y} f _ ↦ ⟨fun _ hf0 ↦ ?_, fun hf0 ↦ ?_⟩
  · exfalso
    have hid : (𝟙 M : M ⟶ M) = 0 :=
      calc
        (𝟙 M : M ⟶ M) = inv f ≫ f := (IsIso.inv_hom_id f).symm
        _ = inv f ≫ 0 := congrArg (inv f ≫ ·) hf0
        _ = 0 := Limits.comp_zero
    exact hne ((Limits.IsZero.iff_id_eq_zero M).mpr hid)
  · rcases hsub (imSubrep f) with hbot | htop
    · exfalso
      apply hf0
      refine NatTrans.ext (funext fun a ↦ ?_)
      change Q at a
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hmem : (f.app a).hom x ∈ (imSubrep f).toSubmodule a := by
        rw [toSubmodule_imSubrep]
        exact LinearMap.mem_range_self _ x
      rw [hbot, QuiverSubrep.toSubmodule_bot] at hmem
      exact (Submodule.mem_bot k).mp hmem
    · have hker : kerSubrep f = ⊥ := (mono_iff_kerSubrep_eq_bot f).mp inferInstance
      refine isIso_of_bijective f fun a ↦ ⟨?_, ?_⟩
      · rw [Paths.of_obj, ← LinearMap.ker_eq_bot, ← toSubmodule_kerSubrep, hker,
          QuiverSubrep.toSubmodule_bot]
      · rw [Paths.of_obj, ← LinearMap.range_eq_top, ← toSubmodule_imSubrep, htop,
          QuiverSubrep.toSubmodule_top]

/-- Helper: if the `k`-span of all path operators `pathEnd k Q M` fills
`Module.End k (DirectSum Q (vertexSpace k Q M))`, then nonzero `M` is simple. -/
private theorem simple_of_span_pathEnd_eq_top [DecidableEq Q] {M : QuiverRep.{u, v, w, t} k Q}
    (hne : ¬ IsZero M)
    (hspan : (Submodule.span k (Set.range (pathEnd k Q M)) :
      Submodule k (Module.End k (DirectSum Q (vertexSpace k Q M)))) = ⊤) :
    Simple M := by
  classical
  refine simple_of_forall_subrep_eq_bot_or_eq_top hne fun N ↦ ?_
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ a : Q, ∃ x : vertexSpace k Q M a, x ≠ 0 ∧ x ∈ N.toSubmodule a := by
      by_contra hno
      push Not at hno
      apply hbot
      refine QuiverSubrep.ext fun a ↦ eq_bot_iff.mpr fun x hx ↦ ?_
      by_contra hx0
      exact hno a x hx0 hx
    obtain ⟨a, x, hx0, hxN⟩ := hex
    let W : Submodule k (DirectSum Q (vertexSpace k Q M)) :=
      { carrier := {z | ∀ v : Q, DirectSum.component k Q (vertexSpace k Q M) v z ∈ N.toSubmodule v}
        add_mem' := fun hu hv v ↦ by
          rw [map_add]
          exact (N.toSubmodule v).add_mem (hu v) (hv v)
        zero_mem' := fun v ↦ by
          rw [map_zero]
          exact (N.toSubmodule v).zero_mem
        smul_mem' := fun c z hz v ↦ by
          rw [map_smul]
          exact (N.toSubmodule v).smul_mem c (hz v) }
    have hpathEnd_W : ∀ (p : TauCeti.Quiver.TotalPath Q) (z : DirectSum Q (vertexSpace k Q M)),
        z ∈ W → pathEnd k Q M p z ∈ W := by
      rintro ⟨u, w, p⟩ z hz v
      rw [pathEnd_mk_apply]
      by_cases hwv : w = v
      · subst hwv
        rw [DirectSum.component.lof_self]
        exact N.map_mem p (hz u)
      · rw [DirectSum.component.of, dite_eq_right hwv]
        exact (N.toSubmodule v).zero_mem
    have hEnd_W : ∀ (T : Module.End k (DirectSum Q (vertexSpace k Q M)))
        (z : DirectSum Q (vertexSpace k Q M)), z ∈ W → T z ∈ W := by
      intro T z hz
      have hT : T ∈ Submodule.span k (Set.range (pathEnd k Q M)) := by rw [hspan]; trivial
      induction hT using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨p, rfl⟩ := hmem
        exact hpathEnd_W p z hz
      | zero => exact W.zero_mem
      | add T₁ T₂ _ _ h₁ h₂ => exact W.add_mem h₁ h₂
      | smul c T₁ _ h₁ => exact W.smul_mem c h₁
    have hlof_x : DirectSum.lof k Q (vertexSpace k Q M) a x ∈ W := fun v ↦ by
      by_cases hav : a = v
      · subst hav
        rw [DirectSum.component.lof_self]
        exact hxN
      · rw [DirectSum.component.of, dite_eq_right hav]
        exact (N.toSubmodule v).zero_mem
    refine QuiverSubrep.ext fun b ↦ eq_top_iff.mpr fun y _ ↦ ?_
    let y' : vertexSpace k Q M b := y
    have hspan_le : ∃ T : Module.End k (DirectSum Q (vertexSpace k Q M)),
        T (DirectSum.lof k Q (vertexSpace k Q M) a x) =
          DirectSum.lof k Q (vertexSpace k Q M) b y' := by
      let bV := Module.Free.chooseBasis k (vertexSpace k Q M a)
      have hcoord : ∃ j, bV.repr x j ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hx0
        exact bV.repr.injective (Finsupp.ext fun j ↦ by simp [hno j])
      obtain ⟨j, hj⟩ := hcoord
      let φ : vertexSpace k Q M a →ₗ[k] k := (bV.repr x j)⁻¹ • bV.coord j
      have hφ : φ x = 1 := by simp [φ, Module.Basis.coord_apply, inv_mul_cancel₀ hj]
      refine ⟨(DirectSum.lof k Q (vertexSpace k Q M) b ∘ₗ
          LinearMap.toSpanSingleton k (vertexSpace k Q M b) y') ∘ₗ
        φ ∘ₗ DirectSum.component k Q (vertexSpace k Q M) a, ?_⟩
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [DirectSum.component.lof_self, hφ, LinearMap.toSpanSingleton_apply, one_smul]
    obtain ⟨T, hT⟩ := hspan_le
    have hmemW : DirectSum.lof k Q (vertexSpace k Q M) b y' ∈ W := by
      rw [← hT]
      exact hEnd_W T _ hlof_x
    have hcomp := hmemW b
    rwa [DirectSum.component.lof_self] at hcomp

/-- Surjectivity of `TauCeti.QuiverRep.toEnd k Q M` on a nonzero quiver representation `M` implies
that `M` is simple. -/
theorem simple_of_toEnd_surjective [Finite Q] [DecidableEq Q] {M : QuiverRep.{u, v, w, t} k Q}
    (hne : ¬ IsZero M) (hsurj : Function.Surjective (toEnd k Q M)) : Simple M := by
  have hmem : ∀ g : TauCeti.pathAlgebra k Q,
      toEnd k Q M g ∈ (Submodule.span k (Set.range (pathEnd k Q M)) :
        Submodule k (Module.End k (DirectSum Q (vertexSpace k Q M)))) := by
    intro g
    induction g using TauCeti.PathAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single p c =>
      rw [toEnd_single]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p, rfl⟩)
  refine simple_of_span_pathEnd_eq_top hne (eq_top_iff.mpr fun T _ ↦ ?_)
  obtain ⟨g, rfl⟩ := hsurj T
  exact hmem g

/-- If `M` is a simple quiver representation, then `DirectSum Q (vertexSpace k Q M)` is a simple
module over the image subalgebra `(TauCeti.QuiverRep.toEnd k Q M).range`. -/
theorem isSimpleModule_toEnd_range_of_simple [Finite Q] [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) [Simple M] :
    IsSimpleModule (toEnd k Q M).range (DirectSum Q (vertexSpace k Q M)) := by
  classical
  have hne : ¬ IsZero M := Simple.not_isZero M
  have hnt_V : Nontrivial (DirectSum Q (vertexSpace k Q M)) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    refine (Limits.IsZero.iff_id_eq_zero M).mpr (NatTrans.ext (funext fun a ↦ ?_))
    change Q at a
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    let x' : vertexSpace k Q M a := x
    have h0 : DirectSum.lof k Q (vertexSpace k Q M) a x' = 0 := Subsingleton.elim _ _
    have h1 := congrArg (DirectSum.component k Q (vertexSpace k Q M) a) h0
    rw [DirectSum.component.lof_self, map_zero] at h1
    exact h1
  have hsub_nt : Nontrivial
      (Submodule (toEnd k Q M).range (DirectSum Q (vertexSpace k Q M))) :=
    ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  refine @IsSimpleModule.mk _ _ _ _ _ (@IsSimpleOrder.mk _ _ _ hsub_nt fun W ↦ ?_)
  let Wk : Submodule k (DirectSum Q (vertexSpace k Q M)) :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun c z hz ↦ by
        have hc : algebraMap k (Module.End k (DirectSum Q (vertexSpace k Q M))) c ∈
            (toEnd k Q M).range := ⟨algebraMap k (TauCeti.pathAlgebra k Q) c, by simp⟩
        have hsmul := W.smul_mem ⟨_, hc⟩ hz
        change (algebraMap k (Module.End k _) c) z ∈ W at hsmul
        simpa [Algebra.algebraMap_eq_smul_one] using hsmul }
  let N : QuiverSubrep M :=
    { toSubmodule a := Wk.comap (DirectSum.lof k Q (vertexSpace k Q M) a)
      map_mem {a b} p {x} hx := by
        have hp : toEnd k Q M (TauCeti.PathAlgebra.ofPath ⟨a, b, p⟩) ∈ (toEnd k Q M).range :=
          ⟨_, rfl⟩
        let x' : vertexSpace k Q M a := x
        have hsmul := W.smul_mem ⟨toEnd k Q M (TauCeti.PathAlgebra.ofPath ⟨a, b, p⟩), hp⟩ hx
        have hact : (⟨toEnd k Q M (TauCeti.PathAlgebra.ofPath ⟨a, b, p⟩), hp⟩ :
            (toEnd k Q M).range) • DirectSum.lof k Q (vertexSpace k Q M) a x' =
            DirectSum.lof k Q (vertexSpace k Q M) b (mapₗ k Q M p x') := by
          change toEnd k Q M (TauCeti.PathAlgebra.ofPath ⟨a, b, p⟩)
            (DirectSum.lof k Q (vertexSpace k Q M) a x') = _
          rw [toEnd_ofPath, pathEnd_mk_apply, DirectSum.component.lof_self]
        change DirectSum.lof k Q (vertexSpace k Q M) b (mapₗ k Q M p x') ∈ W
        rwa [← hact] }
  have hW_mem_iff : ∀ z : DirectSum Q (vertexSpace k Q M),
      z ∈ W ↔ ∀ a : Q, DirectSum.component k Q (vertexSpace k Q M) a z ∈ N.toSubmodule a := by
    intro z
    refine ⟨fun hz a ↦ ?_, fun hz ↦ ?_⟩
    · have ha : toEnd k Q M (TauCeti.PathAlgebra.vertexIdempotent k a) ∈ (toEnd k Q M).range :=
        ⟨_, rfl⟩
      have hsmul := W.smul_mem ⟨toEnd k Q M (TauCeti.PathAlgebra.vertexIdempotent k a), ha⟩ hz
      have hact : (⟨toEnd k Q M (TauCeti.PathAlgebra.vertexIdempotent k a), ha⟩ :
          (toEnd k Q M).range) • z =
          DirectSum.lof k Q (vertexSpace k Q M) a
            (DirectSum.component k Q (vertexSpace k Q M) a z) := by
        change toEnd k Q M (TauCeti.PathAlgebra.vertexIdempotent k a) z = _
        rw [toEnd_vertexIdempotent, pathEnd_mk_apply, mapₗ_nil, LinearMap.id_apply]
      change DirectSum.lof k Q (vertexSpace k Q M) a
        (DirectSum.component k Q (vertexSpace k Q M) a z) ∈ W
      rwa [← hact]
    · rw [← DirectSum.sum_support_of z]
      refine W.sum_mem fun a _ ↦ ?_
      change DirectSum.lof k Q (vertexSpace k Q M) a
        (DirectSum.component k Q (vertexSpace k Q M) a z) ∈ Wk
      exact hz a
  rcases N.eq_bot_or_eq_top with hNbot | hNtop
  · left
    refine eq_bot_iff.mpr fun z hz ↦ ?_
    rw [← DirectSum.sum_support_of z]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hcomp := (hW_mem_iff z).mp hz a
    rw [hNbot, QuiverSubrep.toSubmodule_bot] at hcomp
    have hcomp0 : DirectSum.component k Q (vertexSpace k Q M) a z = 0 :=
      (Submodule.mem_bot k).mp hcomp
    change DirectSum.lof k Q (vertexSpace k Q M) a
      (DirectSum.component k Q (vertexSpace k Q M) a z) = 0
    rw [hcomp0, map_zero]
  · right
    refine eq_top_iff.mpr fun z _ ↦ (hW_mem_iff z).mpr fun a ↦ ?_
    rw [hNtop, QuiverSubrep.toSubmodule_top]
    trivial

end SimplicityCriteria

end TauCeti.QuiverRep

/-! ### 3. Positive-Length Burnside Surjectivity and Full-Subquiver Extension -/

namespace TauCeti.RepSpace

universe u v w t

/-- A representation `x : RepSpace k Q V` is *positively Burnside-surjective* if the `k`-linear
span of the path operators `pathEnd k Q x.toQuiverRep ⟨a, b, p⟩` over all positive-length paths
`0 < p.length` equals all of `Module.End k (DirectSum Q V)`. -/
def IsPosBurnsideSurjective {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : RepSpace k Q V) : Prop :=
  let _ := Classical.decEq Q
  (Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
    Submodule k (Module.End k (DirectSum Q V))) = ⊤

section PosBurnside

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
  {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]

/-- Characterization of `TauCeti.RepSpace.IsPosBurnsideSurjective`. -/
theorem isPosBurnsideSurjective_iff [DecidableEq Q] (x : RepSpace k Q V) :
    x.IsPosBurnsideSurjective ↔
      (Submodule.span k
        (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
          TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
        Submodule k (Module.End k (DirectSum Q V))) = ⊤ := by
  rw [IsPosBurnsideSurjective]
  have hdec : Classical.decEq Q = ‹DecidableEq Q› := Subsingleton.elim _ _
  rw [hdec]

/-- Every positively Burnside-surjective representation has surjective path-algebra action
`TauCeti.QuiverRep.toEnd k Q x.toQuiverRep`. -/
theorem IsPosBurnsideSurjective.toEnd_surjective [Finite Q] [DecidableEq Q] {x : RepSpace k Q V}
    (hx : x.IsPosBurnsideSurjective) :
    Function.Surjective (TauCeti.QuiverRep.toEnd k Q x.toQuiverRep) := by
  intro T
  rw [isPosBurnsideSurjective_iff] at hx
  have hT : T ∈ (Submodule.span k
      (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
      Submodule k (Module.End k (DirectSum Q V))) := by
    rw [hx]; trivial
  induction hT using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨⟨a, b, q, _⟩, rfl⟩ := hmem
    exact ⟨TauCeti.PathAlgebra.ofPath ⟨a, b, q⟩,
      TauCeti.QuiverRep.toEnd_ofPath k Q x.toQuiverRep ⟨a, b, q⟩⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨g₁, rfl⟩ := h₁
    obtain ⟨g₂, rfl⟩ := h₂
    exact ⟨g₁ + g₂, map_add _ _ _⟩
  | smul c _ _ h =>
    obtain ⟨g, rfl⟩ := h
    exact ⟨c • g, map_smul _ _ _⟩

/-- Every positively Burnside-surjective representation on a nontrivial space is simple in
`TauCeti.QuiverRep k Q`. -/
theorem IsPosBurnsideSurjective.simple {x : RepSpace k Q V}
    (hne : ∃ a : Q, Nontrivial (V a)) (hx : x.IsPosBurnsideSurjective) :
    Simple x.toQuiverRep := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hnotzero : ¬ IsZero x.toQuiverRep := fun h0 ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V a)
    have hsub : Subsingleton (V a) :=
      ModuleCat.isZero_iff_subsingleton.mp (h0.obj ((Paths.of Q).obj a))
    exact hv (Subsingleton.elim v 0)
  rw [isPosBurnsideSurjective_iff] at hx
  refine TauCeti.QuiverRep.simple_of_span_pathEnd_eq_top hnotzero (eq_top_iff.mpr ?_)
  have hx' : (Submodule.span k
      (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
      Submodule k (Module.End k (DirectSum Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep)))) =
      ⊤ := hx
  rw [← hx', Submodule.span_le]
  rintro T ⟨⟨u, w, q, _⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨u, w, q⟩, rfl⟩

/-- Conversely, when `Q` is finite, `DirectSum Q V` is finite-dimensional, and `x` acts nonzeroly
on at least one arrow, surjectivity of `toEnd k Q x.toQuiverRep` implies `x.IsPosBurnsideSurjective`
(since the positive-length path span forms a nonzero two-sided ideal of the simple ring
`Module.End k (DirectSum Q V)`). -/
theorem isPosBurnsideSurjective_of_toEnd_surjective [Finite Q] [DecidableEq Q]
    [∀ a, FiniteDimensional k (V a)] {x : RepSpace k Q V}
    (hsurj : Function.Surjective (TauCeti.QuiverRep.toEnd k Q x.toQuiverRep))
    (harrow : ∃ (a b : Q) (e : a ⟶ b), x a b e ≠ 0) :
    x.IsPosBurnsideSurjective := by
  classical
  let W := DirectSum Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep)
  let J : Submodule k (Module.End k W) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩)
  have hmul_left : ∀ (T : Module.End k W) {U : Module.End k W}, U ∈ J → T * U ∈ J := by
    intro T U hU
    obtain ⟨g, rfl⟩ := hsurj T
    have hmul_ofPath : ∀ (p : TauCeti.Quiver.TotalPath Q) {U : Module.End k W}, U ∈ J →
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep p * U ∈ J := by
      rintro ⟨c, d, q⟩ U hU
      induction hU using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨⟨a, b, r, hr⟩, rfl⟩ := hmem
        by_cases hbc : b = c
        · subst hbc
          rw [TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_comp]
          exact Submodule.subset_span ⟨⟨a, d, r.comp q, by simp; omega⟩, rfl⟩
        · rw [TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_not_composable k Q x.toQuiverRep hbc]
          exact J.zero_mem
      | zero => simp
      | add A B _ _ hA hB => rw [mul_add]; exact J.add_mem hA hB
      | smul r A _ hA => rw [mul_smul_comm]; exact J.smul_mem r hA
    induction g using TauCeti.PathAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, add_mul]; exact J.add_mem h₁ h₂
    | single p r =>
      rw [TauCeti.QuiverRep.toEnd_single, smul_mul_assoc]
      exact J.smul_mem r (hmul_ofPath p hU)
  have hmul_right : ∀ {U : Module.End k W} (T : Module.End k W), U ∈ J → U * T ∈ J := by
    intro U T hU
    obtain ⟨g, rfl⟩ := hsurj T
    have hmul_ofPath : ∀ (p : TauCeti.Quiver.TotalPath Q) {U : Module.End k W}, U ∈ J →
        U * TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep p ∈ J := by
      rintro ⟨c, d, q⟩ U hU
      induction hU using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨⟨a, b, r, hr⟩, rfl⟩ := hmem
        by_cases hda : d = a
        · subst hda
          rw [TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_comp]
          exact Submodule.subset_span ⟨⟨c, b, q.comp r, by simp; omega⟩, rfl⟩
        · rw [TauCeti.QuiverRep.pathEnd_mul_pathEnd_of_not_composable k Q x.toQuiverRep hda]
          exact J.zero_mem
      | zero => simp
      | add A B _ _ hA hB => rw [add_mul]; exact J.add_mem hA hB
      | smul r A _ hA => rw [smul_mul_assoc]; exact J.smul_mem r hA
    induction g using TauCeti.PathAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, mul_add]; exact J.add_mem h₁ h₂
    | single p r =>
      rw [TauCeti.QuiverRep.toEnd_single, mul_smul_comm]
      exact J.smul_mem r (hmul_ofPath p hU)
  obtain ⟨a₀, b₀, e₀, he₀⟩ := harrow
  let E : Module.End k W :=
    TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a₀, b₀, e₀.toPath⟩
  have hpe_mem : E ∈ J :=
    Submodule.subset_span ⟨⟨a₀, b₀, e₀.toPath, by simp⟩, rfl⟩
  have hpe_ne : E ≠ 0 := by
    intro h0
    apply he₀
    ext v
    let v' : TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep a₀ := v
    have h1 := congrArg (fun f : Module.End k W ↦
      DirectSum.component k Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) b₀
        (f (DirectSum.lof k Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) a₀ v'))) h0
    rw [TauCeti.QuiverRep.pathEnd_mk_apply, DirectSum.component.lof_self,
      DirectSum.component.lof_self, TauCeti.RepSpace.mapₗ_toQuiverRep,
      TauCeti.RepSpace.evalPath_toPath, LinearMap.zero_apply, map_zero] at h1
    exact h1
  let _ : Fintype Q := Fintype.ofFinite Q
  have : ∀ a, FiniteDimensional k (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep a) := ‹_›
  let bW := Module.Free.chooseBasis k W
  let κ := Module.Free.ChooseBasisIndex k W
  have : Finite κ := Module.Finite.finite_basis bW
  let : Fintype κ := Fintype.ofFinite κ
  have hE_ne : ∃ i₀ j₀ : κ, bW.repr (E (bW j₀)) i₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hpe_ne
    exact bW.ext fun j ↦ bW.repr.injective (Finsupp.ext fun i ↦ by simp [hno i j])
  obtain ⟨i₀, j₀, hij₀⟩ := hE_ne
  let unit : κ → κ → Module.End k W := fun u v ↦
    (bW.constr k fun j ↦ if j = v then bW u else 0)
  have hunit_mul : ∀ u v : κ, unit u v =
      (bW.repr (E (bW j₀)) i₀)⁻¹ • (unit u i₀ * E * unit j₀ v) := by
    intro u v
    apply bW.ext
    intro w
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, unit, Module.Basis.constr_basis]
    by_cases hwv : w = v
    · subst hwv
      rw [ite_eq_left rfl, ite_eq_left rfl]
      calc bW u
          = (bW.repr (E (bW j₀)) i₀)⁻¹ • (bW.repr (E (bW j₀)) i₀ • bW u) := by
            rw [smul_smul, inv_mul_cancel₀ hij₀, one_smul]
        _ = (bW.repr (E (bW j₀)) i₀)⁻¹ •
              (bW.constr k (fun j ↦ if j = i₀ then bW u else 0)) (E (bW j₀)) := by
            congr 1
            conv_rhs => rw [← bW.sum_repr (E (bW j₀)), map_sum]
            simp [smul_ite]
    · rw [ite_eq_right hwv, ite_eq_right hwv, LinearMap.map_zero, LinearMap.map_zero, smul_zero]
  have hunit_mem : ∀ u v : κ, unit u v ∈ J := fun u v ↦ by
    rw [hunit_mul u v]
    exact J.smul_mem _ (hmul_right _ (hmul_left _ hpe_mem))
  rw [isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  let T' : Module.End k W := T
  have hT_eq : T' = ∑ u : κ, ∑ v : κ, bW.repr (T' (bW v)) u • unit u v := by
    apply bW.ext
    intro w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, unit, Module.Basis.constr_basis,
      smul_ite, smul_zero]
    rw [Finset.sum_comm, Finset.sum_eq_single w]
    · simp only [↓reduceIte]
      exact (bW.sum_repr (T' (bW w))).symm
    · intro v _ hvw
      exact Finset.sum_eq_zero fun u _ ↦ by rw [ite_eq_right hvw.symm]
    · intro hw
      exact absurd (Finset.mem_univ w) hw
  change T' ∈ J
  rw [hT_eq]
  exact J.sum_mem fun u _ ↦ J.sum_mem fun v _ ↦ J.smul_mem _ (hunit_mem u v)

/-- Extension by zero of a `RepSpace` on `Quiver.FullSubquiver S` to `Q`. -/
@[expose] def extendByZeroFullSubquiver (S : Set Q) [DecidablePred (· ∈ S)]
    (x' : RepSpace k (_root_.Quiver.FullSubquiver S) (fun v ↦ V v.val)) :
    RepSpace k Q V :=
  fun a b e ↦
    if ha : a ∈ S then
      if hb : b ∈ S then x' ⟨a, ha⟩ ⟨b, hb⟩ e
      else 0
    else 0

/-- Extending a simple representation on `FullSubquiver S` by zero outside `S` preserves simplicity
provided `V a` is trivial (`Subsingleton`) for all `a ∉ S`. -/
theorem simple_extendByZeroFullSubquiver {S : Set Q} [DecidablePred (· ∈ S)]
    {x' : RepSpace k (_root_.Quiver.FullSubquiver S) (fun v ↦ V v.val)}
    (hsimple : Simple x'.toQuiverRep) (hzero : ∀ a : Q, a ∉ S → Subsingleton (V a)) :
    Simple (extendByZeroFullSubquiver S x').toQuiverRep := by
  let x := extendByZeroFullSubquiver S x'
  have hnotzero : ¬ IsZero x.toQuiverRep := fun h0 ↦ by
    apply Simple.not_isZero x'.toQuiverRep
    refine (Limits.IsZero.iff_id_eq_zero x'.toQuiverRep).mpr (NatTrans.ext (funext fun v ↦ ?_))
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    have hv0 : Subsingleton (x.toQuiverRep.obj ((Paths.of Q).obj v.val)) :=
      ModuleCat.isZero_iff_subsingleton.mp (h0.obj ((Paths.of Q).obj v.val))
    exact @Subsingleton.elim _ hv0 _ 0
  refine TauCeti.QuiverRep.simple_of_forall_subrep_eq_bot_or_eq_top hnotzero fun N ↦ ?_
  let N' : QuiverSubrep x'.toQuiverRep :=
    { toSubmodule v := N.toSubmodule v.val
      map_mem {u v} p {z} hz := by
        have hp' : ∀ {a b : _root_.Quiver.FullSubquiver S} (q : _root_.Quiver.Path a b),
            x'.evalPath q = x.evalPath ((_root_.Quiver.fullSubquiverIncl S).mapPath q) := by
          intro a b q
          induction q with
          | nil => rfl
          | @cons c d q e ih =>
            rw [TauCeti.RepSpace.evalPath_cons, Prefunctor.mapPath_cons,
              TauCeti.RepSpace.evalPath_cons, ih]
            congr 1
            ext w
            change x' c d e w = x c.val d.val e w
            dsimp only [x, extendByZeroFullSubquiver]
            rw [dite_eq_left c.property, dite_eq_left d.property]
        have hstep : (TauCeti.QuiverRep.mapₗ k _ x'.toQuiverRep p) z =
            (TauCeti.QuiverRep.mapₗ k _ x.toQuiverRep
              ((_root_.Quiver.fullSubquiverIncl S).mapPath p)) z := by
          rw [TauCeti.RepSpace.mapₗ_toQuiverRep, TauCeti.RepSpace.mapₗ_toQuiverRep, hp']
          rfl
        change (TauCeti.QuiverRep.mapₗ k _ x'.toQuiverRep p) z ∈ N.toSubmodule v.val
        rw [hstep]
        exact N.map_mem ((_root_.Quiver.fullSubquiverIncl S).mapPath p) hz }
  rcases N'.eq_bot_or_eq_top with hbot | htop
  · left
    refine QuiverSubrep.ext fun a ↦ ?_
    by_cases ha : a ∈ S
    · exact congrFun (congrArg QuiverSubrep.toSubmodule hbot) ⟨a, ha⟩
    · refine Submodule.ext fun z ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have hz0 : z = 0 := @Subsingleton.elim _ (hzero a ha) z 0
        subst hz0; exact Submodule.zero_mem _
      · have hz0 : z = 0 := @Subsingleton.elim _ (hzero a ha) z 0
        subst hz0; exact Submodule.zero_mem _
  · right
    refine QuiverSubrep.ext fun a ↦ ?_
    by_cases ha : a ∈ S
    · exact congrFun (congrArg QuiverSubrep.toSubmodule htop) ⟨a, ha⟩
    · refine Submodule.ext fun z ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have hz0 : z = 0 := @Subsingleton.elim _ (hzero a ha) z 0
        subst hz0; exact Submodule.zero_mem _
      · have hz0 : z = 0 := @Subsingleton.elim _ (hzero a ha) z 0
        subst hz0; exact Submodule.zero_mem _

end PosBurnside

end TauCeti.RepSpace

/-! ### 4. Rank-One and One-Vertex Multi-Loop Base Cases -/

namespace Quiver

section BaseCases

universe u v w

/-- **Base case 3a**: On a finite strongly connected quiver `Q` with every vertex having total
out-degree at least `1` (automatic when `2 ≤ |Q|`), the constant `1` dimension vector admits a
positively Burnside-surjective representation over any field `k`. -/
theorem exists_posBurnside_of_dim_eq_one (k : Type u) [Field k] {Q : Type v} [Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hsc : IsStronglyConnected Q)
    (hout : ∀ a : Q, 1 ≤ ∑ b : Q, Fintype.card (a ⟶ b)) :
    ∃ x : TauCeti.RepSpace k Q (fun _ : Q ↦ Fin 1 → k),
      x.IsPosBurnsideSurjective := by
  classical
  let x : TauCeti.RepSpace k Q (fun _ : Q ↦ Fin 1 → k) := fun _ _ _ ↦ LinearMap.id
  refine ⟨x, ?_⟩
  have heval : ∀ {a b : Q} (p : Path a b), x.evalPath p = LinearMap.id := fun p ↦ by
    induction p with
    | nil => rfl
    | cons _ _ ih => rw [TauCeti.RepSpace.evalPath_cons, ih]; rfl
  have hex_pos : ∀ a b : Q, ∃ p : Path a b, 0 < p.length := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have hex_out : ∃ c : Q, Nonempty (a ⟶ c) := by
        by_contra hno
        push Not at hno
        have hsum0 : (∑ c : Q, Fintype.card (a ⟶ c)) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Fintype.card_eq_zero_iff.mpr (hno c)
        have h1 := hout a
        omega
      obtain ⟨c, ⟨e⟩⟩ := hex_out
      obtain ⟨q⟩ := hsc c a
      exact ⟨e.toPath.comp q, by simp⟩
    · obtain ⟨p⟩ := hsc a b
      cases p with
      | nil => exact absurd rfl hab
      | cons q e => exact ⟨q.cons e, by simp⟩
  rw [TauCeti.RepSpace.isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  let J : Submodule k (Module.End k (DirectSum Q (fun _ : Q ↦ Fin 1 → k))) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : Path a b // 0 < q.length} ↦
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩)
  change T ∈ J
  let e₀ : Fin 1 → k := fun _ ↦ 1
  have hbase : ∀ (a b : Q) (c : k),
      c • (DirectSum.lof k Q (fun _ : Q ↦ Fin 1 → k) b ∘ₗ
        DirectSum.component k Q (fun _ : Q ↦ Fin 1 → k) a) ∈ J := fun a b c ↦ by
    obtain ⟨p, hp⟩ := hex_pos a b
    have hpe : TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ =
        DirectSum.lof k Q (fun _ : Q ↦ Fin 1 → k) b ∘ₗ
          DirectSum.component k Q (fun _ : Q ↦ Fin 1 → k) a := by
      refine LinearMap.ext fun z ↦ ?_
      rw [TauCeti.QuiverRep.pathEnd_mk_apply]
      change DirectSum.lof k Q (fun _ : Q ↦ Fin 1 → k) b
          (TauCeti.QuiverRep.mapₗ k Q x.toQuiverRep p
            (DirectSum.component k Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) a z)) = _
      rw [TauCeti.RepSpace.mapₗ_toQuiverRep, heval p]
      rfl
    rw [← hpe]
    exact J.smul_mem c (Submodule.subset_span ⟨⟨a, b, p, hp⟩, rfl⟩)
  have hT_eq : T = ∑ a : Q, ∑ b : Q,
      (DirectSum.component k Q (fun _ : Q ↦ Fin 1 → k) b (T (DirectSum.lof k Q _ a e₀)) 0) •
        (DirectSum.lof k Q (fun _ : Q ↦ Fin 1 → k) b ∘ₗ
          DirectSum.component k Q (fun _ : Q ↦ Fin 1 → k) a) := by
    refine LinearMap.ext fun z ↦ ?_
    ext b₀ i₀
    have hz : z = ∑ a : Q,
        DirectSum.lof k Q (fun _ : Q ↦ Fin 1 → k) a
          ((DirectSum.component k Q (fun _ : Q ↦ Fin 1 → k) a z 0) • e₀) := by
      have hsum : z = ∑ a ∈ z.support,
          DirectSum.of (fun _ : Q ↦ Fin 1 → k) a (z a) := (DirectSum.sum_support_of z).symm
      rw [Finset.sum_subset (Finset.subset_univ z.support)
        (fun a _ ha ↦ by rw [DFinsupp.notMem_support_iff.mp ha, map_zero])] at hsum
      conv_lhs => rw [hsum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [DirectSum.lof_eq_of]
      congr 1
      ext j
      fin_cases j
      change z a 0 = z a 0 * 1
      simp
    conv_lhs =>
      rw [hz, map_sum]
      simp only [map_smul, DirectSum.sum_apply, DirectSum.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    conv_rhs =>
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_comp,
        Function.comp_apply, DirectSum.sum_apply, DirectSum.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, DirectSum.lof_eq_of]
    fin_cases i₀
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b₀]
    · simp only [DirectSum.of_eq_same]
      exact mul_comm _ _
    · intro b _ hb
      rw [DirectSum.of_apply, dite_eq_right hb]
      simp
    · intro hb
      exact absurd (Finset.mem_univ b₀) hb
  rw [hT_eq]
  exact J.sum_mem fun a _ ↦ J.sum_mem fun b _ ↦ hbase a b _

/-- Auxiliary cast along vertex equalities for quiver arrows, definitionally the identity at
`rfl`. -/
private def castHom {Q : Type v} [Quiver.{w} Q] {a b a' b' : Q} :
    a = a' → b = b' → (a ⟶ b) → (a' ⟶ b')
  | rfl, rfl, e => e

/-- **Base case 3b**: On a one-vertex quiver with at least two loops and dimension `m ≥ 2`, the
standard nilpotent shift and cyclic rank-one jump operators generate the full endomorphism algebra
via positive-length closed paths over any field `k`. -/
theorem exists_posBurnside_of_subsingleton (k : Type u) [Field k] {Q : Type v} [Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [Subsingleton Q]
    (v₀ : Q) (m : ℕ) (hm : 2 ≤ m) (hloop : 2 ≤ Fintype.card (v₀ ⟶ v₀)) :
    ∃ x : TauCeti.RepSpace k Q (fun _ : Q ↦ Fin m → k),
      x.IsPosBurnsideSurjective := by
  classical
  let : Unique Q := ⟨⟨v₀⟩, fun w ↦ Subsingleton.elim w v₀⟩
  have hm0 : 0 < m := by omega
  have hex_loops : ∃ e₀ e₁ : v₀ ⟶ v₀, e₀ ≠ e₁ := by
    by_contra hno
    push Not at hno
    have : Subsingleton (v₀ ⟶ v₀) := ⟨hno⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
    omega
  obtain ⟨e₀, e₁, he₀₁⟩ := hex_loops
  let A : (Fin m → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun f r ↦ if hr : r.val + 1 < m then f ⟨r.val + 1, hr⟩ else 0
      map_add' := fun f g ↦ funext fun r ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ funext fun r ↦ by dsimp; split_ifs <;> simp }
  let B : (Fin m → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun f r ↦ if r.val + 1 = m then f ⟨0, hm0⟩ else 0
      map_add' := fun f g ↦ funext fun r ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ funext fun r ↦ by dsimp; split_ifs <;> simp }
  let x : TauCeti.RepSpace k Q (fun _ : Q ↦ Fin m → k) := fun a b e ↦
    if ha : a = v₀ then
      if hb : b = v₀ then
        let e' : v₀ ⟶ v₀ := castHom ha hb e
        if e' = e₀ then A else if e' = e₁ then B else 0
      else 0
    else 0
  refine ⟨x, ?_⟩
  have hcast : ∀ (h₁ : v₀ = v₀) (h₂ : v₀ = v₀) (e : v₀ ⟶ v₀), castHom h₁ h₂ e = e :=
    fun _ _ _ ↦ rfl
  have hxe₀ : x v₀ v₀ e₀ = A := by
    dsimp only [x]
    rw [dite_eq_left rfl, dite_eq_left rfl, hcast, ite_eq_left rfl]
  have hxe₁ : x v₀ v₀ e₁ = B := by
    dsimp only [x]
    rw [dite_eq_left rfl, dite_eq_left rfl, hcast, ite_eq_right he₀₁.symm, ite_eq_left rfl]
  have hpowA : ∀ (t : ℕ) (f : Fin m → k) (r : Fin m),
      (A ^ t) f r = if hrt : r.val + t < m then f ⟨r.val + t, hrt⟩ else 0 := by
    intro t
    induction t with
    | zero =>
      intro f r
      simp [r.isLt]
    | succ t ih =>
      intro f r
      rw [pow_succ', mul_apply_eq_comp]
      change (if hr : r.val + 1 < m then ((A ^ t) f) ⟨r.val + 1, hr⟩ else 0) = _
      by_cases h1 : r.val + 1 < m
      · rw [dite_eq_left h1, ih f ⟨r.val + 1, h1⟩]
        by_cases h2 : (r.val + 1) + t < m
        · have h3 : r.val + (t + 1) < m := by omega
          rw [dite_eq_left h2, dite_eq_left h3]
          congr 1; exact Fin.ext (by simp; omega)
        · have h3 : ¬ (r.val + (t + 1) < m) := by omega
          rw [dite_eq_right h2, dite_eq_right h3]
      · have h3 : ¬ (r.val + (t + 1) < m) := by omega
        rw [dite_eq_right h1, dite_eq_right h3]
  let stepA : ℕ → Path v₀ v₀ := Nat.rec Path.nil (fun _ p ↦ p.cons e₀)
  have hstepA_len : ∀ n : ℕ, (stepA n).length = n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (stepA n).length + 1 = n + 1
      omega
  have heval_stepA : ∀ n : ℕ, x.evalPath (stepA n) = A ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change x.evalPath ((stepA n).cons e₀) = A ^ (n + 1)
      rw [TauCeti.RepSpace.evalPath_cons, ih, hxe₀, pow_succ']
      rfl
  let pathUnit : Fin m → Fin m → Path v₀ v₀ := fun a b ↦
    ((stepA b.val).cons e₁).comp (stepA (m - 1 - a.val))
  have hpathUnit_len : ∀ a b : Fin m, 0 < (pathUnit a b).length := fun a b ↦ by
    dsimp only [pathUnit]
    rw [Path.length_comp, Path.length_cons, hstepA_len, hstepA_len]
    omega
  have heval_pathUnit : ∀ (a b : Fin m) (f : Fin m → k) (r : Fin m),
      x.evalPath (pathUnit a b) f r = if r = a then f b else 0 := by
    intro a b f r
    dsimp only [pathUnit]
    rw [TauCeti.RepSpace.evalPath_comp, TauCeti.RepSpace.evalPath_cons,
      heval_stepA, heval_stepA, hxe₁]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [hpowA (m - 1 - a.val)]
    by_cases h1 : r.val + (m - 1 - a.val) < m
    · rw [dite_eq_left h1]
      change (if (⟨r.val + (m - 1 - a.val), h1⟩ : Fin m).val + 1 = m then
          ((A ^ b.val) f) ⟨0, hm0⟩ else 0) = _
      by_cases har : r = a
      · have h2 : (⟨r.val + (m - 1 - a.val), h1⟩ : Fin m).val + 1 = m := by subst har; simp; omega
        rw [ite_eq_left h2, ite_eq_left har, hpowA b.val]
        have hb0 : (0 : ℕ) + b.val < m := by omega
        rw [dite_eq_left hb0]
        congr 1; exact Fin.ext (by simp)
      · have h2 : ¬ ((⟨r.val + (m - 1 - a.val), h1⟩ : Fin m).val + 1 = m) := by
          intro h; apply har; exact Fin.ext (by simp at h; omega)
        rw [ite_eq_right h2, ite_eq_right har]
    · have har : r ≠ a := fun h ↦ h1 (by subst h; omega)
      rw [dite_eq_right h1, ite_eq_right har]
  rw [TauCeti.RepSpace.isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  let J : Submodule k (Module.End k (DirectSum Q (fun _ : Q ↦ Fin m → k))) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : Path a b // 0 < q.length} ↦
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩)
  change T ∈ J
  let basisVec : Fin m → DirectSum Q (fun _ : Q ↦ Fin m → k) := fun b ↦
    DirectSum.lof k Q (fun _ : Q ↦ Fin m → k) v₀ (fun r ↦ if r = b then 1 else 0)
  let fEnd : Fin m → Fin m → Module.End k (DirectSum Q (fun _ : Q ↦ Fin m → k)) :=
    fun a b ↦ TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨v₀, v₀, pathUnit a b⟩
  have hfEnd_apply : ∀ (a b : Fin m) (w : DirectSum Q (fun _ : Q ↦ Fin m → k)) (r : Fin m),
      fEnd a b w v₀ r = if r = a then w v₀ b else 0 := fun a b w r ↦ by
    let w' : DirectSum Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) := w
    have hw : TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨v₀, v₀, pathUnit a b⟩ w' =
        DirectSum.lof k Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) v₀
          ((x.evalPath (pathUnit a b))
            (DirectSum.component k Q (TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep) v₀ w')) := by
      rw [TauCeti.QuiverRep.pathEnd_mk_apply, TauCeti.RepSpace.mapₗ_toQuiverRep]; rfl
    change (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨v₀, v₀, pathUnit a b⟩ w') v₀ r = _
    rw [hw]
    change (DirectSum.lof k Q (fun _ : Q ↦ Fin m → k) v₀
      ((x.evalPath (pathUnit a b))
        (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ w)) v₀ r) = _
    rw [DirectSum.lof_eq_of, DirectSum.of_apply, dite_eq_left rfl]
    exact heval_pathUnit a b (w v₀) r
  have hT_eq : T = ∑ a : Fin m, ∑ b : Fin m,
      (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ (T (basisVec b)) a) •
        fEnd a b := by
    refine LinearMap.ext fun z ↦ ?_
    ext u r
    have hcomp_eq : DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z =
        ∑ b : Fin m, (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z b) •
          (fun j : Fin m ↦ if j = b then (1 : k) else 0) := by
      ext j
      simp
    have hz : z = ∑ b : Fin m,
        (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z b) • basisVec b := by
      have hv : z = DirectSum.lof k Q (fun _ : Q ↦ Fin m → k) v₀
          (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z) := by
        rw [← DirectSum.sum_support_of z, Finset.sum_subset (Finset.subset_univ z.support)
          (fun w _ hw ↦ by rw [DFinsupp.notMem_support_iff.mp hw, map_zero]),
          Fintype.sum_eq_single v₀ (fun w hw ↦ absurd (Subsingleton.elim w v₀) hw),
          DirectSum.lof_eq_of]
        rfl
      conv_lhs => rw [hv, hcomp_eq, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
    have huv : u = v₀ := Subsingleton.elim u v₀
    have hlhs : T z v₀ r = ∑ b : Fin m, ∑ a : Fin m,
        DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ (T (basisVec b)) a *
          (if r = a then z v₀ b else 0) := by
      calc
        T z v₀ r
            = T (∑ b : Fin m,
                (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z b) • basisVec b) v₀ r := by
              conv_lhs => rw [hz]
        _ = (∑ b : Fin m,
                (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ z b) •
                  T (basisVec b)) v₀ r := by
              rw [map_sum]
              simp_rw [map_smul]
        _ = ∑ b : Fin m, z v₀ b * T (basisVec b) v₀ r := by
              simp only [DirectSum.sum_apply, DirectSum.smul_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              rfl
        _ = ∑ b : Fin m, ∑ a : Fin m,
              DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ (T (basisVec b)) a *
                (if r = a then z v₀ b else 0) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              exact mul_comm _ _
    have hrhs : (∑ a : Fin m, ∑ b : Fin m,
          (DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ (T (basisVec b)) a) •
            fEnd a b) z v₀ r =
        ∑ a : Fin m, ∑ b : Fin m,
          DirectSum.component k Q (fun _ : Q ↦ Fin m → k) v₀ (T (basisVec b)) a *
            (if r = a then z v₀ b else 0) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, DirectSum.sum_apply,
        DirectSum.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfEnd_apply]
    rw [huv, hlhs, hrhs, Finset.sum_comm]
  rw [hT_eq]
  exact J.sum_mem fun a _ ↦ J.sum_mem fun b _ ↦
    J.smul_mem _ (Submodule.subset_span ⟨⟨v₀, v₀, pathUnit a b, hpathUnit_len a b⟩, rfl⟩)

end BaseCases

end Quiver


