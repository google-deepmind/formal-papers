module

public import PaperLib.Algebra.Coalgebra.Coradical
public import PaperLib.Algebra.Coalgebra.MatrixDividedPower

import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Coradical Filtration, Almost Connected Coalgebras, and Colocal Coalgebras

This module continues `PaperLib.Algebra.Coalgebra.Coradical` by developing the coradical
filtration of a coalgebra `C` over a field `K`, its unconditional duality with powers of the
Jacobson radical `Ring.jacobson` of the convolution dual `TauCeti.ConvolutionDual K C`, and the
classes of almost connected and colocal coalgebras:

1. **Coradical filtration (`Coalgebra.coradicalFiltration`,
   `Coalgebra.HasFiniteCoradicalFiltration`)**:
   monotonicity, unconditional exhaustion `iSup_coradicalFiltration_eq_top`, unconditional
   duality `coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ : C_n = (J(C*)^{n+1})^⊤`,
   and equivalence of finite coradical filtration with nilpotence of `J(C*)`.
2. **Almost connected and colocal coalgebras (`Coalgebra.IsAlmostConnected`,
   `Coalgebra.IsColocal`)**:
   finiteness of simple subcoalgebras, semisimplicity of `C* ⧸ J(C*)`, and characterizations of
   colocality via locality of `C*` and simplicity of `(Corad C)*` as a left module over itself.
3. **Non-vacuity witnesses**: base field `K` (`coradical_self`, `isAlmostConnected_self`,
   `isColocal_self`, `hasFiniteCoradicalFiltration_self`).

## Main declarations

- `Coalgebra.coradicalFiltration`, `Coalgebra.coradicalFiltration_zero`,
  `Coalgebra.coradicalFiltration_succ`, `Coalgebra.coradicalFiltration_mono`,
  `Coalgebra.coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ`,
  `Coalgebra.iSup_coradicalFiltration_eq_top`, `Coalgebra.HasFiniteCoradicalFiltration`,
  `Coalgebra.hasFiniteCoradicalFiltration_def`,
  `Coalgebra.coradicalFiltration_eq_top_iff_jacobson_pow_succ_eq_bot`,
  `Coalgebra.hasFiniteCoradicalFiltration_iff_exists_jacobson_pow_eq_bot`,
  `Coalgebra.hasFiniteCoradicalFiltration_iff_isNilpotent_jacobson`.
- `Coalgebra.IsAlmostConnected`, `Coalgebra.isAlmostConnected_def`,
  `Coalgebra.isAlmostConnected_iff_finite_simpleSubcoalgebra`,
  `Coalgebra.IsAlmostConnected.isSemisimpleRing_quotient_jacobson`, `Coalgebra.IsColocal`,
  `Coalgebra.isColocal_iff_isLocalRing_convDual`,
  `Coalgebra.isColocal_iff_isSimpleModule_coradical_dual`, `Coalgebra.IsColocal.isAlmostConnected`.
- `Coalgebra.coradical_self`, `Coalgebra.isAlmostConnected_self`, `Coalgebra.isColocal_self`,
  `Coalgebra.hasFiniteCoradicalFiltration_self`,
  `Coalgebra.not_isAlmostConnected_finsupp_nat_rat`,
  `Coalgebra.isAlmostConnected_and_not_isColocal_finsupp_fin_two_rat`,
  `Coalgebra.not_hasFiniteCoradicalFiltration_dividedPower_rat`.
-/

public section

namespace Coalgebra

universe u v

/-! ### 1. Coradical filtration and nilpotence of `J(C*)` -/

section CoradicalFiltration

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The **coradical filtration** `{C_n}_{n ∈ ℕ}` of a `K`-coalgebra `C`, defined inductively by
`C_0 = coradical K C` and `C_{n + 1} = C_n ∧ C_0`. -/
noncomputable def coradicalFiltration : ℕ → TauCeti.Subcoalgebra K C
  | 0 => coradical K C
  | n + 1 => (coradicalFiltration n).wedge (coradical K C)

@[simp] theorem coradicalFiltration_zero : coradicalFiltration K C 0 = coradical K C := (rfl)

@[simp] theorem coradicalFiltration_succ (n : ℕ) :
    coradicalFiltration K C (n + 1) = (coradicalFiltration K C n).wedge (coradical K C) := (rfl)

/-- The coradical filtration is monotone (`C_n ≤ C_m` for `n ≤ m`). -/
theorem coradicalFiltration_mono : Monotone (coradicalFiltration K C) :=
  monotone_nat_of_le_succ fun n ↦ (coradicalFiltration K C n).le_wedge_left (coradical K C)

/-- Unconditionally for every `K`-coalgebra `C` and every `n : ℕ`, the `n`-th term of the
coradical filtration is the primal annihilator of `J(C*) ^ (n + 1)`:
`C_n = (J(C*) ^ (n + 1))^⊤`. -/
theorem coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ (n : ℕ) :
    (coradicalFiltration K C n).toSubmodule =
      convCoannihilator
        ((Ring.jacobson (TauCeti.ConvolutionDual K C) ^ (n + 1) :
          Ideal (TauCeti.ConvolutionDual K C)) : Set (TauCeti.ConvolutionDual K C)) := by
  induction n with
  | zero =>
    rw [coradicalFiltration_zero, zero_add, Submodule.pow_one, convCoannihilator_jacobson_convDual]
  | succ n ih =>
    rw [coradicalFiltration_succ, TauCeti.Subcoalgebra.wedge_toSubmodule]
    refine le_antisymm ?_ ?_
    · rw [wedge_eq_convCoannihilator_mul, Submodule.pow_succ, convCoannihilator_ideal_mul]
      refine convCoannihilator_anti ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ?_, b, ?_, rfl⟩
      · rw [ih, mem_convAnnihilator]
        exact fun c hc ↦ mem_convCoannihilator.mp hc a ha
      · rw [jacobson_convDual_eq_convAnnihilator_coradical,
          TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal] at hb
        exact mem_convAnnihilator.mpr hb
    · intro c hc
      rw [mem_wedge_iff_forall_convMul_eq_zero]
      intro f hf g hg
      have hgJ : g ∈ Ring.jacobson (TauCeti.ConvolutionDual K C) := by
        rw [jacobson_convDual_eq_convAnnihilator_coradical,
          TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
        exact mem_convAnnihilator.mp hg
      have hx : leftComodEndOfDual g c ∈ (coradicalFiltration K C n).toSubmodule := by
        rw [ih, mem_convCoannihilator]
        intro a ha
        have hag : a * g ∈ Ring.jacobson (TauCeti.ConvolutionDual K C) ^ (n + 1 + 1) := by
          rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ha hgJ
        exact (mul_apply_eq_eval_leftComodEndOfDual a g c).symm.trans
          (mem_convCoannihilator.mp hc (a * g) hag)
      exact (mul_apply_eq_eval_leftComodEndOfDual f g c).trans (mem_convAnnihilator.mp hf _ hx)

/-- Exhaustion of the coradical filtration: for every `K`-coalgebra `C`, `⨆ n, C_n = ⊤`. -/
theorem iSup_coradicalFiltration_eq_top : ⨆ n : ℕ, coradicalFiltration K C n = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨D, hDfin, hcD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c
  have _ : FiniteDimensional K D :=
    Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D)
  have _ : IsArtinianRing (TauCeti.ConvolutionDual K D) := IsArtinianRing.of_finite K _
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (TauCeti.ConvolutionDual K D)
  have hN1 : Ring.jacobson (TauCeti.ConvolutionDual K D) ^ (N + 1) = ⊥ := by
    rw [Submodule.pow_succ, hN, Ideal.zero_eq_bot, Submodule.bot_mul]
  have hDtop : coradicalFiltration K D N = ⊤ := by
    ext d; simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
    rw [← TauCeti.Subcoalgebra.mem_toSubmodule,
      coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ, hN1, mem_convCoannihilator]
    intro f hf
    rw [SetLike.mem_coe, Submodule.mem_bot] at hf
    rw [hf]; rfl
  have hmap : ∀ n : ℕ, (coradicalFiltration K D n).map (PaperLib.Subcoalgebra.subtypeCoalgHom D) ≤
      coradicalFiltration K C n := fun n ↦ by
    induction n with
    | zero =>
      rw [coradicalFiltration_zero, coradicalFiltration_zero, coradical_inf_eq]
      exact inf_le_right
    | succ n ih =>
      rw [coradicalFiltration_succ, coradicalFiltration_succ, TauCeti.Subcoalgebra.map_le_iff]
      intro d hd
      rw [← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.wedge_toSubmodule,
        mem_wedge_iff_forall_convMul_eq_zero] at hd ⊢
      intro f hf g hg
      have hfD : D.dualRestrictAlgHom f ∈
          convAnnihilator (R := K) ((coradicalFiltration K D n).toSubmodule : Set D) :=
        mem_convAnnihilator.mpr fun y hy ↦ by
          rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
          have hy' :=
            TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hy
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hy'
          exact mem_convAnnihilator.mp hf y.val (ih hy')
      have hgD : D.dualRestrictAlgHom g ∈
          convAnnihilator (R := K) ((coradical K D).toSubmodule : Set D) :=
        mem_convAnnihilator.mpr fun y hy ↦ by
          rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
          have hy' :=
            TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hy
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, coradical_inf_eq] at hy'
          exact mem_convAnnihilator.mp hg y.val hy'.2
      have h0 := hd (D.dualRestrictAlgHom f) hfD (D.dualRestrictAlgHom g) hgD
      rw [← map_mul, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] at h0
      rwa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  have hcN : c ∈ coradicalFiltration K C N :=
    hmap N (TauCeti.Subcoalgebra.mem_map.mpr
      ⟨⟨c, hcD⟩, hDtop.symm ▸ trivial, PaperLib.Subcoalgebra.subtypeCoalgHom_apply D ⟨c, hcD⟩⟩)
  exact le_iSup (coradicalFiltration K C) N hcN

/-- A `K`-coalgebra `C` has **finite coradical filtration** if `coradicalFiltration K C n = ⊤` for
some `n : ℕ`. -/
def HasFiniteCoradicalFiltration : Prop :=
  ∃ n : ℕ, coradicalFiltration K C n = ⊤

/-- Definitional unfolding of `Coalgebra.HasFiniteCoradicalFiltration`. -/
theorem hasFiniteCoradicalFiltration_def :
    HasFiniteCoradicalFiltration K C ↔ ∃ n : ℕ, coradicalFiltration K C n = ⊤ := Iff.rfl

/-- For each `n : ℕ`, `C_n = ⊤` if and only if `J(C*) ^ (n + 1) = ⊥`. -/
theorem coradicalFiltration_eq_top_iff_jacobson_pow_succ_eq_bot (n : ℕ) :
    coradicalFiltration K C n = ⊤ ↔
      Ring.jacobson (TauCeti.ConvolutionDual K C) ^ (n + 1) = ⊥ := by
  constructor
  · intro htop
    refine eq_bot_iff.mpr fun f hf ↦ (Submodule.mem_bot _).mpr ?_
    refine WithConv.ext <| LinearMap.ext fun c ↦ ?_
    have hc : c ∈ (coradicalFiltration K C n).toSubmodule := htop.symm ▸ trivial
    rw [coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ, mem_convCoannihilator] at hc
    exact hc f hf
  · intro hbot
    ext c
    simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
    rw [← TauCeti.Subcoalgebra.mem_toSubmodule,
      coradicalFiltration_eq_convCoannihilator_jacobson_pow_succ, hbot, mem_convCoannihilator]
    intro f hf
    rw [SetLike.mem_coe, Submodule.mem_bot] at hf
    rw [hf]; rfl

/-- A `K`-coalgebra `C` has finite coradical filtration if and only if `J(C*) ^ n = ⊥` for some
`n : ℕ` (equivalently, `Ring.jacobson (TauCeti.ConvolutionDual K C)` is nilpotent). -/
theorem hasFiniteCoradicalFiltration_iff_exists_jacobson_pow_eq_bot :
    HasFiniteCoradicalFiltration K C ↔
      ∃ n : ℕ, Ring.jacobson (TauCeti.ConvolutionDual K C) ^ n = ⊥ := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (coradicalFiltration_eq_top_iff_jacobson_pow_succ_eq_bot K C n).mp hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      refine ⟨0, (coradicalFiltration_eq_top_iff_jacobson_pow_succ_eq_bot K C 0).mpr ?_⟩
      rw [zero_add, Submodule.pow_one, ← le_bot_iff, ← hn, Submodule.pow_zero, Ideal.one_eq_top]
      exact le_top
    | succ m =>
      exact ⟨m, (coradicalFiltration_eq_top_iff_jacobson_pow_succ_eq_bot K C m).mpr hn⟩

/-- Equivalence of `HasFiniteCoradicalFiltration K C` with `IsNilpotent (Ring.jacobson C*)`. -/
theorem hasFiniteCoradicalFiltration_iff_isNilpotent_jacobson :
    HasFiniteCoradicalFiltration K C ↔
      IsNilpotent (Ring.jacobson (TauCeti.ConvolutionDual K C)) := by
  simpa only [IsNilpotent, Ideal.zero_eq_bot] using
    hasFiniteCoradicalFiltration_iff_exists_jacobson_pow_eq_bot K C

end CoradicalFiltration

/-! ### 2. Almost connected and colocal coalgebras -/

section AlmostConnectedAndColocal

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- A `K`-coalgebra `C` is **almost connected** if its coradical `coradical K C` is
finite-dimensional over `K`. -/
def IsAlmostConnected : Prop :=
  Module.Finite K (coradical K C)

/-- Definitional unfolding of `Coalgebra.IsAlmostConnected`. -/
theorem isAlmostConnected_def : IsAlmostConnected K C ↔ Module.Finite K (coradical K C) := Iff.rfl

/-- A `K`-coalgebra `C` is almost connected if and only if it has only finitely many simple
subcoalgebras. -/
theorem isAlmostConnected_iff_finite_simpleSubcoalgebra :
    IsAlmostConnected K C ↔ Finite (SimpleSubcoalgebra K C) := by
  constructor
  · intro hfin
    have _ : Module.Finite K (coradical K C) := hfin
    have _ : Module.Finite K (coradical K C).toSubmodule :=
      Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C)).symm
    have _ : WellFoundedGT (Submodule K (coradical K C).toSubmodule) :=
      IsNoetherian.wellFoundedGT
    let f : SimpleSubcoalgebra K C → Submodule K (coradical K C).toSubmodule :=
      fun S ↦ S.val.toSubmodule.comap (coradical K C).toSubmodule.subtype
    have hindep : iSupIndep f := by
      let he := (coradical K C).toSubmodule.mapIic
      rw [← iSupIndep_map_orderIso_iff he]
      have hcomp : he ∘ f = fun S : SimpleSubcoalgebra K C ↦
          ⟨S.val.toSubmodule, S.le_coradical⟩ := by
        funext S
        apply Subtype.ext
        ext x
        simp only [Function.comp_apply, Submodule.coe_mapIic_apply, Submodule.map_comap_subtype,
          he, f]
        exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨S.le_coradical hx, hx⟩⟩
      rw [hcomp]
      exact iSupIndep.of_coe_Iic_comp iSupIndep_simpleSubcoalgebra
    have hne : ∀ S : SimpleSubcoalgebra K C, f S ≠ ⊥ := fun S hbot ↦ by
      obtain ⟨x, hx0⟩ := exists_ne (0 : S.val)
      have hx : (⟨x.val, S.le_coradical x.property⟩ : (coradical K C).toSubmodule) ∈ f S :=
          x.property
      rw [hbot, Submodule.mem_bot] at hx
      exact hx0 (Subtype.ext (congrArg (Subtype.val : (coradical K C).toSubmodule → C) hx))
    exact WellFoundedGT.finite_of_iSupIndep hindep hne
  · intro hfin
    have hfin' : ∀ S : SimpleSubcoalgebra K C, Module.Finite K S.val.toSubmodule := fun S ↦
      Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).symm
    have : Module.Finite K (⨆ S : SimpleSubcoalgebra K C, S.val).toSubmodule :=
      TauCeti.Subcoalgebra.iSup_finite (fun S : SimpleSubcoalgebra K C ↦ S.val) hfin'
    rw [← coradical_eq_iSup_simpleSubcoalgebra] at this
    exact Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C))

/-- If `C` is almost connected, then the radical quotient `C* ⧸ J(C*)` is a semisimple ring. -/
theorem IsAlmostConnected.isSemisimpleRing_quotient_jacobson (h : IsAlmostConnected K C) :
    IsSemisimpleRing
      (TauCeti.ConvolutionDual K C ⧸ Ring.jacobson (TauCeti.ConvolutionDual K C)) := by
  have _ : Finite (SimpleSubcoalgebra K C) :=
    (isAlmostConnected_iff_finite_simpleSubcoalgebra K C).mp h
  exact (quotientJacobsonDualAlgEquivPi K C).symm.toRingEquiv.isSemisimpleRing

/-- A `K`-coalgebra `C` is **colocal** if its convolution dual `TauCeti.ConvolutionDual K C` is a
local ring. -/
def IsColocal : Prop :=
  IsLocalRing (TauCeti.ConvolutionDual K C)

/-- Definitional unfolding of `Coalgebra.IsColocal`. -/
theorem isColocal_iff_isLocalRing_convDual :
    IsColocal K C ↔ IsLocalRing (TauCeti.ConvolutionDual K C) := Iff.rfl

/-- A `K`-coalgebra `C` is colocal if and only if the dual of its coradical
`TauCeti.ConvolutionDual K (coradical K C)` is a simple left module over itself (equivalently, a
division ring). -/
theorem isColocal_iff_isSimpleModule_coradical_dual :
    IsColocal K C ↔
      IsSimpleModule (TauCeti.ConvolutionDual K (coradical K C))
        (TauCeti.ConvolutionDual K (coradical K C)) := by
  let R := TauCeti.ConvolutionDual K (coradical K C)
  let e : (TauCeti.ConvolutionDual K C ⧸ Ring.jacobson (TauCeti.ConvolutionDual K C)) ≃ₐ[K] R :=
    (Ideal.quotientEquivAlgOfEq K (jacobson_convDual_eq_convAnnihilator_coradical K C)).trans
      (coradical K C).quotientConvAnnihilatorAlgEquiv
  constructor
  · intro hloc
    have h4 : Nontrivial (TauCeti.ConvolutionDual K C ⧸
          Ring.jacobson (TauCeti.ConvolutionDual K C)) ∧
        ∀ q : TauCeti.ConvolutionDual K C ⧸ Ring.jacobson (TauCeti.ConvolutionDual K C),
          q ≠ 0 → IsUnit q :=
      ((IsLocalRing.noncomm_tfae (TauCeti.ConvolutionDual K C)).out 1 4).mp hloc
    have : Nontrivial (TauCeti.ConvolutionDual K C ⧸
        Ring.jacobson (TauCeti.ConvolutionDual K C)) := h4.1
    have : Nontrivial R := e.symm.toEquiv.nontrivial
    have huR : ∀ r : R, r ≠ 0 → IsUnit r := fun r hr ↦ by
      have hne : e.symm r ≠ 0 := fun h0 ↦ hr (by simpa using congrArg e h0)
      simpa using (h4.2 (e.symm r) hne).map e.toRingHom
    have : IsSimpleOrder (Submodule R R) :=
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun I ↦ by
          by_cases hI : I = ⊥
          · exact Or.inl hI
          · right
            obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
            exact Ideal.eq_top_of_isUnit_mem I hrI (huR r hr0) }
    exact ⟨⟩
  · intro hsimple
    have : Nontrivial R := IsSimpleModule.nontrivial R R
    have hleft : ∀ r : R, r ≠ 0 → ∃ y : R, y * r = 1 := fun r hr ↦ by
      have hne : Ideal.span ({r} : Set R) ≠ ⊥ := fun h0 ↦
        hr ((Submodule.mem_bot R).mp (h0 ▸ Ideal.subset_span (Set.mem_singleton r)))
      have htop : Ideal.span ({r} : Set R) = ⊤ := (eq_bot_or_eq_top _).resolve_left hne
      exact Ideal.mem_span_singleton'.mp (htop.symm ▸ Submodule.mem_top)
    have huR : ∀ r : R, r ≠ 0 → IsUnit r := fun r hr ↦ by
      obtain ⟨y, hyr⟩ := hleft r hr
      have hy0 : y ≠ 0 := fun h0 ↦ one_ne_zero (α := R) (by simpa [h0] using hyr.symm)
      obtain ⟨z, hzy⟩ := hleft y hy0
      have hzr : z = r := by
        calc z = z * (y * r) := by rw [hyr, mul_one]
          _ = (z * y) * r := (mul_assoc z y r).symm
          _ = r := by rw [hzy, one_mul]
      exact ⟨⟨r, y, hzr ▸ hzy, hyr⟩, rfl⟩
    have : Nontrivial (TauCeti.ConvolutionDual K C ⧸
        Ring.jacobson (TauCeti.ConvolutionDual K C)) := e.toEquiv.nontrivial
    exact IsLocalRing.of_divisionRing_quotient_jacobson fun q hq ↦ by
      have heq0 : e q ≠ 0 := fun h0 ↦ hq (e.injective (h0.trans (map_zero e).symm))
      simpa using (huR (e q) heq0).map e.symm.toRingHom

/-- Every colocal `K`-coalgebra is almost connected (indeed, it has a unique simple subcoalgebra).
-/
theorem IsColocal.isAlmostConnected (h : IsColocal K C) : IsAlmostConnected K C := by
  classical
  rw [isAlmostConnected_iff_finite_simpleSubcoalgebra]
  have hsub : Subsingleton (SimpleSubcoalgebra K C) := ⟨fun S₁ S₂ ↦ by
    by_contra hne
    obtain ⟨e, he⟩ := exists_convDual_restrict_ite K C (· = S₁)
    let q := Ideal.Quotient.mk (Ring.jacobson (TauCeti.ConvolutionDual K C)) e
    have hq_ne0 : q ≠ 0 := fun h0 ↦ by
      have hS₁ := congrFun (congrArg (quotientJacobsonDualAlgEquivPi K C) h0) S₁
      rw [map_zero] at hS₁
      have h1 : (quotientJacobsonDualAlgEquivPi K C q S₁ : TauCeti.ConvolutionDual K S₁.val) =
          1 := by
        apply WithConv.ext; ext x
        simpa [q, LinearMap.ofConv_one_eq_counit] using he S₁ x
      rw [h1] at hS₁
      exact one_ne_zero (α := TauCeti.ConvolutionDual K S₁.val) hS₁
    have h4 : Nontrivial (TauCeti.ConvolutionDual K C ⧸
          Ring.jacobson (TauCeti.ConvolutionDual K C)) ∧
        ∀ q' : TauCeti.ConvolutionDual K C ⧸ Ring.jacobson (TauCeti.ConvolutionDual K C),
          q' ≠ 0 → IsUnit q' :=
      ((IsLocalRing.noncomm_tfae (TauCeti.ConvolutionDual K C)).out 1 4).mp h
    have hq_unit : IsUnit q := h4.2 q hq_ne0
    have h2 : (quotientJacobsonDualAlgEquivPi K C q S₂ : TauCeti.ConvolutionDual K S₂.val) = 0 := by
      apply WithConv.ext; ext x
      simpa [q, Ne.symm hne] using he S₂ x
    have hu2 : IsUnit (0 : TauCeti.ConvolutionDual K S₂.val) := by
      rw [← h2]
      exact (hq_unit.map (quotientJacobsonDualAlgEquivPi K C).toRingHom).map
        (Pi.evalRingHom (fun S : SimpleSubcoalgebra K C ↦ TauCeti.ConvolutionDual K S.val) S₂)
    exact not_isUnit_zero hu2⟩
  infer_instance

end AlmostConnectedAndColocal

/-! ### 3. Non-vacuity witnesses on the base field `K` -/

section BaseFieldWitnesses

variable (K : Type u) [Field K]

/-- The base field `K` viewed as a `K`-coalgebra has coradical `⊤`. -/
theorem coradical_self : coradical K K = ⊤ := by
  have hatom : IsAtom (⊤ : TauCeti.Subcoalgebra K K) := by
    refine ⟨fun hbot ↦ one_ne_zero (α := K)
        (TauCeti.Subcoalgebra.mem_bot.mp (hbot ▸ TauCeti.Subcoalgebra.mem_top (1 : K))),
      fun D hD ↦ ?_⟩
    ext x
    rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem D⟩
    by_contra hx0
    apply hD.ne
    ext y
    simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using SMulMemClass.smul_mem (y * x⁻¹) hx
  exact eq_top_iff.mpr (SimpleSubcoalgebra.le_coradical ⟨⊤, hatom⟩)

/-- The base field `K` viewed as a `K`-coalgebra is almost connected. -/
theorem isAlmostConnected_self : IsAlmostConnected K K := by
  rw [isAlmostConnected_def]
  exact Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K K))

/-- The base field `K` viewed as a `K`-coalgebra is colocal. -/
theorem isColocal_self : IsColocal K K := by
  rw [isColocal_iff_isLocalRing_convDual]
  let e : TauCeti.ConvolutionDual K K ≃ₐ[K] K :=
    { toFun := fun f ↦ f.ofConv 1
      invFun := fun r ↦ WithConv.toConv (r • LinearMap.id)
      left_inv := fun f ↦ WithConv.ext <| LinearMap.ext fun x ↦ by
        have hx : x = x • (1 : K) := (smul_eq_mul x 1).trans (mul_one x) |>.symm
        calc (WithConv.toConv (f.ofConv 1 • (LinearMap.id : K →ₗ[K] K))).ofConv x
            = f.ofConv 1 * x := by simp
          _ = x • f.ofConv 1 := by rw [smul_eq_mul, mul_comm]
          _ = f.ofConv (x • 1) := (map_smul f.ofConv x 1).symm
          _ = f.ofConv x := by rw [← hx]
      right_inv := fun r ↦ by simp
      map_mul' := fun f g ↦ by simp [LinearMap.convMul_apply, CommSemiring.comul_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.symm.toRingEquiv.isLocalRing

/-- The base field `K` viewed as a `K`-coalgebra has finite coradical filtration (at step `0`). -/
theorem hasFiniteCoradicalFiltration_self : HasFiniteCoradicalFiltration K K :=
  ⟨0, coradical_self K⟩

end BaseFieldWitnesses

section NegativeWitnesses

private noncomputable def finsuppAtom {ι : Type*} (i : ι) : SimpleSubcoalgebra ℚ (ι →₀ ℚ) := by
  let S : Submodule ℚ (ι →₀ ℚ) := Submodule.span ℚ {Finsupp.single i (1 : ℚ)}
  let D : TauCeti.Subcoalgebra ℚ (ι →₀ ℚ) :=
    { carrier := S
      comul_mem' := fun x hx ↦ by
        rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx
        exact ⟨⟨Finsupp.single i (1 : ℚ), Submodule.subset_span rfl⟩ ⊗ₜ[ℚ]
          ⟨r • Finsupp.single i (1 : ℚ), Submodule.smul_mem S r (Submodule.subset_span rfl)⟩, by
            simp [Finsupp.comul_single]⟩ }
  refine ⟨D, ⟨fun hbot ↦ ?_, fun E hE ↦ ?_⟩⟩
  · have hmem : Finsupp.single i (1 : ℚ) ∈ (⊥ : TauCeti.Subcoalgebra ℚ (ι →₀ ℚ)) :=
      hbot ▸ (Submodule.subset_span rfl : Finsupp.single i (1 : ℚ) ∈ D)
    have h0 : Finsupp.single i (1 : ℚ) = 0 := TauCeti.Subcoalgebra.mem_bot.mp hmem
    exact one_ne_zero (α := ℚ) (by simpa using congrArg (fun f : ι →₀ ℚ ↦ f i) h0)
  · ext x
    rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem E⟩
    by_contra hx0
    have hxD : x ∈ S := hE.le hx
    rw [Submodule.mem_span_singleton] at hxD; obtain ⟨r, rfl⟩ := hxD
    have hr0 : r ≠ 0 := fun hr ↦ hx0 (by simp [hr])
    apply hE.ne; refine le_antisymm hE.le fun y hy ↦ ?_
    have hyS : y ∈ S := hy
    rw [Submodule.mem_span_singleton] at hyS; obtain ⟨s, rfl⟩ := hyS
    have h1 : Finsupp.single i (1 : ℚ) ∈ E := by
      simpa [smul_smul, inv_mul_cancel₀ hr0] using SMulMemClass.smul_mem r⁻¹ hx
    exact SMulMemClass.smul_mem s h1

private lemma finsuppAtom_injective {ι : Type*} : Function.Injective (finsuppAtom (ι := ι)) := by
  intro i j hij
  have hmem : Finsupp.single i (1 : ℚ) ∈ Submodule.span ℚ {Finsupp.single j (1 : ℚ)} := by
    have : (finsuppAtom i).val = (finsuppAtom j).val := congrArg Subtype.val hij
    have hi : Finsupp.single i (1 : ℚ) ∈ (finsuppAtom i).val := Submodule.subset_span rfl
    rw [this] at hi; exact hi
  rw [Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
  by_contra hne
  have hi := congrArg (fun f : ι →₀ ℚ ↦ f i) hr
  simp [Ne.symm hne] at hi

/-- Negative `[Nontrivial]` witness: the group-like coalgebra `ℕ →₀ ℚ` is not almost connected. -/
theorem not_isAlmostConnected_finsupp_nat_rat : ¬ IsAlmostConnected ℚ (ℕ →₀ ℚ) := by
  rw [isAlmostConnected_iff_finite_simpleSubcoalgebra]
  intro hfin
  have _ : Finite ℕ := Finite.of_injective finsuppAtom finsuppAtom_injective
  exact not_finite ℕ

/-- Separating `[Nontrivial]` witness: `Fin 2 →₀ ℚ` is almost connected (in fact finite-dimensional)
but not colocal, since it has at least two distinct simple subcoalgebras. -/
theorem isAlmostConnected_and_not_isColocal_finsupp_fin_two_rat :
    IsAlmostConnected ℚ (Fin 2 →₀ ℚ) ∧ ¬ IsColocal ℚ (Fin 2 →₀ ℚ) := by
  refine ⟨?_, fun hcoloc ↦ ?_⟩
  · rw [isAlmostConnected_def]
    have _ : Module.Finite ℚ (Fin 2 →₀ ℚ) :=
      Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin 2)).symm
    exact Module.Finite.equiv
      (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical ℚ (Fin 2 →₀ ℚ)))
  · have _ : IsLocalRing (TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)) :=
      (isColocal_iff_isLocalRing_convDual ℚ (Fin 2 →₀ ℚ)).mp hcoloc
    let e₀ : TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ) :=
      WithConv.toConv (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2))
    let e₁ : TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ) :=
      WithConv.toConv (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (1 : Fin 2))
    have hsplit : e₀ + e₁ = 1 := by
      apply WithConv.ext; ext x
      fin_cases x <;> simp [e₀, e₁, LinearMap.ofConv_one_eq_counit]
    have hmul01 : e₀ * e₁ = 0 := by
      apply WithConv.ext; ext x
      fin_cases x <;> simp [e₀, e₁, LinearMap.convMul_apply, Finsupp.comul_single]
    have hmul10 : e₁ * e₀ = 0 := by
      apply WithConv.ext; ext x
      fin_cases x <;> simp [e₀, e₁, LinearMap.convMul_apply, Finsupp.comul_single]
    have hne0 : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (by
      simpa [e₀] using LinearMap.congr_fun (congrArg WithConv.ofConv h)
        (Finsupp.single (0 : Fin 2) (1 : ℚ)))
    have hne1 : e₁ ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (by
      simpa [e₁] using LinearMap.congr_fun (congrArg WithConv.ofConv h)
        (Finsupp.single (1 : Fin 2) (1 : ℚ)))
    have hnotu0 : ¬ IsUnit e₀ := fun hu ↦ hne1 (by
      have := congrArg (hu.unit⁻¹.val * ·) hmul01
      simpa [← mul_assoc] using this)
    have hnotu1 : ¬ IsUnit e₁ := fun hu ↦ hne0 (by
      have := congrArg (hu.unit⁻¹.val * ·) hmul10
      simpa [← mul_assoc] using this)
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one hsplit).elim hnotu0 hnotu1

/-- Negative `[Nontrivial]` witness: the divided power coalgebra `DividedPower ℚ` does not have
finite coradical filtration, since its convolution dual `PowerSeries ℚ` has non-nilpotent Jacobson
radical (`X ∈ J(ℚ⟦X⟧)` and `X ^ n ≠ 0` for all `n`). -/
theorem not_hasFiniteCoradicalFiltration_dividedPower_rat :
    ¬ HasFiniteCoradicalFiltration ℚ (DividedPower ℚ) := by
  rw [hasFiniteCoradicalFiltration_iff_exists_jacobson_pow_eq_bot]
  rintro ⟨n, hn⟩
  let e := DividedPower.convDualAlgEquiv (R := ℚ)
  let x : TauCeti.ConvolutionDual ℚ (DividedPower ℚ) := e.symm (PowerSeries.X (R := ℚ))
  have hxJ : x ∈ Ring.jacobson (TauCeti.ConvolutionDual ℚ (DividedPower ℚ)) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro a
    have hconst : PowerSeries.constantCoeff (1 + e a * PowerSeries.X) = 1 := by
      simp [map_add, map_mul, PowerSeries.constantCoeff_X]
    have hu : IsUnit (1 + e a * PowerSeries.X) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hconst]; exact isUnit_one)
    simpa [x, map_add, map_one, map_mul] using hu.map e.symm.toRingHom
  have hxn0 : x ^ n = 0 := (Submodule.mem_bot _).mp (hn ▸ Ideal.pow_mem_pow hxJ n)
  have hXn0 : (PowerSeries.X (R := ℚ)) ^ n = 0 := by
    have := congrArg e hxn0
    simp [x, map_pow, map_zero] at this
  have hcoeff : PowerSeries.coeff n ((PowerSeries.X (R := ℚ)) ^ n) = 0 := by
    rw [hXn0, map_zero]
  rw [PowerSeries.coeff_X_pow_self] at hcoeff
  exact one_ne_zero hcoeff

end NegativeWitnesses

end Coalgebra
