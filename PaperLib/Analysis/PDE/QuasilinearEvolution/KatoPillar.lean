module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs

import PaperLib.Analysis.PDE.QuasilinearEvolution.LocalStability
import PaperLib.Analysis.PDE.QuasilinearEvolution.MaximalFlow

/-!
# Kato's Quasilinear Evolution Theorem and Continuation Corollaries

This module proves T.~Kato's local well-posedness, maximal-lifespan blow-up alternative, and
continuous-dependence theorem for autonomous quasilinear evolution equations on admissible Hilbert
scales (`kato_quasilinear_evolution`) under standard Lean axioms, together with ergonomic
corollaries for maximal local flows, lifespan maximality, and global continuation under
finite-horizon `Y`-norm a priori bounds.

## Main declarations

* `QuasilinearEvolution.kato_quasilinear_evolution`: Kato (1975), Theorems 6 and 7, asserting local
  existence on a positive maximal lifespan `maxTime u₀`, the `Y`-norm blow-up alternative when
  `maxTime u₀ < ⊤`, and continuous dependence of solutions in
  $C([0, T']; Y) \cap C^1([0, T']; X)$ on the initial datum `u₀ : Y`.
* `QuasilinearEvolution.exists_maximal_quasilinear_flow`: upgrades `kato_quasilinear_evolution` with
  unconditional lifespan maximality `T₁ ≤ maxTime u₀` and trajectory uniqueness
  `EqOn v (sol u₀) (lifespanIco T₁)` across all local solutions.
* `QuasilinearEvolution.exists_isQuasilinearSolutionOn_maximal`: pointwise initial-datum local
  existence, blow-up alternative, maximality, and uniqueness.
* `QuasilinearEvolution.exists_unique_global_isQuasilinearSolutionOn_of_bdd_on_finite_lifespan`:
  global existence (`T = ⊤`) and uniqueness on `[0, ∞)` when every finite-lifespan local solution is
  bounded in `Y`.
* `QuasilinearEvolution.exists_unique_global_isQuasilinearSolutionOn_of_apriori_bound`: global
  existence (`T = ⊤`) and uniqueness on `[0, ∞)` from a priori bounds on compact intervals
  `[0, T₀]`.
* `QuasilinearEvolution.exists_global_quasilinear_flow_of_apriori_bound`: global evolution flow
  `sol : Y → ℝ → Y` with global uniqueness and continuous dependence on `[0, T']` when every initial
  datum satisfies finite-horizon a priori bounds.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped ENNReal
open Set
open PaperLib.QuasilinearEvolution

namespace QuasilinearEvolution

open TauCeti.Semigroups

/-- **Kato's Quasilinear Evolution Theorem** (T.~Kato, *Quasi-linear equations of evolution, with
applications to partial differential equations*, Lecture Notes in Math., vol.~448, Springer-Verlag,
1975, pp.~25--70): given real Hilbert spaces `X` and `Y`, a continuous injective linear embedding
`ι : Y →L[ℝ] X` with dense range in `X`, a continuous linear isomorphism `S : Y ≃L[ℝ] X`, and
operators `A`, `A_Y`, `B`, `f` satisfying `IsQuasiMAccretiveOnBalls A`,
`IsRestrictedLipschitz ι A A_Y`, `IsIntertwinedCommutator ι S A B`, and `IsBiscaleLipschitz ι f`,
there exist a maximal lifespan map `maxTime : Y → ℝ≥0∞` and a trajectory map `sol : Y → ℝ → Y` such
that:
1. for every `u₀ : Y`, `0 < maxTime u₀` and `sol u₀` solves the quasilinear Cauchy problem on
   `lifespanIco (maxTime u₀)`;
2. if `maxTime u₀ < ⊤`, then `‖sol u₀ t‖` is unbounded on `lifespanIco (maxTime u₀)`;
3. for every compact subinterval `[0, T'] ⊆ lifespanIco (maxTime u₀)`, nearby initial data `v₀` in
   `Y` have lifespan exceeding `T'` and converge to `sol u₀` uniformly on `[0, T']` in `Y` together
   with their `X`-valued time derivatives. -/
theorem kato_quasilinear_evolution
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f) :
    ∃ (maxTime : Y → ℝ≥0∞) (sol : Y → ℝ → Y),
      (∀ u₀ : Y, 0 < maxTime u₀ ∧
        IsQuasilinearSolutionOn ι A_Y f u₀ (maxTime u₀) (sol u₀)) ∧
      (∀ u₀ : Y, maxTime u₀ < ⊤ →
        ∀ M : ℝ, ∃ t : lifespanIco (maxTime u₀), M < ‖sol u₀ t.val‖) ∧
      (∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' → ENNReal.ofReal T' < maxTime u₀ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
            ENNReal.ofReal T' < maxTime v₀ ∧
            ∀ t ∈ Icc 0 T',
              max ‖sol v₀ t - sol u₀ t‖
                ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
                  (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε) :=
  kato_global_flow_of_local_wellposed hι_inj hA1 hA2 hA4
    fun _ hr ↦ kato_local_wellposed hι_inj hι_dense S hA1 hA2 hA3 hA4 hr

section KatoPillar

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Maximal Quasilinear Evolution Flow**: combines Kato's local existence, blow-up alternative,
and continuous dependence with unconditional lifespan maximality `T₁ ≤ maxTime u₀` and trajectory
agreement `EqOn v (sol u₀) (lifespanIco T₁)` across all local solutions. -/
theorem exists_maximal_quasilinear_flow
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f) :
    ∃ (maxTime : Y → ℝ≥0∞) (sol : Y → ℝ → Y),
      (∀ u₀ : Y, 0 < maxTime u₀ ∧
        IsQuasilinearSolutionOn ι A_Y f u₀ (maxTime u₀) (sol u₀)) ∧
      (∀ u₀ : Y, maxTime u₀ < ⊤ →
        ∀ M : ℝ, ∃ t ∈ lifespanIco (maxTime u₀), M < ‖sol u₀ t‖) ∧
      (∀ (u₀ : Y) (T₁ : ℝ≥0∞) (v : ℝ → Y),
        IsQuasilinearSolutionOn ι A_Y f u₀ T₁ v →
          T₁ ≤ maxTime u₀ ∧ EqOn v (sol u₀) (lifespanIco T₁)) ∧
      (∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' → ENNReal.ofReal T' < maxTime u₀ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
            ENNReal.ofReal T' < maxTime v₀ ∧
            ∀ t ∈ Icc 0 T',
              ‖sol v₀ t - sol u₀ t‖ < ε ∧
              ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
                (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε) := by
  obtain ⟨maxTime, sol, hsol, hblowup, hcont⟩ :=
    kato_quasilinear_evolution hι_inj hι_dense S hA1 hA2 hA3 hA4
  have hblowup' : ∀ u₀ : Y, maxTime u₀ < ⊤ →
      ∀ M : ℝ, ∃ t ∈ lifespanIco (maxTime u₀), M < ‖sol u₀ t‖ :=
    fun u₀ hfin M ↦ let ⟨⟨t, ht⟩, hgt⟩ := hblowup u₀ hfin M; ⟨t, ht, hgt⟩
  have hcont' : ∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' → ENNReal.ofReal T' < maxTime u₀ →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
          ENNReal.ofReal T' < maxTime v₀ ∧
          ∀ t ∈ Icc 0 T',
            ‖sol v₀ t - sol u₀ t‖ < ε ∧
            ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
              (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε :=
    fun u₀ T' hT'0 hT' ε hε ↦
      let ⟨δ, hδ, hv⟩ := hcont u₀ T' hT'0 hT' ε hε
      ⟨δ, hδ, fun v₀ hv₀ ↦
        ⟨(hv v₀ hv₀).1, fun t ht ↦ max_lt_iff.mp ((hv v₀ hv₀).2 t ht)⟩⟩
  refine ⟨maxTime, sol, hsol, hblowup', fun u₀ T₁ v hv ↦ ?_, hcont'⟩
  have hle : T₁ ≤ maxTime u₀ := by
    by_contra hlt
    push Not at hlt
    have hfin : maxTime u₀ < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨T', _, hmax_lt, hT'_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hsub_v : Icc 0 T' ⊆ lifespanIco T₁ := Icc_subset_lifespanIco hT'_lt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn.mono hsub_v)
    have heq := eqOn_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 (hsol u₀).2 hv
    rw [min_eq_left hlt.le] at heq
    obtain ⟨t, ht_mem, hgt⟩ := hblowup' u₀ hfin M
    have ht_Icc : t ∈ Icc 0 T' := by
      rw [mem_lifespanIco] at ht_mem
      refine ⟨ht_mem.1, ?_⟩
      by_contra hgt_T'
      push Not at hgt_T'
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hgt_T'.le) (ht_mem.2.trans hmax_lt)
    have hbound : ‖sol u₀ t‖ ≤ M := by
      rw [heq ht_mem]
      exact hM t ht_Icc
    linarith
  have heq := eqOn_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hv (hsol u₀).2
  rw [min_eq_left hle] at heq
  exact ⟨hle, heq⟩

/-- **Maximal Local Well-Posedness for a Given Initial Datum**: for each `u₀ : Y`, there exist a
maximal horizon `T_max > 0` and a trajectory `u` solving the quasilinear Cauchy problem on
`lifespanIco T_max`, obeying the `Y`-norm blow-up alternative when `T_max < ⊤`, and dominating every
local solution starting at `u₀`. -/
theorem exists_isQuasilinearSolutionOn_maximal
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f) (u₀ : Y) :
    ∃ (T_max : ℝ≥0∞) (u : ℝ → Y),
      0 < T_max ∧
      IsQuasilinearSolutionOn ι A_Y f u₀ T_max u ∧
      (T_max < ⊤ → ∀ M : ℝ, ∃ t ∈ lifespanIco T_max, M < ‖u t‖) ∧
      (∀ (T₁ : ℝ≥0∞) (v : ℝ → Y),
        IsQuasilinearSolutionOn ι A_Y f u₀ T₁ v →
          T₁ ≤ T_max ∧ EqOn v u (lifespanIco T₁)) := by
  obtain ⟨maxTime, sol, hsol, hblowup, hmax, _⟩ :=
    exists_maximal_quasilinear_flow hι_inj hι_dense S hA1 hA2 hA3 hA4
  exact ⟨maxTime u₀, sol u₀, (hsol u₀).1, (hsol u₀).2, hblowup u₀, hmax u₀⟩

/-- **Global Well-Posedness from Boundedness on Finite Open Lifespans**: if every local solution `u`
on a finite positive lifespan `0 < T < ⊤` starting at `u₀` is bounded in `Y`, then there exists a
unique global (`T = ⊤`) solution on `[0, ∞)` starting at `u₀`. -/
theorem exists_unique_global_isQuasilinearSolutionOn_of_bdd_on_finite_lifespan
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f) {u₀ : Y}
    (hbdd : ∀ (T : ℝ≥0∞) (u : ℝ → Y), 0 < T → T < ⊤ →
      IsQuasilinearSolutionOn ι A_Y f u₀ T u → ∃ M : ℝ, ∀ t ∈ lifespanIco T, ‖u t‖ ≤ M) :
    ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ u ∧
      ∀ v : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ v → EqOn v u (Ici 0) := by
  obtain ⟨T_max, u, hpos, hu, hblowup, hmax⟩ :=
    exists_isQuasilinearSolutionOn_maximal hι_inj hι_dense S hA1 hA2 hA3 hA4 u₀
  have htop : T_max = ⊤ := by
    by_contra hne
    have hfin : T_max < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨M, hM⟩ := hbdd T_max u hpos hfin hu
    obtain ⟨t, ht_mem, hgt⟩ := hblowup hfin M
    linarith [hM t ht_mem]
  subst htop
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have heq := (hmax ⊤ v hv).2
  rwa [lifespanIco_top] at heq

/-- **Global Well-Posedness Under Finite-Horizon A Priori Bounds**: if for every finite time horizon
`T₀ > 0` there exists an a priori bound `M` controlling `‖u t‖` for all `t ≤ T₀` across all local
solutions `u` starting at `u₀`, then there exists a global (`T = ⊤`) solution on `[0, ∞)` unique on
`Set.Ici 0`. -/
theorem exists_unique_global_isQuasilinearSolutionOn_of_apriori_bound
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f) {u₀ : Y}
    (hapriori : ∀ T₀ : ℝ, 0 < T₀ → ∃ M : ℝ,
      ∀ (T : ℝ≥0∞) (u : ℝ → Y), IsQuasilinearSolutionOn ι A_Y f u₀ T u →
        ∀ t ∈ lifespanIco T, t ≤ T₀ → ‖u t‖ ≤ M) :
    ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ u ∧
      ∀ v : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ v → EqOn v u (Ici 0) := by
  refine exists_unique_global_isQuasilinearSolutionOn_of_bdd_on_finite_lifespan hι_inj hι_dense S
    hA1 hA2 hA3 hA4 fun T u _ hT_lt hu ↦ ?_
  obtain ⟨T₀, _, hTT₀, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT_lt
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨M, hM⟩ := hapriori T₁ hT₁_pos
  refine ⟨M, fun t ht ↦ hM T u hu t ht ?_⟩
  rw [mem_lifespanIco] at ht
  have ht_lt_T₁ : ENNReal.ofReal t < ENNReal.ofReal T₁ :=
    (ht.2.trans hTT₀).trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hgt.le) ht_lt_T₁

/-- **Global Quasilinear Evolution Flow Under Finite-Horizon A Priori Bounds**: if every initial
datum `u₀ : Y` satisfies a finite-horizon `Y`-norm a priori bound, then there exists a global flow
`sol : Y → ℝ → Y` solving the quasilinear Cauchy problem on `[0, ∞)` for every `u₀ : Y`, unique on
`[0, ∞)`, and depending continuously on initial data in `C([0, T']; Y) ∩ C^1([0, T']; X)` for every
`T' ≥ 0`. -/
theorem exists_global_quasilinear_flow_of_apriori_bound
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B)
    (hA4 : IsBiscaleLipschitz ι f)
    (hapriori : ∀ (u₀ : Y) (T₀ : ℝ), 0 < T₀ → ∃ M : ℝ,
      ∀ (T : ℝ≥0∞) (u : ℝ → Y), IsQuasilinearSolutionOn ι A_Y f u₀ T u →
        ∀ t ∈ lifespanIco T, t ≤ T₀ → ‖u t‖ ≤ M) :
    ∃ sol : Y → ℝ → Y,
      (∀ u₀ : Y, IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ (sol u₀)) ∧
      (∀ (u₀ : Y) (v : ℝ → Y),
        IsQuasilinearSolutionOn ι A_Y f u₀ ⊤ v → EqOn v (sol u₀) (Ici 0)) ∧
      (∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
            ∀ t ∈ Icc 0 T',
              ‖sol v₀ t - sol u₀ t‖ < ε ∧
              ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
                (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε) := by
  obtain ⟨maxTime, sol, hsol, hblowup, hmax, hcont⟩ :=
    exists_maximal_quasilinear_flow hι_inj hι_dense S hA1 hA2 hA3 hA4
  have htop : ∀ u₀ : Y, maxTime u₀ = ⊤ := fun u₀ ↦ by
    by_contra hne
    have hfin : maxTime u₀ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨T₀, _, hTT₀, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hfin
    let T₁ : ℝ := max T₀ 1
    obtain ⟨M, hM⟩ := hapriori u₀ T₁ (lt_of_lt_of_le one_pos (le_max_right _ _))
    obtain ⟨t, ht_mem, hgt⟩ := hblowup u₀ hfin M
    have ht_le : t ≤ T₁ := by
      rw [mem_lifespanIco] at ht_mem
      have ht_lt : ENNReal.ofReal t < ENNReal.ofReal T₁ :=
        (ht_mem.2.trans hTT₀).trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      by_contra hgt'
      push Not at hgt'
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hgt'.le) ht_lt
    linarith [hM (maxTime u₀) (sol u₀) (hsol u₀).2 t ht_mem ht_le]
  refine ⟨sol, fun u₀ ↦ htop u₀ ▸ (hsol u₀).2, fun u₀ v hv ↦ ?_, fun u₀ T' hT'0 ε hε ↦ ?_⟩
  · have heq := (hmax u₀ ⊤ v hv).2
    rwa [lifespanIco_top] at heq
  · obtain ⟨δ, hδ, hδ_spec⟩ :=
      hcont u₀ T' hT'0 (by rw [htop u₀]; exact ENNReal.ofReal_lt_top) ε hε
    exact ⟨δ, hδ, fun v₀ hv₀ ↦ (hδ_spec v₀ hv₀).2⟩

end KatoPillar

end QuasilinearEvolution

end
