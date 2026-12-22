module

public import PaperLib.LinearAlgebra.LinearSet.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# $(a, b)$-Evasive Subspaces, $h$-Scattered Subspaces, and Field Reduction

This module develops the coordinate-free theory of $(a, b)$-evasive subspaces, $h$-scattered
subspaces, and finite-field reduction in projective spaces $\mathbb{P}_E(V)$ for a field
extension $E / F$ and an $E$-vector space $V$ with `[IsScalarTower F E V]`:

1. **$(a, b)$-Evasive subspaces (`Projectivization.IsEvasive`)**:
   an $F$-subspace $U \le V$ is $(a, b)$-evasive if $\mathrm{span}_E(U) = \top$ and every
   finite-dimensional $a$-dimensional $E$-subspace $W \le V$ meets $U$ in a finite-dimensional
   $F$-subspace satisfying $\dim_F(W \cap U) \le b$. We establish `isEvasive_def`, `isEvasive_iff`,
   `isEvasive_iff_finrank_span`, `IsEvasive.span_eq_top`, `IsEvasive.finite_inf`,
   `IsEvasive.finrank_inf_le`, right monotonicity `IsEvasive.mono_right`, left anti-monotonicity
   `IsEvasive.anti_left` in finite dimensions, and $E$-linear isomorphism invariance
   `IsEvasive.map_linearEquiv` / `isEvasive_map_linearEquiv_iff`.
2. **$h$-Scattered subspaces (`Projectivization.IsHScattered`)**:
   an $F$-subspace $U \le V$ is $h$-scattered if it is $(h, h)$-evasive (`IsEvasive E h h U`).
   We prove the weight-$1$ characterization `isHScattered_one_iff_linearSetWeight_le_one` (and
   `isHScattered_one_iff_linearSetWeight_eq_one`) via `Projectivization.linearSetWeight`, the
   dimension lower bound `IsHScattered.finrank_le_finrank` ($\dim_E V \le \dim_F U$), and the key
   span rigidity theorem `IsHScattered.finrank_span_eq` showing that every $h$-dimensional
   $F$-subspace $X \le U$ spans an $h$-dimensional $E$-subspace satisfying
   $\mathrm{span}_E(X) \cap U = X$.
3. **Field-reduction infrastructure (`Projectivization.fieldReductionEquiv`,
   `Projectivization.fieldReductionSubmodule`)**:
   explicit coordinate flattening `(Fin r → E) ≃ₗ[F] (Fin (r * k) → F)` along an $F$-basis
   `b : Module.Basis (Fin k) F E`, together with submodule transport
   `fieldReductionSubmodule ψ A = (A.restrictScalars F).map ψ.toLinearMap` along any $F$-linear
   equivalence `ψ : V ≃ₗ[F] W`: injectivity, lattice compatibility, dimension multiplication
   `dim_F(ψ(A)) = [E : F] · dim_E(A)`, intersection dimension formulas, and equivalence with
   evasiveness / $h$-scatteredness.
4. **Standard $F$-subgeometry and concrete witnesses (`Projectivization.stdFieldSubspace`)**:
   the canonical $F$-subgeometry `stdFieldSubspace F E r ≤ (Fin r → E)` of $F$-rational vectors,
   its dimension `finrank_stdFieldSubspace`, its universal $h$-scatteredness
   `isHScattered_stdFieldSubspace`, and positive/negative witnesses on `GaloisField 2 2` over
   `ZMod 2` in dimension `r = 3`.

## Main declarations

* `Projectivization.IsEvasive`, `Projectivization.isEvasive_iff_finrank_span`,
  `Projectivization.IsEvasive.mono_right`, `Projectivization.IsEvasive.anti_left`,
  `Projectivization.IsEvasive.map_linearEquiv`
* `Projectivization.IsHScattered`,
  `Projectivization.isHScattered_one_iff_linearSetWeight_le_one`,
  `Projectivization.IsHScattered.finrank_le_finrank`,
  `Projectivization.IsHScattered.finrank_span_eq`
* `Projectivization.fieldReductionEquiv`, `Projectivization.fieldReductionSubmodule`,
  `Projectivization.fieldReductionSubmodule_injective`,
  `Projectivization.finrank_fieldReductionSubmodule`,
  `Projectivization.fieldReductionSubmodule_inf`,
  `Projectivization.finrank_fieldReductionSubmodule_inf`,
  `Projectivization.finrank_fieldReductionSubmodule_inf_sub`
* `Projectivization.stdFieldSubspace`, `Projectivization.finrank_stdFieldSubspace`,
  `Projectivization.isHScattered_stdFieldSubspace`

## References

* Gianira N. Alfarano, Alessandro Neri, Beatrice Toesca, *Combinatorial constructions of
  Schubert subspace codes*, arXiv:2607.07479 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. $(a, b)$-Evasive Subspaces -/

/-- An $F$-subspace $U \le V$ is $(a, b)$-evasive over $E$ if $\mathrm{span}_E(U) = \top$ and
every finite-dimensional $a$-dimensional $E$-subspace $W \le V$ meets $U$ in a finite-dimensional
$F$-subspace of dimension at most $b$. -/
def IsEvasive (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (a b : ℕ) (U : Submodule F V) : Prop :=
  Submodule.span E (U : Set V) = ⊤ ∧
    ∀ W : Submodule E V, Module.Finite E W → Module.finrank E W = a →
      Module.Finite F ↥((W.restrictScalars F) ⊓ U) ∧
        Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ b

section Evasive

variable {F E V V' : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup V'] [Module F V'] [Module E V'] [IsScalarTower F E V']

/-- Definitional unfolding of `Projectivization.IsEvasive`. -/
theorem isEvasive_def (a b : ℕ) (U : Submodule F V) :
    IsEvasive E a b U =
      (Submodule.span E (U : Set V) = ⊤ ∧
        ∀ W : Submodule E V, Module.Finite E W → Module.finrank E W = a →
          Module.Finite F ↥((W.restrictScalars F) ⊓ U) ∧
            Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ b) := rfl

/-- Characterization of `Projectivization.IsEvasive`. -/
@[simp, grind =]
theorem isEvasive_iff {a b : ℕ} {U : Submodule F V} :
    IsEvasive E a b U ↔
      Submodule.span E (U : Set V) = ⊤ ∧
        ∀ W : Submodule E V, Module.Finite E W → Module.finrank E W = a →
          Module.Finite F ↥((W.restrictScalars F) ⊓ U) ∧
            Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ b := Iff.rfl

/-- When `V` is finite-dimensional over `E` and `U` is finite-dimensional over `F`,
`IsEvasive E a b U` simplifies to `Module.finrank E (Submodule.span E (U : Set V)) =
Module.finrank E V` together with the intersection bound on all $a$-dimensional $E$-subspaces. -/
theorem isEvasive_iff_finrank_span [FiniteDimensional E V] {a b : ℕ} {U : Submodule F V}
    [Module.Finite F U] :
    IsEvasive E a b U ↔
      Module.finrank E (Submodule.span E (U : Set V)) = Module.finrank E V ∧
        ∀ W : Submodule E V, Module.finrank E W = a →
          Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ b := by
  rw [isEvasive_iff]
  refine and_congr ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩ ?_
  constructor
  · intro h W hW
    exact (h W inferInstance hW).2
  · intro h W _ hW
    have hfin : Module.Finite F ↥((W.restrictScalars F) ⊓ U) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    exact ⟨hfin, h W hW⟩

/-- An $(a, b)$-evasive $F$-subspace $U \le V$ spans $V$ over $E$. -/
theorem IsEvasive.span_eq_top {a b : ℕ} {U : Submodule F V}
    (h : IsEvasive E a b U) : Submodule.span E (U : Set V) = ⊤ := h.1

/-- An $(a, b)$-evasive $F$-subspace $U \le V$ meets every finite-dimensional $a$-dimensional
$E$-subspace $W$ in a finite-dimensional $F$-subspace. -/
theorem IsEvasive.finite_inf {a b : ℕ} {U : Submodule F V}
    (h : IsEvasive E a b U) {W : Submodule E V} [hWf : Module.Finite E W]
    (hW : Module.finrank E W = a) :
    Module.Finite F ↥((W.restrictScalars F) ⊓ U) := (h.2 W hWf hW).1

/-- An $(a, b)$-evasive $F$-subspace $U \le V$ meets every finite-dimensional $a$-dimensional
$E$-subspace $W$ in $F$-dimension at most $b$. -/
theorem IsEvasive.finrank_inf_le {a b : ℕ} {U : Submodule F V}
    (h : IsEvasive E a b U) {W : Submodule E V} [hWf : Module.Finite E W]
    (hW : Module.finrank E W = a) :
    Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ b := (h.2 W hWf hW).2

/-- Right monotonicity of $(a, b)$-evasiveness: if $U$ is $(a, b_1)$-evasive and $b_1 \le b_2$,
then $U$ is $(a, b_2)$-evasive. -/
theorem IsEvasive.mono_right {a b₁ b₂ : ℕ} {U : Submodule F V}
    (h : IsEvasive E a b₁ U) (hb : b₁ ≤ b₂) : IsEvasive E a b₂ U :=
  ⟨h.1, fun W hWf hW ↦ ⟨(h.2 W hWf hW).1, (h.2 W hWf hW).2.trans hb⟩⟩

private lemma exists_le_submodule_finrank_eq [FiniteDimensional E V]
    (W₁ : Submodule E V) {a₂ : ℕ}
    (h12 : Module.finrank E W₁ ≤ a₂) (ha₂ : a₂ ≤ Module.finrank E V) :
    ∃ W₂ : Submodule E V, W₁ ≤ W₂ ∧ Module.finrank E W₂ = a₂ := by
  obtain ⟨W₂, hdim, hinf⟩ :=
    Submodule.exists_finrank_eq_add_and_inf_eq W₁ W₁ le_rfl
      (d := a₂ - Module.finrank E W₁) (by omega)
  exact ⟨W₂, inf_eq_right.mp hinf, by rw [hdim, Nat.add_sub_of_le h12]⟩

/-- Left anti-monotonicity of $(a, b)$-evasiveness in finite dimensions: if $U$ is finite over
$F$ and $(a_2, b)$-evasive with $a_1 \le a_2 \le \dim_E V$, then $U$ is $(a_1, b)$-evasive. -/
theorem IsEvasive.anti_left [FiniteDimensional E V] {a₁ a₂ b : ℕ} {U : Submodule F V}
    [Module.Finite F U] (h : IsEvasive E a₂ b U)
    (ha : a₁ ≤ a₂) (ha₂ : a₂ ≤ Module.finrank E V) : IsEvasive E a₁ b U := by
  refine ⟨h.1, fun W₁ _ hW₁ ↦ ?_⟩
  obtain ⟨W₂, hW₁W₂, hW₂⟩ := exists_le_submodule_finrank_eq W₁ (hW₁ ▸ ha) ha₂
  have hfin₁ : Module.Finite F ↥((W₁.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have _ : Module.Finite F ↥((W₂.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have hle : (W₁.restrictScalars F) ⊓ U ≤ (W₂.restrictScalars F) ⊓ U :=
    inf_le_inf_right U (fun _ hv ↦ hW₁W₂ hv)
  exact ⟨hfin₁, (Submodule.finrank_mono hle).trans (h.finrank_inf_le hW₂)⟩

/-- Transport of `IsEvasive` along an $E$-linear equivalence `e : V ≃ₗ[E] V'`. -/
theorem IsEvasive.map_linearEquiv (e : V ≃ₗ[E] V') {a b : ℕ} {U : Submodule F V}
    (h : IsEvasive E a b U) :
    IsEvasive E a b (U.map (e.restrictScalars F).toLinearMap) := by
  refine ⟨?_, fun W' hW'f hW' ↦ ?_⟩
  · have himg : ((U.map (e.restrictScalars F).toLinearMap : Submodule F V') : Set V') =
        e.toLinearMap '' (U : Set V) := by
      ext v'; simp
    rw [himg, ← Submodule.map_span, h.1, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  · let W : Submodule E V := W'.map e.symm.toLinearMap
    have hWf : Module.Finite E W := Module.Finite.map W' e.symm.toLinearMap
    have hW : Module.finrank E W = a := by
      rw [← hW']; exact LinearEquiv.finrank_map_eq e.symm W'
    have hsub : (W'.restrictScalars F) ⊓ U.map (e.restrictScalars F).toLinearMap =
        ((W.restrictScalars F) ⊓ U).map (e.restrictScalars F).toLinearMap := by
      ext v'
      simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_map,
        LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, W]
      refine ⟨fun ⟨hv'W', v, hvU, hve⟩ ↦ ⟨v, ⟨⟨v', hv'W', ?_⟩, hvU⟩, hve⟩, ?_⟩
      · rw [← hve, e.symm_apply_apply]
      · rintro ⟨v, ⟨⟨w', hw'W', hw'v⟩, hvU⟩, hve⟩
        refine ⟨?_, v, hvU, hve⟩
        have hv'w' : v' = w' := by rw [← hve, ← hw'v, e.apply_symm_apply]
        exact hv'w' ▸ hw'W'
    obtain ⟨hfinW, hleW⟩ := h.2 W hWf hW
    rw [hsub]
    refine ⟨Module.Finite.map _ (e.restrictScalars F).toLinearMap, ?_⟩
    rw [LinearEquiv.finrank_map_eq (e.restrictScalars F)]
    exact hleW

/-- Invariance of `IsEvasive` under an $E$-linear equivalence `e : V ≃ₗ[E] V'`. -/
theorem isEvasive_map_linearEquiv_iff (e : V ≃ₗ[E] V') {a b : ℕ} {U : Submodule F V} :
    IsEvasive E a b (U.map (e.restrictScalars F).toLinearMap) ↔ IsEvasive E a b U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  have hcomp : (U.map (e.restrictScalars F).toLinearMap).map
      (e.symm.restrictScalars F).toLinearMap = U := by
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    exact ⟨fun ⟨_, ⟨v', hv', rfl⟩, h⟩ ↦ by rwa [← h, e.symm_apply_apply],
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  rwa [hcomp] at h'

end Evasive

/-! ### 2. $h$-Scattered Subspaces -/

/-- An $F$-subspace $U \le V$ is $h$-scattered over $E$ if it is $(h, h)$-evasive, i.e.,
$\mathrm{span}_E(U) = \top$ and every finite-dimensional $h$-dimensional $E$-subspace $W \le V$
meets $U$ in a finite-dimensional $F$-subspace of dimension at most $h$. -/
def IsHScattered (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (h : ℕ) (U : Submodule F V) : Prop :=
  IsEvasive E h h U

section HScattered

variable {F E V V' : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup V'] [Module F V'] [Module E V'] [IsScalarTower F E V']

/-- Definitional unfolding of `Projectivization.IsHScattered`. -/
theorem isHScattered_def (h : ℕ) (U : Submodule F V) :
    IsHScattered E h U = IsEvasive E h h U := rfl

/-- Characterization of `Projectivization.IsHScattered`. -/
@[simp, grind =]
theorem isHScattered_iff {h : ℕ} {U : Submodule F V} :
    IsHScattered E h U ↔
      Submodule.span E (U : Set V) = ⊤ ∧
        ∀ W : Submodule E V, Module.Finite E W → Module.finrank E W = h →
          Module.Finite F ↥((W.restrictScalars F) ⊓ U) ∧
            Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ h := Iff.rfl

/-- View an `IsHScattered E h U` hypothesis as `IsEvasive E h h U`. -/
theorem IsHScattered.isEvasive {h : ℕ} {U : Submodule F V}
    (hU : IsHScattered E h U) : IsEvasive E h h U := hU

/-- An $h$-scattered $F$-subspace $U \le V$ spans $V$ over $E$. -/
theorem IsHScattered.span_eq_top {h : ℕ} {U : Submodule F V}
    (hU : IsHScattered E h U) : Submodule.span E (U : Set V) = ⊤ := hU.1

/-- An $h$-scattered $F$-subspace $U \le V$ meets every finite-dimensional $h$-dimensional
$E$-subspace $W$ in a finite-dimensional $F$-subspace. -/
theorem IsHScattered.finite_inf {h : ℕ} {U : Submodule F V}
    (hU : IsHScattered E h U) {W : Submodule E V} [hWf : Module.Finite E W]
    (hW : Module.finrank E W = h) :
    Module.Finite F ↥((W.restrictScalars F) ⊓ U) := (hU.2 W hWf hW).1

/-- An $h$-scattered $F$-subspace $U \le V$ meets every finite-dimensional $h$-dimensional
$E$-subspace $W$ in $F$-dimension at most $h$. -/
theorem IsHScattered.finrank_inf_le {h : ℕ} {U : Submodule F V}
    (hU : IsHScattered E h U) {W : Submodule E V} [hWf : Module.Finite E W]
    (hW : Module.finrank E W = h) :
    Module.finrank F ↥((W.restrictScalars F) ⊓ U) ≤ h := (hU.2 W hWf hW).2

/-- Transport of `IsHScattered` along an $E$-linear equivalence `e : V ≃ₗ[E] V'`. -/
theorem IsHScattered.map_linearEquiv (e : V ≃ₗ[E] V') {h : ℕ} {U : Submodule F V}
    (hU : IsHScattered E h U) :
    IsHScattered E h (U.map (e.restrictScalars F).toLinearMap) :=
  IsEvasive.map_linearEquiv e hU

/-- Invariance of `IsHScattered` under an $E$-linear equivalence `e : V ≃ₗ[E] V'`. -/
theorem isHScattered_map_linearEquiv_iff (e : V ≃ₗ[E] V') {h : ℕ} {U : Submodule F V} :
    IsHScattered E h (U.map (e.restrictScalars F).toLinearMap) ↔ IsHScattered E h U :=
  isEvasive_map_linearEquiv_iff e

/-- When `U` is finite-dimensional over `F`, `1`-scatteredness of `U` is equivalent to all
projective points having `linearSetWeight E U P ≤ 1` (together with $\mathrm{span}_E(U) = \top$). -/
theorem isHScattered_one_iff_linearSetWeight_le_one {U : Submodule F V} [Module.Finite F U] :
    IsHScattered E 1 U ↔
      Submodule.span E (U : Set V) = ⊤ ∧ ∀ P : ℙ E V, linearSetWeight E U P ≤ 1 := by
  rw [isHScattered_iff]
  refine and_congr_right fun _ ↦ ⟨fun h P ↦ ?_, fun h W _ hW ↦ ?_⟩
  · rw [linearSetWeight_def]
    have hfinP : Module.Finite E P.submodule :=
      Module.finite_of_finrank_pos (by rw [P.finrank_submodule]; exact zero_lt_one)
    exact (h P.submodule hfinP P.finrank_submodule).2
  · have hfin : Module.Finite F ↥((W.restrictScalars F) ⊓ U) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    refine ⟨hfin, ?_⟩
    rw [← submodule_mk'' W hW, ← linearSetWeight_def]
    exact h (mk'' W hW)

/-- When `U` is finite-dimensional over `F`, `U` is `1`-scattered iff $\mathrm{span}_E(U) = \top$
and every point of `linearSet E U` has weight `1`. -/
theorem isHScattered_one_iff_linearSetWeight_eq_one {U : Submodule F V} [Module.Finite F U] :
    IsHScattered E 1 U ↔
      Submodule.span E (U : Set V) = ⊤ ∧ ∀ P ∈ linearSet E U, linearSetWeight E U P = 1 := by
  rw [isHScattered_one_iff_linearSetWeight_le_one]
  refine and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h P ↦ ?_⟩
  · have hpos := (linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
    exact le_antisymm (h P) hpos
  · by_cases hP : P ∈ linearSet E U
    · exact (h P hP).le
    · rw [(linearSetWeight_eq_zero_iff_notMem U P).mpr hP]; exact Nat.zero_le 1

/-- Any finite-dimensional $F$-subspace $U \le V$ spanning $V$ over $E$ (in particular any
$h$-scattered $F$-subspace) satisfies $\dim_E V \le \dim_F U$. -/
theorem IsHScattered.finrank_le_finrank {h : ℕ} {U : Submodule F V} [Module.Finite F U]
    (hU : IsHScattered E h U) :
    Module.finrank E V ≤ Module.finrank F U := by
  let b := Module.finBasis F U
  let v : Fin (Module.finrank F U) → V := fun i ↦ (b i : V)
  have hspan : Submodule.span E (Set.range v) = ⊤ := by
    rw [← hU.span_eq_top]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (b i).property
    · intro u hu
      have hrepr : (⟨u, hu⟩ : U) = ∑ i, b.repr ⟨u, hu⟩ i • b i :=
        (b.sum_equivFun ⟨u, hu⟩).symm
      have hu_eq : u = ∑ i, algebraMap F E (b.repr ⟨u, hu⟩ i) • v i := by
        have hval := congrArg Subtype.val hrepr
        rw [Submodule.coe_sum] at hval
        simpa only [v, SetLike.val_smul, algebraMap_smul] using hval
      rw [hu_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  simpa using finrank_le_of_span_eq_top hspan

/-- **Key span lemma for $h$-scattered subspaces**: if `U` is $h$-scattered and finite-dimensional
over `F` with `h ≤ Module.finrank E V`, then every $h$-dimensional $F$-subspace `X ≤ U` spans an
$h$-dimensional $E$-subspace `Submodule.span E (X : Set V)` whose intersection with `U` is
precisely `X`. -/
theorem IsHScattered.finrank_span_eq [FiniteDimensional E V] {h : ℕ}
    {U : Submodule F V} [Module.Finite F U] (hU : IsHScattered E h U)
    (hhV : h ≤ Module.finrank E V) {X : Submodule F V} (hXU : X ≤ U)
    (hX : Module.finrank F X = h) :
    Module.finrank E (Submodule.span E (X : Set V)) = h ∧
      (Submodule.span E (X : Set V)).restrictScalars F ⊓ U = X := by
  let W₀ : Submodule E V := Submodule.span E (X : Set V)
  have _ : Module.Finite F X :=
    Module.Finite.of_injective (Submodule.inclusion hXU) (Submodule.inclusion_injective hXU)
  have hW₀_le : Module.finrank E W₀ ≤ h := by
    let bX := Module.finBasis F X
    let vX : Fin (Module.finrank F X) → V := fun i ↦ (bX i : V)
    have hW₀_eq : W₀ = Submodule.span E (Set.range vX) := by
      refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
        (Submodule.span_le.mpr ?_)
      · have hrepr : (⟨x, hx⟩ : X) = ∑ i, bX.repr ⟨x, hx⟩ i • bX i :=
          (bX.sum_equivFun ⟨x, hx⟩).symm
        have hx_eq : x = ∑ i, algebraMap F E (bX.repr ⟨x, hx⟩ i) • vX i := by
          have hval := congrArg Subtype.val hrepr
          rw [Submodule.coe_sum] at hval
          simpa only [vX, SetLike.val_smul, algebraMap_smul] using hval
        rw [hx_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (bX i).property
    rw [hW₀_eq, ← hX]
    exact (finrank_range_le_card (R := E) vX).trans_eq (Fintype.card_fin _)
  obtain ⟨W, hW₀W, hW⟩ := exists_le_submodule_finrank_eq W₀ hW₀_le hhV
  have hX_le_W : X ≤ (W.restrictScalars F) ⊓ U :=
    le_inf (fun _ hx ↦ hW₀W (Submodule.subset_span hx)) hXU
  have _ : Module.Finite F ↥((W.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have hinf_W : (W.restrictScalars F) ⊓ U = X :=
    (Submodule.eq_of_le_of_finrank_eq hX_le_W
      (le_antisymm (hX ▸ Submodule.finrank_mono hX_le_W)
        (by rw [hX]; exact hU.finrank_inf_le hW))).symm
  have hinf_W₀ : (W₀.restrictScalars F) ⊓ U = X :=
    le_antisymm (hinf_W ▸ inf_le_inf_right U (fun _ hv ↦ hW₀W hv))
      (le_inf (fun _ hx ↦ Submodule.subset_span hx) hXU)
  refine ⟨?_, hinf_W₀⟩
  refine le_antisymm hW₀_le ?_
  by_contra hlt
  push Not at hlt
  have hW₀_ne_top : W₀ ≠ ⊤ := by
    intro htop
    have hlt' : Module.finrank E W₀ < h := hlt
    rw [htop, finrank_top] at hlt'
    omega
  have hnot_le : ¬ (U : Set V) ⊆ W₀ := fun hsub ↦
    hW₀_ne_top (top_le_iff.mp (hU.span_eq_top ▸ Submodule.span_le.mpr hsub))
  obtain ⟨u, huU, huW₀⟩ := Set.not_subset.mp hnot_le
  let W₁ : Submodule E V := W₀ ⊔ E ∙ u
  have hW₁_dim : Module.finrank E W₁ = Module.finrank E W₀ + 1 :=
    Submodule.finrank_sup_span_singleton huW₀
  obtain ⟨W', hW₁W', hW'⟩ :=
    exists_le_submodule_finrank_eq W₁ (by rw [hW₁_dim]; exact hlt) hhV
  have hX_lt : X < (W'.restrictScalars F) ⊓ U := by
    refine lt_of_le_of_ne
      (le_inf (fun _ hx ↦ hW₁W' (Submodule.mem_sup_left (Submodule.subset_span hx))) hXU)
      fun heq ↦ huW₀ ?_
    have hu_mem : u ∈ (W'.restrictScalars F) ⊓ U :=
      ⟨hW₁W' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)), huU⟩
    rw [← heq] at hu_mem
    exact Submodule.subset_span hu_mem
  have _ : Module.Finite F ↥((W'.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have hstrict := Submodule.finrank_lt_finrank_of_lt hX_lt
  have hle := hU.finrank_inf_le hW'
  omega

end HScattered

/-! ### 3. Finite-Field Reduction Infrastructure -/

section FieldReductionEquiv

variable {F E : Type*} [Semiring F] [AddCommMonoid E] [Module F E]

/-- Coordinate flattening equivalence `(Fin r → E) ≃ₗ[F] (Fin (r * k) → F)` induced by an
$F$-basis `b : Module.Basis (Fin k) F E`, expanding each $E$-coordinate along `b`. -/
noncomputable def fieldReductionEquiv {k : ℕ} (b : Module.Basis (Fin k) F E) (r : ℕ) :
    (Fin r → E) ≃ₗ[F] (Fin (r * k) → F) where
  toFun v t := b.equivFun (v (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  invFun w i := b.equivFun.symm (fun j ↦ w (finProdFinEquiv (i, j)))
  left_inv v := funext fun i ↦ by
    simp [finProdFinEquiv.symm_apply_apply]
  right_inv w := funext fun t ↦ by
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    simp only [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  map_add' u v := funext fun t ↦ by simp
  map_smul' c v := funext fun t ↦ by simp

/-- Definitional unfolding of `Projectivization.fieldReductionEquiv`. -/
theorem fieldReductionEquiv_def {k : ℕ} (b : Module.Basis (Fin k) F E) (r : ℕ)
    (v : Fin r → E) :
    fieldReductionEquiv b r v =
      fun t ↦ b.equivFun (v (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 := rfl

/-- Evaluation of `fieldReductionEquiv b r` at a flat index `t : Fin (r * k)`. -/
@[simp, grind =]
theorem fieldReductionEquiv_apply {k : ℕ} (b : Module.Basis (Fin k) F E) (r : ℕ)
    (v : Fin r → E) (t : Fin (r * k)) :
    fieldReductionEquiv b r v t =
      b.equivFun (v (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 := rfl

/-- Evaluation of `(fieldReductionEquiv b r).symm` at a coordinate `i : Fin r`. -/
@[simp, grind =]
theorem fieldReductionEquiv_symm_apply {k : ℕ} (b : Module.Basis (Fin k) F E) (r : ℕ)
    (w : Fin (r * k) → F) (i : Fin r) :
    (fieldReductionEquiv b r).symm w i =
      b.equivFun.symm (fun j ↦ w (finProdFinEquiv (i, j))) := rfl

/-- Evaluation of `fieldReductionEquiv b r` at a paired index `finProdFinEquiv (i, j)`. -/
theorem fieldReductionEquiv_apply_finProdFinEquiv {k : ℕ} (b : Module.Basis (Fin k) F E) (r : ℕ)
    (v : Fin r → E) (i : Fin r) (j : Fin k) :
    fieldReductionEquiv b r v (finProdFinEquiv (i, j)) = b.equivFun (v i) j := by
  simp

end FieldReductionEquiv

section FieldReductionSubmodule

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W]

/-- Transport of an $E$-submodule $A \le V$ to an $F$-submodule of $W$ along any $F$-linear
equivalence `ψ : V ≃ₗ[F] W`: `(A.restrictScalars F).map ψ.toLinearMap`. -/
def fieldReductionSubmodule (ψ : V ≃ₗ[F] W) (A : Submodule E V) : Submodule F W :=
  (A.restrictScalars F).map ψ.toLinearMap

/-- Definitional unfolding of `Projectivization.fieldReductionSubmodule`. -/
theorem fieldReductionSubmodule_def (ψ : V ≃ₗ[F] W) (A : Submodule E V) :
    fieldReductionSubmodule ψ A = (A.restrictScalars F).map ψ.toLinearMap := rfl

/-- Membership characterization for `Projectivization.fieldReductionSubmodule`. -/
@[simp, grind =]
theorem mem_fieldReductionSubmodule (ψ : V ≃ₗ[F] W) {A : Submodule E V} {w : W} :
    w ∈ fieldReductionSubmodule ψ A ↔ ψ.symm w ∈ A := by
  simp only [fieldReductionSubmodule_def, Submodule.mem_map, Submodule.restrictScalars_mem,
    LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨v, hvA, hvw⟩ ↦ by simpa [← hvw] using hvA,
    fun hwA ↦ ⟨ψ.symm w, hwA, ψ.apply_symm_apply w⟩⟩

/-- Image membership characterization for `Projectivization.fieldReductionSubmodule`. -/
theorem apply_mem_fieldReductionSubmodule (ψ : V ≃ₗ[F] W) {A : Submodule E V} {v : V} :
    ψ v ∈ fieldReductionSubmodule ψ A ↔ v ∈ A := by
  simp

/-- Field reduction of $E$-submodules along an $F$-linear equivalence `ψ : V ≃ₗ[F] W` is
injective. -/
theorem fieldReductionSubmodule_injective (ψ : V ≃ₗ[F] W) :
    Function.Injective (fieldReductionSubmodule (E := E) ψ) := by
  intro A B h
  ext v
  have hv := SetLike.ext_iff.mp h (ψ v)
  simpa using hv

/-- Monotonicity of `fieldReductionSubmodule`. -/
@[gcongr, mono]
theorem fieldReductionSubmodule_mono (ψ : V ≃ₗ[F] W) {A B : Submodule E V} (h : A ≤ B) :
    fieldReductionSubmodule ψ A ≤ fieldReductionSubmodule ψ B := by
  intro w hw; rw [mem_fieldReductionSubmodule] at hw ⊢; exact h hw

/-- Field reduction sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem fieldReductionSubmodule_bot (ψ : V ≃ₗ[F] W) :
    fieldReductionSubmodule ψ (⊥ : Submodule E V) = ⊥ := by
  ext w; simp

/-- Field reduction sends `⊤` to `⊤`. -/
@[simp, grind =]
theorem fieldReductionSubmodule_top (ψ : V ≃ₗ[F] W) :
    fieldReductionSubmodule ψ (⊤ : Submodule E V) = ⊤ := by
  ext w; simp

/-- Field reduction preserves binary suprema. -/
@[simp, grind =]
theorem fieldReductionSubmodule_sup (ψ : V ≃ₗ[F] W) (A B : Submodule E V) :
    fieldReductionSubmodule ψ (A ⊔ B) =
      fieldReductionSubmodule ψ A ⊔ fieldReductionSubmodule ψ B := by
  rw [fieldReductionSubmodule_def, fieldReductionSubmodule_def, fieldReductionSubmodule_def,
    ← Submodule.map_sup]
  congr 1
  ext v
  simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]

/-- Field reduction preserves binary infima. -/
@[simp, grind =]
theorem fieldReductionSubmodule_inf (ψ : V ≃ₗ[F] W) (A B : Submodule E V) :
    fieldReductionSubmodule ψ (A ⊓ B) =
      fieldReductionSubmodule ψ A ⊓ fieldReductionSubmodule ψ B := by
  ext w; simp

/-- Dimension scaling under field reduction:
$\dim_F(\psi(A)) = [E : F] \cdot \dim_E A$. -/
theorem finrank_fieldReductionSubmodule (ψ : V ≃ₗ[F] W) (A : Submodule E V) :
    Module.finrank F (fieldReductionSubmodule ψ A) = Module.finrank F E * Module.finrank E A := by
  rw [fieldReductionSubmodule_def, LinearEquiv.finrank_map_eq]
  exact (Module.finrank_mul_finrank F E A).symm

/-- Intersection dimension formula for two field-reduced $E$-subspaces:
$\dim_F(\psi(A) \cap \psi(B)) = [E : F] \cdot \dim_E(A \cap B)$. -/
theorem finrank_fieldReductionSubmodule_inf (ψ : V ≃ₗ[F] W) (A B : Submodule E V) :
    Module.finrank F ↥(fieldReductionSubmodule ψ A ⊓ fieldReductionSubmodule ψ B) =
      Module.finrank F E * Module.finrank E ↥(A ⊓ B) := by
  rw [← fieldReductionSubmodule_inf, finrank_fieldReductionSubmodule]

/-- Intersection of `fieldReductionSubmodule ψ A` with `U.map ψ.toLinearMap` equals the image
of `(A.restrictScalars F) ⊓ U`. -/
theorem fieldReductionSubmodule_inf_map (ψ : V ≃ₗ[F] W) (A : Submodule E V)
    (U : Submodule F V) :
    fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap =
      ((A.restrictScalars F) ⊓ U).map ψ.toLinearMap := by
  ext w
  simp only [Submodule.mem_inf, mem_fieldReductionSubmodule, Submodule.mem_map,
    LinearEquiv.coe_toLinearMap, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨hA, v, hvU, rfl⟩
    exact ⟨v, ⟨by simpa using hA, hvU⟩, rfl⟩
  · rintro ⟨v, ⟨hA, hvU⟩, rfl⟩
    exact ⟨by simpa using hA, v, hvU, rfl⟩

/-- Intersection dimension preservation between a field-reduced $E$-subspace and the image of an
$F$-subspace: $\dim_F(\psi(A) \cap \psi(U)) = \dim_F((A|_F) \cap U)$. -/
theorem finrank_fieldReductionSubmodule_inf_sub (ψ : V ≃ₗ[F] W) (A : Submodule E V)
    (U : Submodule F V) :
    Module.finrank F ↥(fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap) =
      Module.finrank F ↥((A.restrictScalars F) ⊓ U) := by
  rw [fieldReductionSubmodule_inf_map, LinearEquiv.finrank_map_eq]

/-- Characterization of `(a, b)`-evasiveness via intersections with field-reduced subspaces
`fieldReductionSubmodule ψ A`. -/
theorem isEvasive_iff_fieldReductionSubmodule (ψ : V ≃ₗ[F] W) {a b : ℕ} {U : Submodule F V} :
    IsEvasive E a b U ↔
      Submodule.span E (U : Set V) = ⊤ ∧
        ∀ A : Submodule E V, Module.Finite E A → Module.finrank E A = a →
          Module.Finite F ↥(fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap) ∧
            Module.finrank F ↥(fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap) ≤ b := by
  rw [isEvasive_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ forall_congr' fun _ ↦ ?_
  rw [finrank_fieldReductionSubmodule_inf_sub]
  refine and_congr_left' ?_
  rw [fieldReductionSubmodule_inf_map]
  let eqv := ψ.submoduleMap ((A.restrictScalars F) ⊓ U)
  exact ⟨fun _ ↦ Module.Finite.equiv eqv, fun _ ↦ Module.Finite.equiv eqv.symm⟩

/-- Characterization of $h$-scatteredness via intersections with field-reduced subspaces
`fieldReductionSubmodule ψ A`. -/
theorem isHScattered_iff_fieldReductionSubmodule (ψ : V ≃ₗ[F] W) {h : ℕ} {U : Submodule F V} :
    IsHScattered E h U ↔
      Submodule.span E (U : Set V) = ⊤ ∧
        ∀ A : Submodule E V, Module.Finite E A → Module.finrank E A = h →
          Module.Finite F ↥(fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap) ∧
            Module.finrank F ↥(fieldReductionSubmodule ψ A ⊓ U.map ψ.toLinearMap) ≤ h :=
  isEvasive_iff_fieldReductionSubmodule ψ

end FieldReductionSubmodule

/-! ### 4. Standard Subgeometry and Concrete Witnesses -/

section StandardSubgeometry

/-- The coordinatewise $F$-linear inclusion `(Fin r → F) →ₗ[F] (Fin r → E)` induced by
`algebraMap F E`. -/
def stdFieldEmbed (F E : Type*) [CommSemiring F] [Semiring E] [Algebra F E] (r : ℕ) :
    (Fin r → F) →ₗ[F] (Fin r → E) where
  toFun x i := algebraMap F E (x i)
  map_add' x y := funext fun i ↦ map_add _ _ _
  map_smul' c x := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def]

/-- Definitional unfolding of `Projectivization.stdFieldEmbed`. -/
theorem stdFieldEmbed_def (F E : Type*) [CommSemiring F] [Semiring E] [Algebra F E] (r : ℕ) :
    ⇑(stdFieldEmbed F E r) = fun x i ↦ algebraMap F E (x i) := rfl

/-- Coordinate evaluation of `Projectivization.stdFieldEmbed`. -/
@[simp, grind =]
theorem stdFieldEmbed_apply (F E : Type*) [CommSemiring F] [Semiring E] [Algebra F E] (r : ℕ)
    (x : Fin r → F) (i : Fin r) :
    stdFieldEmbed F E r x i = algebraMap F E (x i) := rfl

/-- The standard $F$-subgeometry `stdFieldSubspace F E r ≤ (Fin r → E)`, defined as the range of
coordinatewise `algebraMap F E` from `Fin r → F`. -/
def stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :
    Submodule F (Fin r → E) :=
  LinearMap.range (stdFieldEmbed F E r)

/-- Definitional unfolding of `Projectivization.stdFieldSubspace`. -/
theorem stdFieldSubspace_def (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :
    stdFieldSubspace F E r = LinearMap.range (stdFieldEmbed F E r) := rfl

/-- Membership characterization for `Projectivization.stdFieldSubspace`. -/
@[simp, grind =]
theorem mem_stdFieldSubspace_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ}
    {v : Fin r → E} :
    v ∈ stdFieldSubspace F E r ↔ ∃ x : Fin r → F, (fun i ↦ algebraMap F E (x i)) = v :=
  Iff.rfl

/-- Coordinatewise membership characterization for `Projectivization.stdFieldSubspace`. -/
theorem mem_stdFieldSubspace_iff_forall {F E : Type*} [Field F] [Field E] [Algebra F E] {r : ℕ}
    {v : Fin r → E} :
    v ∈ stdFieldSubspace F E r ↔ ∀ i : Fin r, ∃ a : F, algebraMap F E a = v i := by
  rw [mem_stdFieldSubspace_iff]
  refine ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congrFun hx i⟩, fun h ↦ ?_⟩
  choose x hx using h
  exact ⟨x, funext hx⟩

/-- Standard basis vectors `Pi.single j (1 : E)` belong to `stdFieldSubspace F E r`. -/
theorem single_mem_stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] {r : ℕ}
    (j : Fin r) :
    Pi.single j (1 : E) ∈ stdFieldSubspace F E r := by
  rw [mem_stdFieldSubspace_iff]
  refine ⟨Pi.single j (1 : F), funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The $E$-linear span of `stdFieldSubspace F E r` is `⊤`. -/
theorem span_stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :
    Submodule.span E (stdFieldSubspace F E r : Set (Fin r → E)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : E) := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (v j) (Submodule.subset_span (single_mem_stdFieldSubspace F E j))

/-- The $F$-vector space dimension of `stdFieldSubspace F E r` equals `r`. -/
theorem finrank_stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :
    Module.finrank F (stdFieldSubspace F E r) = r := by
  have hinj : Function.Injective (stdFieldEmbed F E r) := fun x y hxy ↦
    funext fun i ↦ (algebraMap F E).injective (congrFun hxy i)
  rw [stdFieldSubspace_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- `stdFieldSubspace F E r` defines an $F$-subgeometry of $\mathbb{P}_E(E^r)$. -/
theorem isSubgeometry_stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] (r : ℕ) :
    IsSubgeometry E (stdFieldSubspace F E r) := by
  rw [isSubgeometry_iff, finrank_stdFieldSubspace, Module.finrank_fin_fun, span_linearSet,
    span_stdFieldSubspace, Submodule.projectivization.map_top]
  exact ⟨rfl, rfl⟩

private lemma linearIndependent_map_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    {ι : Type*} [Finite ι] {r : ℕ} {v : ι → (Fin r → F)}
    (hv : LinearIndependent F v) :
    LinearIndependent E (fun j i ↦ algebraMap F E (v j i)) := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc j
  let b := Module.Free.chooseBasis F E
  refine b.forall_coord_eq_zero_iff.mp fun k ↦ ?_
  have hsum_k : ∑ m : ι, b.coord k (c m) • v m = 0 := by
    ext i
    have hci : ∑ m : ι, c m * algebraMap F E (v m i) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
    have h0 : b.coord k (∑ m : ι, algebraMap F E (v m i) * c m) = 0 := by
      have hci' : ∑ m : ι, algebraMap F E (v m i) * c m = 0 := by
        simpa only [mul_comm (algebraMap F E _)] using hci
      rw [hci', map_zero]
    rw [map_sum] at h0
    rw [Finset.sum_apply, Pi.zero_apply]
    simpa only [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul,
      mul_comm (v _ i)] using h0
  exact hv (fun m ↦ b.coord k (c m)) hsum_k j

/-- For any field extension $E / F$ and any $r, h \in \mathbb{N}$, the standard $F$-subgeometry
`stdFieldSubspace F E r` is $h$-scattered over $E$. -/
theorem isHScattered_stdFieldSubspace (F E : Type*) [Field F] [Field E] [Algebra F E]
    (r h : ℕ) :
    IsHScattered E h (stdFieldSubspace F E r) := by
  rw [isHScattered_iff]
  refine ⟨span_stdFieldSubspace F E r, fun W _ hW ↦ ?_⟩
  let I : Submodule F (Fin r → E) := (W.restrictScalars F) ⊓ stdFieldSubspace F E r
  have _ : Module.Finite F (stdFieldSubspace F E r) := by
    rw [stdFieldSubspace_def]; exact Module.Finite.range _
  have hfinI : Module.Finite F I :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  let m := Module.finrank F I
  let bI := Module.finBasis F I
  have hex : ∀ j : Fin m, ∃ x : Fin r → F, (fun i ↦ algebraMap F E (x i)) = (bI j : Fin r → E) :=
    fun j ↦ (mem_stdFieldSubspace_iff).mp (bI j).property.2
  choose x hx using hex
  have hx_li : LinearIndependent F x := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hsum_val : (∑ p : Fin m, a p • bI p : I).val = 0 := by
      ext i
      have hai : (∑ p : Fin m, a p • x p) i = 0 := congrFun ha i
      have hai_map : algebraMap F E ((∑ p : Fin m, a p • x p) i) = 0 := by rw [hai, map_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hai_map
      rw [Submodule.coe_sum, Finset.sum_apply]
      simpa only [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def, ← hx,
        Pi.zero_apply] using hai_map
    have hsum : ∑ p : Fin m, a p • bI p = 0 := Subtype.ext hsum_val
    exact Fintype.linearIndependent_iff.mp bI.linearIndependent a hsum j
  have hE_li : LinearIndependent E (fun j : Fin m ↦ (bI j : Fin r → E)) := by
    have hfun : (fun j i ↦ algebraMap F E (x j i)) = fun j ↦ (bI j : Fin r → E) :=
      funext fun j ↦ hx j
    rw [← hfun]
    exact linearIndependent_map_algebraMap hx_li
  have hW_li : LinearIndependent E (fun j : Fin m ↦ (⟨(bI j : Fin r →
      E), (bI j).property.1⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hE_li
  have _ : Module.Finite E W :=
    Module.Finite.of_injective W.subtype W.injective_subtype
  have hcard := hW_li.fintype_card_le_finrank
  rw [Fintype.card_fin, hW] at hcard
  exact ⟨hfinI, hcard⟩

end StandardSubgeometry

section Witnesses

/-- Concrete positive witness: over `ZMod 2`, the standard `3`-dimensional subgeometry
`stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3` is `2`-scattered over `GaloisField 2 2`. -/
theorem isHScattered_stdFieldSubspace_galoisField_two_two :
    IsHScattered (GaloisField 2 2) 2 (stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3) :=
  isHScattered_stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3 2

/-- Concrete negative witness: the zero $F$-subspace `⊥` of a nontrivial $E$-vector space is never
$h$-scattered. -/
theorem not_isHScattered_bot {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [Nontrivial V] (h : ℕ) :
    ¬ IsHScattered E h (⊥ : Submodule F V) := by
  intro hbot
  have hspan := hbot.span_eq_top
  simp only [Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
  exact bot_ne_top hspan

/-- Concrete negative witness on `Fin r → E`: for `r ≥ 1`, `⊥` is never $h$-scattered. -/
theorem not_isHScattered_bot_fin (F E : Type*) [Field F] [Field E] [Algebra F E]
    {r : ℕ} (hr : 1 ≤ r) (h : ℕ) :
    ¬ IsHScattered E h (⊥ : Submodule F (Fin r → E)) := by
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact not_isHScattered_bot h

/-- Negative witness for `⊤`: when $1 < [E : F]$ and $1 \le h \le \dim_E V$ (with `V`
finite-dimensional over `E`), the whole space `⊤ : Submodule F V` is not $h$-scattered. -/
theorem not_isHScattered_top_of_lt {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [FiniteDimensional E V]
    {h : ℕ} (hEF : 1 < Module.finrank F E) (hh1 : 1 ≤ h) (hhV : h ≤ Module.finrank E V) :
    ¬ IsHScattered E h (⊤ : Submodule F V) := by
  intro htop
  obtain ⟨W, _, hW⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule E V) (h := h)
      (by rw [finrank_top]; exact hhV)
  have hinf := htop.finrank_inf_le hW
  rw [inf_top_eq] at hinf
  have hmul : Module.finrank F (W.restrictScalars F) = Module.finrank F E * Module.finrank E W :=
    (Module.finrank_mul_finrank F E W).symm
  rw [hmul, hW] at hinf
  nlinarith

/-- Negative witness for `⊤` over infinite field extensions: when $E / F$ is not
finite-dimensional and $1 \le h \le \dim_E V$ (with `V` finite-dimensional over `E`), the whole
space `⊤ : Submodule F V` is not $h$-scattered. -/
theorem not_isHScattered_top_of_not_finiteDimensional {F E V : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional E V] {h : ℕ} (hEF : ¬ FiniteDimensional F E)
    (hh1 : 1 ≤ h) (hhV : h ≤ Module.finrank E V) :
    ¬ IsHScattered E h (⊤ : Submodule F V) := by
  intro htop
  obtain ⟨W, _, hW⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule E V) (h := h)
      (by rw [finrank_top]; exact hhV)
  have hfin_inf : Module.Finite F ↥((W.restrictScalars F) ⊓ ⊤) := htop.finite_inf hW
  have hfinW : Module.Finite F ↥(W.restrictScalars F) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (inf_top_eq (W.restrictScalars F)))
  have hpos : 0 < Module.finrank E W := by omega
  have _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let f : E →ₗ[F] ↥(W.restrictScalars F) :=
    { toFun := fun c ↦ ⟨c • (w : V), W.smul_mem c w.property⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ (w : V))
      map_smul' := fun a c ↦ Subtype.ext (IsScalarTower.smul_assoc a c (w : V)) }
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hc
    have hsub : (c₁ - c₂) • (w : V) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Subtype.val hc
    have hwV : (w : V) ≠ 0 := fun h0 ↦ hw (Subtype.ext h0)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hwV)
  exact hEF (Module.Finite.of_injective f hf_inj)

/-- Concrete negative witness on `GaloisField 2 2` over `ZMod 2`: the whole space
`⊤ : Submodule (ZMod 2) (Fin 3 → GaloisField 2 2)` is not `1`-scattered. -/
theorem not_isHScattered_one_top_galoisField_two_two :
    ¬ IsHScattered (GaloisField 2 2) 1 (⊤ : Submodule (ZMod 2) (Fin 3 → GaloisField 2 2)) :=
  not_isHScattered_top_of_lt
    (by rw [GaloisField.finrank 2 two_ne_zero]; omega)
    (by omega)
    (by rw [Module.finrank_fin_fun]; omega)

end Witnesses

end Projectivization
