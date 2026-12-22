module

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.LinearAlgebra.LinearSet.MinimumSize
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Scattered Linear Sets and the Blokhuis–Lavrauw Rank Bound

This module develops the theory of scattered $F$-linear sets in a projective space
$\mathbb{P}_E(V)$ for a field extension $E / F$ and an $E$-vector space $V$ with
`[IsScalarTower F E V]`:

1. **Scattered linear sets (`Projectivization.IsScatteredLinearSet`)**:
   an $F$-subspace $U \le V$ defines a *scattered* $F$-linear set over $E$ if every projective
   point $P \in \mathbb{P}_E(V)$ has weight `linearSetWeight E U P ≤ 1`, without requiring
   $\mathrm{span}_E(U) = \top$. We connect this notion to `1`-scattered subspaces
   (`isHScattered_one_iff_isScatteredLinearSet`), prove monotonicity, rank-$\le 1$ and degree-$1$
   criteria, $E$-linear isomorphism invariance, weight-$1$ equivalence on `linearSet E U`, and the
   exact cardinality characterization
   `ncard_linearSet_eq_qSum_iff_isScatteredLinearSet`.
2. **Blokhuis–Lavrauw scattered rank bound (2000)**:
   for any finite-degree field extension $E / F$ with $2 \le [E : F]$ and finite-dimensional $V$
   over $E$, every scattered $F$-subspace $U \le V$ satisfies
   `2 * Module.finrank F U ≤ Module.finrank F E * Module.finrank E V`
   (`IsScatteredLinearSet.two_mul_finrank_le`), stated fraction-free to avoid integer-division
   truncation, together with the projective-line bound
   `IsScatteredLinearSet.finrank_le_of_finrank_eq_two` ($\dim_F U \le [E : F]$ when $\dim_E V = 2$)
   and `IsScatteredLinearSet.finrank_le_div_two`.
3. **Frobenius and pseudoregulus linear sets (`LinearMap.graph`)**:
   scatteredness of the graph of $x \mapsto a \, \sigma(x)$ (`sigmaMulLinearMap`) for any field
   automorphism $\sigma \in \mathrm{Gal}(E / F)$ with trivial fixed field and $a \ne 0$, and of
   the Frobenius graph $x \mapsto a \, x^{|F|}$ (`frobeniusMulLinearMap`) over any finite base
   field $F$ without assuming `Finite E`.
4. **Concrete positive, sharpness, and negative witnesses**:
   * equality in Blokhuis–Lavrauw ($2 \cdot 2 = 2 \cdot 2$) via the Frobenius graph on
     `GaloisField 2 2 × GaloisField 2 2` over `ZMod 2`;
   * necessity of $2 \le [E : F]$ via `⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)`;
   * negative witness `¬ IsScatteredLinearSet (GaloisField 2 2) ⊤` in `Fin 2 → GaloisField 2 2`;
   * nontrivial witness separating `IsScatteredLinearSet` from `IsHScattered E 1`.

## Main declarations

* `Projectivization.IsScatteredLinearSet`
* `Projectivization.isHScattered_one_iff_isScatteredLinearSet`
* `Projectivization.ncard_linearSet_eq_qSum_iff_isScatteredLinearSet`
* `Projectivization.IsScatteredLinearSet.two_mul_finrank_le`
* `Projectivization.IsScatteredLinearSet.finrank_le_of_finrank_eq_two`
* `Projectivization.sigmaMulLinearMap`, `Projectivization.isScatteredLinearSet_graph_sigmaMul`
* `Projectivization.frobeniusMulLinearMap`,
  `Projectivization.isScatteredLinearSet_graph_frobeniusMul`

## References

* Alessandro Neri, Paolo Santonastaso, Ferdinando Zullo, *The geometry of one-weight codes in
  the sum-rank metric*, arXiv:2112.04989 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Scattered Linear Sets and Basic Properties -/

/-- An $F$-subspace $U \le V$ defines a *scattered* $F$-linear set over $E$ if every projective
point $P \in \mathbb{P}_E(V)$ has weight `linearSetWeight E U P ≤ 1` (without requiring
$\mathrm{span}_E(U) = \top$). -/
def IsScatteredLinearSet (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (U : Submodule F V) : Prop :=
  ∀ P : ℙ E V, linearSetWeight E U P ≤ 1

section ScatteredBasic

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Definitional unfolding of `Projectivization.IsScatteredLinearSet`. -/
theorem isScatteredLinearSet_def (U : Submodule F V) :
    IsScatteredLinearSet E U = (∀ P : ℙ E V, linearSetWeight E U P ≤ 1) := rfl

/-- Characterization of `Projectivization.IsScatteredLinearSet`. -/
@[simp, grind =]
theorem isScatteredLinearSet_iff {U : Submodule F V} :
    IsScatteredLinearSet E U ↔ ∀ P : ℙ E V, linearSetWeight E U P ≤ 1 := Iff.rfl

/-- Every `1`-scattered $F$-subspace defines a scattered $F$-linear set. -/
theorem IsHScattered.isScatteredLinearSet {U : Submodule F V} (hU : IsHScattered E 1 U) :
    IsScatteredLinearSet E U := fun P ↦ by
  rw [linearSetWeight_def]
  have hfinP : Module.Finite E P.submodule :=
    Module.finite_of_finrank_pos (by rw [P.finrank_submodule]; exact zero_lt_one)
  exact hU.finrank_inf_le (W := P.submodule) P.finrank_submodule

/-- When `U` is finite-dimensional over `F`, `IsHScattered E 1 U` is equivalent to
$\mathrm{span}_E(U) = \top$ together with `IsScatteredLinearSet E U`. -/
theorem isHScattered_one_iff_isScatteredLinearSet {U : Submodule F V} [Module.Finite F U] :
    IsHScattered E 1 U ↔ Submodule.span E (U : Set V) = ⊤ ∧ IsScatteredLinearSet E U :=
  isHScattered_one_iff_linearSetWeight_le_one

/-- Monotonicity of `IsScatteredLinearSet` under submodule inclusion (assuming the larger
submodule is finite-dimensional over `F`). -/
theorem IsScatteredLinearSet.mono {U₁ U₂ : Submodule F V} (h : U₁ ≤ U₂) [Module.Finite F U₂]
    (hU₂ : IsScatteredLinearSet E U₂) :
    IsScatteredLinearSet E U₁ := fun P ↦
  (linearSetWeight_mono h P).trans (hU₂ P)

/-- The zero $F$-subspace `⊥` is always a scattered linear set. -/
theorem isScatteredLinearSet_bot : IsScatteredLinearSet E (⊥ : Submodule F V) := fun P ↦ by
  rw [linearSetWeight_def, inf_bot_eq, finrank_bot]
  exact Nat.zero_le 1

/-- Any $F$-subspace $U \le V$ with $\dim_F U \le 1$ is scattered over `E`. -/
theorem IsScatteredLinearSet.of_finrank_le_one {U : Submodule F V} [Module.Finite F U]
    (hU : Module.finrank F U ≤ 1) :
    IsScatteredLinearSet E U := fun P ↦
  (linearSetWeight_le_finrank_submodule U P).trans hU

/-- Whenever `[E : F] = 1`, every $F$-subspace $U \le V$ is scattered over `E`. -/
theorem isScatteredLinearSet_of_finrank_field_eq_one [FiniteDimensional F E]
    (hEF : Module.finrank F E = 1) (U : Submodule F V) :
    IsScatteredLinearSet E U := fun P ↦
  (linearSetWeight_le_finrank_field U P).trans_eq hEF

/-- Transport of `IsScatteredLinearSet` along an $E$-linear equivalence `e : V ≃ₗ[E] W`. -/
theorem IsScatteredLinearSet.map_linearEquiv (e : V ≃ₗ[E] W) {U : Submodule F V}
    (hU : IsScatteredLinearSet E U) :
    IsScatteredLinearSet E (U.map (e.restrictScalars F).toLinearMap) := by
  intro Q
  obtain ⟨P, rfl⟩ := (mapEquiv e).surjective Q
  rw [linearSetWeight_map_linearEquiv]
  exact hU P

/-- Invariance of `IsScatteredLinearSet` under an $E$-linear equivalence `e : V ≃ₗ[E] W`. -/
theorem isScatteredLinearSet_map_linearEquiv_iff (e : V ≃ₗ[E] W) {U : Submodule F V} :
    IsScatteredLinearSet E (U.map (e.restrictScalars F).toLinearMap) ↔
      IsScatteredLinearSet E U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  have hcomp : (U.map (e.restrictScalars F).toLinearMap).map
      (e.symm.restrictScalars F).toLinearMap = U := by
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    exact ⟨fun ⟨_, ⟨v', hv', rfl⟩, hv⟩ ↦ by rwa [← hv, e.symm_apply_apply],
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  rwa [hcomp] at h'

/-- When `U` is finite-dimensional over `F`, `IsScatteredLinearSet E U` holds iff every point of
`linearSet E U` has weight `1`. -/
theorem isScatteredLinearSet_iff_linearSetWeight_eq_one {U : Submodule F V} [Module.Finite F U] :
    IsScatteredLinearSet E U ↔ ∀ P ∈ linearSet E U, linearSetWeight E U P = 1 := by
  refine ⟨fun h P hP ↦ ?_, fun h P ↦ ?_⟩
  · exact le_antisymm (h P) ((linearSetWeight_pos_iff_mem_linearSet U P).mpr hP)
  · by_cases hP : P ∈ linearSet E U
    · exact (h P hP).le
    · rw [(linearSetWeight_eq_zero_iff_notMem U P).mpr hP]; exact Nat.zero_le 1

/-- Over finite fields `F` and finite `V`, `(linearSet E U).ncard = qSum (Nat.card F) (finrank F U)`
if and only if `U` defines a scattered linear set over `E`. -/
theorem ncard_linearSet_eq_qSum_iff_isScatteredLinearSet [Finite F] [Finite V]
    (U : Submodule F V) :
    (linearSet E U).ncard = qSum (Nat.card F) (Module.finrank F U) ↔
      IsScatteredLinearSet E U := by
  classical
  have _ : Finite U := Subtype.finite
  have _ : Module.Finite F U := Module.Finite.of_finite
  let _ : Fintype (linearSet E U) := Fintype.ofFinite (linearSet E U)
  set q : ℕ := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hmul : (linearSet E U).ncard = qSum q (Module.finrank F U) ↔
      (q - 1) * (linearSet E U).ncard = (q - 1) * qSum q (Module.finrank F U) :=
    (Nat.mul_right_inj (Nat.sub_ne_zero_of_lt hq)).symm
  have hlhs : (q - 1) * (linearSet E U).ncard = ∑ _P ∈ (linearSet E U).toFinset, (q - 1) := by
    rw [Set.ncard_eq_toFinset_card' (linearSet E U), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  have hrhs : (q - 1) * qSum q (Module.finrank F U) =
      ∑ P ∈ (linearSet E U).toFinset, (q ^ linearSetWeight E U P - 1) := by
    rw [mul_sub_one_qSum q (Module.finrank F U) (by omega),
      sum_pow_linearSetWeight_sub_one (E := E) U]
  have hterm_le : ∀ P ∈ (linearSet E U).toFinset, q - 1 ≤ q ^ linearSetWeight E U P - 1 := by
    intro P hP
    have hpos : 1 ≤ linearSetWeight E U P :=
      (linearSetWeight_pos_iff_mem_linearSet U P).mpr (Set.mem_toFinset.mp hP)
    exact Nat.sub_le_sub_right
      (by simpa only [pow_one] using Nat.pow_le_pow_right hq.le hpos) 1
  rw [hmul, hlhs, hrhs, Finset.sum_eq_sum_iff_of_le hterm_le,
    isScatteredLinearSet_iff_linearSetWeight_eq_one]
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · have hpos : 1 ≤ linearSetWeight E U P := (linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
    have heq := h P (Set.mem_toFinset.mpr hP)
    have hpow : q = q ^ linearSetWeight E U P := by
      have h1 : 1 ≤ q ^ linearSetWeight E U P := Nat.one_le_pow _ _ (by omega)
      omega
    have hlt_or : linearSetWeight E U P ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ linearSetWeight E U P := by omega
      have hstrict : q ^ 1 < q ^ linearSetWeight E U P :=
        Nat.pow_lt_pow_right hq (by omega)
      rw [pow_one] at hstrict
      omega
    exact le_antisymm hlt_or hpos
  · rw [h P (Set.mem_toFinset.mp hP), pow_one]

/-- Cardinality of a finite scattered linear set:
`(linearSet E U).ncard = qSum (Nat.card F) (Module.finrank F U)`. -/
theorem IsScatteredLinearSet.ncard_linearSet_eq_qSum [Finite F] [Finite V]
    {U : Submodule F V} (hU : IsScatteredLinearSet E U) :
    (linearSet E U).ncard = qSum (Nat.card F) (Module.finrank F U) :=
  (ncard_linearSet_eq_qSum_iff_isScatteredLinearSet U).mpr hU

end ScatteredBasic

/-! ### 2. Blokhuis–Lavrauw Scattered Rank Bound -/

section BlokhuisLavrauw

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- **Blokhuis–Lavrauw scattered rank bound (2000)**: for any finite-degree field extension
$E / F$ with $2 \le [E : F]$ and any finite-dimensional $E$-vector space $V$, every scattered
$F$-subspace $U \le V$ satisfies $2 \dim_F U \le [E : F] \dim_E V$.

Stated in fraction-free form to avoid natural-number division truncation when $[E : F] \dim_E V$ is
odd. -/
theorem IsScatteredLinearSet.two_mul_finrank_le [FiniteDimensional F E] [FiniteDimensional E V]
    {U : Submodule F V} (hEF : 2 ≤ Module.finrank F E) (hU : IsScatteredLinearSet E U) :
    2 * Module.finrank F U ≤ Module.finrank F E * Module.finrank E V := by
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨α, hα⟩ : ∃ α : E, α ∉ (⊥ : IntermediateField F E) := by
    by_contra hall
    push Not at hall
    have hdeg := congrArg (fun K : IntermediateField F E ↦ Module.finrank F K)
      (eq_top_iff.mpr fun x _ ↦ hall x)
    rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at hdeg
    omega
  have hα0 : α ≠ 0 := fun h ↦ hα (h ▸ (⊥ : IntermediateField F E).zero_mem)
  let mulα : V ≃ₗ[F] V :=
    { toFun := fun v ↦ α • v
      invFun := fun v ↦ α⁻¹ • v
      left_inv := fun v ↦ inv_smul_smul₀ hα0 v
      right_inv := fun v ↦ smul_inv_smul₀ hα0 v
      map_add' := smul_add α
      map_smul' := fun a v ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul E a v, smul_smul, mul_comm, ← smul_smul,
          algebraMap_smul] }
  let αU : Submodule F V := U.map mulα.toLinearMap
  have hinf : U ⊓ αU = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwU, u, huU, huw⟩
    change α • u = w at huw
    rw [Submodule.mem_bot]
    by_contra hw0
    have hu0 : u ≠ 0 := fun h ↦ hw0 (by rw [← huw, h, smul_zero])
    let P : ℙ E V := mk E u hu0
    let I : Submodule F V := (P.submodule.restrictScalars F) ⊓ U
    have _ : Module.Finite F I :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    have hu_mem : u ∈ I := ⟨by
      change u ∈ P.submodule
      rw [submodule_mk]
      exact Submodule.mem_span_singleton_self u, huU⟩
    have hw_mem : w ∈ I := ⟨by
      change w ∈ P.submodule
      rw [submodule_mk, ← huw]
      exact Submodule.smul_mem _ α (Submodule.mem_span_singleton_self u), hwU⟩
    have hli : LinearIndependent F ![ (⟨u, hu_mem⟩ : I), (⟨w, hw_mem⟩ : I) ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hsum : c 0 • u + c 1 • w = 0 := by
        have hval := congrArg Subtype.val hc
        simpa [Fin.sum_univ_two] using hval
      have hE : (algebraMap F E (c 0) + algebraMap F E (c 1) * α) • u = 0 := by
        calc (algebraMap F E (c 0) + algebraMap F E (c 1) * α) • u
            = algebraMap F E (c 0) • u + (algebraMap F E (c 1) * α) • u := add_smul _ _ u
          _ = c 0 • u + c 1 • (α • u) := by rw [algebraMap_smul, mul_smul, algebraMap_smul]
          _ = c 0 • u + c 1 • w := by rw [huw]
          _ = 0 := hsum
      have hcoeff : algebraMap F E (c 0) + algebraMap F E (c 1) * α = 0 :=
        (smul_eq_zero.mp hE).resolve_right hu0
      have hc1 : c 1 = 0 := by
        by_contra hne
        have hα_eq : α = algebraMap F E (-(c 0) / c 1) := by
          rw [map_div₀, map_neg]
          apply eq_div_of_mul_eq (map_ne_zero (algebraMap F E) |>.mpr hne)
          linear_combination hcoeff
        exact hα (IntermediateField.mem_bot.mpr ⟨-(c 0) / c 1, hα_eq.symm⟩)
      have hc0 : c 0 = 0 := by
        rw [hc1, map_zero, zero_mul, add_zero] at hcoeff
        exact (algebraMap F E).injective (hcoeff.trans (map_zero _).symm)
      fin_cases i
      · exact hc0
      · exact hc1
    have hdimI : 2 ≤ linearSetWeight E U P := by
      simpa only [Fintype.card_fin, linearSetWeight_def] using hli.fintype_card_le_finrank
    have hle1 := hU P
    omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U αU
  rw [hinf, finrank_bot, add_zero, LinearEquiv.finrank_map_eq mulα U] at hgrass
  have hsup : Module.finrank F ↥(U ⊔ αU) ≤ Module.finrank F V := Submodule.finrank_le _
  have hdimV : Module.finrank F V = Module.finrank F E * Module.finrank E V :=
    (Module.finrank_mul_finrank F E V).symm
  omega

/-- **Blokhuis–Lavrauw bound on the projective line**: when $\dim_E V = 2$ and $2 \le [E : F]$,
every scattered $F$-subspace $U \le V$ satisfies $\dim_F U \le [E : F]$. -/
theorem IsScatteredLinearSet.finrank_le_of_finrank_eq_two [FiniteDimensional F E]
    [FiniteDimensional E V] {U : Submodule F V} (hV : Module.finrank E V = 2)
    (hEF : 2 ≤ Module.finrank F E) (hU : IsScatteredLinearSet E U) :
    Module.finrank F U ≤ Module.finrank F E := by
  have h := hU.two_mul_finrank_le hEF
  rw [hV] at h
  omega

/-- Division form of the Blokhuis–Lavrauw scattered rank bound:
$\dim_F U \le ([E : F] \cdot \dim_E V) / 2$. -/
theorem IsScatteredLinearSet.finrank_le_div_two [FiniteDimensional F E] [FiniteDimensional E V]
    {U : Submodule F V} (hEF : 2 ≤ Module.finrank F E) (hU : IsScatteredLinearSet E U) :
    Module.finrank F U ≤ (Module.finrank F E * Module.finrank E V) / 2 :=
  Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by rw [mul_comm]; exact hU.two_mul_finrank_le hEF)

/-- Over any finite-degree extension $E / F$ with $2 \le [E : F]$ and nontrivial finite-dimensional
$V$ over $E$, the whole space `⊤ : Submodule F V` is never scattered over `E`. -/
theorem not_isScatteredLinearSet_top_of_finrank_gt [FiniteDimensional F E] [FiniteDimensional E V]
    (hEF : 2 ≤ Module.finrank F E) (hV : 1 ≤ Module.finrank E V) :
    ¬ IsScatteredLinearSet E (⊤ : Submodule F V) := by
  intro htop
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have h := htop.two_mul_finrank_le hEF
  rw [finrank_top, (Module.finrank_mul_finrank F E V).symm] at h
  have hpos : 0 < Module.finrank F E * Module.finrank E V :=
    Nat.mul_pos (by omega) hV
  omega

end BlokhuisLavrauw

/-! ### 3. Scatteredness of Frobenius and Pseudoregulus Graphs -/

section FrobeniusGraphs

open Polynomial

/-- The $F$-linear endomorphism $x \mapsto a \, \sigma(x)$ on $E$ induced by an
$F$-algebra automorphism $\sigma : E \simeq_F E$ and scalar $a \in E$. -/
def sigmaMulLinearMap {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) : E →ₗ[F] E where
  toFun x := a * σ x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes,
      ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- Definitional unfolding of `Projectivization.sigmaMulLinearMap`. -/
theorem sigmaMulLinearMap_def {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) :
    ⇑(sigmaMulLinearMap σ a) = fun x ↦ a * σ x := rfl

/-- Pointwise evaluation of `Projectivization.sigmaMulLinearMap`. -/
@[simp, grind =]
theorem sigmaMulLinearMap_apply {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a x : E) :
    sigmaMulLinearMap σ a x = a * σ x := rfl

private lemma exists_mk_one_eq_of_ne_zero_one_mem {E : Type*} [Field E] {P : ℙ E (E × E)}
    (hP : P ≠ mk E ((0 : E), (1 : E)) (by simp)) :
    ∃ d : E, mk E ((1 : E), d) (by simp) = P := by
  induction P using ind with | h v hv =>
  rcases v with ⟨a, b⟩
  have ha0 : a ≠ 0 := fun ha ↦ by
    subst ha
    exact hP ((mk_eq_mk_iff' E _ _ hv (by simp)).mpr ⟨b, by simp⟩)
  exact ⟨a⁻¹ * b, (mk_eq_mk_iff' E _ _ (by simp) hv).mpr
    ⟨a⁻¹, Prod.ext (by simp [inv_mul_cancel₀ ha0]) (by simp)⟩⟩

/-- If an $F$-algebra automorphism $\sigma : E \simeq_F E$ has fixed field $F$ and $a \ne 0$, then
the graph of `sigmaMulLinearMap σ a` ($x \mapsto a \, \sigma(x)$) defines a scattered $F$-linear
set in $\mathbb{P}_E(E \times E)$. -/
theorem isScatteredLinearSet_graph_sigmaMul {F E : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hfix : ∀ x : E, σ x = x → x ∈ (algebraMap F E).range)
    {a : E} (ha : a ≠ 0) :
    IsScatteredLinearSet E (LinearMap.graph (sigmaMulLinearMap σ a)) := by
  intro P
  let f := sigmaMulLinearMap σ a
  by_cases hP0 : P = mk E ((0 : E), (1 : E)) (by simp)
  · have hnot : P ∉ linearSet E (LinearMap.graph f) := hP0 ▸ mk_zero_one_notMem_linearSet_graph f
    have hinf : (P.submodule.restrictScalars F) ⊓ LinearMap.graph f = ⊥ :=
      not_ne_iff.mp ((mem_linearSet_iff_inf_ne_bot).not.mp hnot)
    rw [linearSetWeight_def, hinf, finrank_bot]
    exact Nat.zero_le 1
  · obtain ⟨d, rfl⟩ := exists_mk_one_eq_of_ne_zero_one_mem hP0
    rw [linearSetWeight_graph_mk_one]
    let K := LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))
    by_cases hK : K = ⊥
    · change Module.finrank F K ≤ 1; rw [hK, finrank_bot]; exact Nat.zero_le 1
    · obtain ⟨x₀, hx₀K, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have hx₀_eq : a * σ x₀ = d * x₀ := by
        have hk := LinearMap.mem_ker.mp hx₀K
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
          sub_eq_zero] at hk
        exact hk
      have hd0 : d ≠ 0 := by
        intro hd
        rw [hd, zero_mul] at hx₀_eq
        rcases mul_eq_zero.mp hx₀_eq with rfl | hσ0
        · exact ha rfl
        · exact hx₀0 (σ.injective (hσ0.trans (map_zero σ).symm))
      have hK_eq : K = Submodule.span F {x₀} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀K))
        intro y hyK
        have hy_eq : a * σ y = d * y := by
          have hk := LinearMap.mem_ker.mp hyK
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
            sub_eq_zero] at hk
          exact hk
        have hfix_div : σ (y / x₀) = y / x₀ := by
          rw [map_div₀]
          have hσy_eq : σ y = d * y / a := (eq_div_iff ha).mpr (by rw [mul_comm, hy_eq])
          have hσx₀_eq : σ x₀ = d * x₀ / a := (eq_div_iff ha).mpr (by rw [mul_comm, hx₀_eq])
          rw [hσy_eq, hσx₀_eq]
          field_simp
        obtain ⟨c, hc⟩ := hfix (y / x₀) hfix_div
        rw [Submodule.mem_span_singleton]
        refine ⟨c, ?_⟩
        rw [Algebra.smul_def, hc, div_mul_cancel₀ y hx₀0]
      change Module.finrank F K ≤ 1
      rw [hK_eq, finrank_span_singleton hx₀0]

/-- The $F$-linear Frobenius endomorphism $x \mapsto a \, x^{|F|}$ on any field extension $E / F$
over a finite base field $F$. -/
noncomputable def frobeniusMulLinearMap (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    (a : E) : E →ₗ[F] E where
  toFun x := a * x ^ Nat.card F
  map_add' x y := by
    classical
    let _ := Fintype.ofFinite F
    have hadd : (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
      simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
        map_add (FiniteField.frobeniusAlgHom F E) x y
    rw [hadd, mul_add]
  map_smul' c x := by
    classical
    let _ := Fintype.ofFinite F
    have hc : c ^ Nat.card F = c := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card c
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hc, mul_left_comm]

/-- Definitional unfolding of `Projectivization.frobeniusMulLinearMap`. -/
theorem frobeniusMulLinearMap_def (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    (a : E) :
    ⇑(frobeniusMulLinearMap F E a) = fun x ↦ a * x ^ Nat.card F := rfl

/-- Pointwise evaluation of `Projectivization.frobeniusMulLinearMap`. -/
@[simp, grind =]
theorem frobeniusMulLinearMap_apply (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    (a x : E) :
    frobeniusMulLinearMap F E a x = a * x ^ Nat.card F := rfl

/-- Over any finite base field $F$ and arbitrary field extension $E / F$ (not assumed finite),
if $a \ne 0$, then the Frobenius graph `LinearMap.graph (frobeniusMulLinearMap F E a)` defines a
scattered $F$-linear set in $\mathbb{P}_E(E \times E)$. -/
theorem isScatteredLinearSet_graph_frobeniusMul (F E : Type*) [Field F] [Finite F]
    [Field E] [Algebra F E] {a : E} (ha : a ≠ 0) :
    IsScatteredLinearSet E (LinearMap.graph (frobeniusMulLinearMap F E a)) := by
  classical
  intro P
  let f := frobeniusMulLinearMap F E a
  by_cases hP0 : P = mk E ((0 : E), (1 : E)) (by simp)
  · have hnot : P ∉ linearSet E (LinearMap.graph f) := hP0 ▸ mk_zero_one_notMem_linearSet_graph f
    have hinf : (P.submodule.restrictScalars F) ⊓ LinearMap.graph f = ⊥ :=
      not_ne_iff.mp ((mem_linearSet_iff_inf_ne_bot).not.mp hnot)
    rw [linearSetWeight_def, hinf, finrank_bot]
    exact Nat.zero_le 1
  · obtain ⟨d, rfl⟩ := exists_mk_one_eq_of_ne_zero_one_mem hP0
    rw [linearSetWeight_graph_mk_one]
    let K := LinearMap.ker (f - d • (LinearMap.id : E →ₗ[F] E))
    set q : ℕ := Nat.card F
    have hq : 1 < q := Finite.one_lt_card
    let Q : E[X] := X ^ (q - 1) - C (d / a)
    have hQ_deg : Q.natDegree = q - 1 := natDegree_X_pow_sub_C (d / a)
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hQ_deg
      omega
    have hK_sub : (K : Set E) ⊆ insert (0 : E) (Q.roots.toFinset : Set E) := by
      intro x hxK
      by_cases hx0 : x = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hx0)
      · refine Set.mem_insert_of_mem 0 ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, eval_sub,
          eval_pow, eval_X, eval_C, sub_eq_zero]
        have hfx : a * x ^ q = d * x := by
          have hk := LinearMap.mem_ker.mp hxK
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
            sub_eq_zero] at hk
          exact hk
        have hpow : x ^ q = x * x ^ (q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow, mul_left_comm] at hfx
        have hax : a * x ^ (q - 1) = d := mul_right_cancel₀ hx0 (by simpa [mul_comm] using hfx)
        exact (eq_div_iff ha).mpr (by rw [mul_comm, hax])
    have hK_fin_set : (K : Set E).Finite := by
      have hfin : ((insert (0 : E) Q.roots.toFinset : Finset E) : Set E).Finite :=
        Finset.finite_toSet _
      rw [Finset.coe_insert] at hfin
      exact hfin.subset hK_sub
    have _ : Finite K := hK_fin_set.to_subtype
    have _ : Module.Finite F K := Module.Finite.of_finite
    have hcard_K : Nat.card K ≤ q := by
      have hncard_le : (K : Set E).ncard ≤ (insert (0 : E) (Q.roots.toFinset : Set E)).ncard := by
        refine Set.ncard_le_ncard hK_sub ?_
        rw [← Finset.coe_insert]
        exact Finset.finite_toSet _
      have hroots_le : Q.roots.toFinset.card ≤ q - 1 :=
        (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans_eq hQ_deg)
      have hins : (insert (0 : E) (Q.roots.toFinset : Set E)).ncard ≤ q := by
        rw [← Finset.coe_insert, Set.ncard_coe_finset]
        have hle := Finset.card_insert_le (0 : E) Q.roots.toFinset
        omega
      change (K : Set E).ncard ≤ q
      exact hncard_le.trans hins
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K),
      show Nat.card F = q from rfl] at hcard_K
    change Module.finrank F K ≤ 1
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ Module.finrank F K := by omega
    have hlt : q ^ 1 < q ^ Module.finrank F K := Nat.pow_lt_pow_right hq h2
    rw [pow_one] at hlt
    omega

end FrobeniusGraphs

/-! ### 4. Concrete Positive, Sharpness, and Negative Witnesses -/

section Witnesses

private abbrev GF4 := GaloisField 2 2

/-- **Positive witness**: over `ZMod 2`, the Frobenius graph
`LinearMap.graph (frobeniusMulLinearMap (ZMod 2) (GaloisField 2 2) 1)` is a scattered linear set
in `ℙ (GaloisField 2 2) (GaloisField 2 2 × GaloisField 2 2)`. -/
theorem isScatteredLinearSet_graph_frobeniusMul_galoisField_two_two :
    IsScatteredLinearSet (GaloisField 2 2)
      (LinearMap.graph (frobeniusMulLinearMap (ZMod 2) (GaloisField 2 2) 1)) :=
  isScatteredLinearSet_graph_frobeniusMul (ZMod 2) (GaloisField 2 2) one_ne_zero

/-- **Sharpness witness for the Blokhuis–Lavrauw bound**: over `ZMod 2` inside
`GaloisField 2 2 × GaloisField 2 2`, the Frobenius graph has `ZMod 2`-dimension `2` and achieves
exact Blokhuis–Lavrauw equality `2 * 2 = 2 * 2`. -/
theorem exists_sharp_blokhuis_lavrauw_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (GaloisField 2 2 × GaloisField 2 2),
      IsScatteredLinearSet (GaloisField 2 2) U ∧
      Module.finrank (ZMod 2) U = 2 ∧
      2 * Module.finrank (ZMod 2) U =
        Module.finrank (ZMod 2) (GaloisField 2 2) *
          Module.finrank (GaloisField 2 2) (GaloisField 2 2 × GaloisField 2 2) := by
  refine ⟨LinearMap.graph (frobeniusMulLinearMap (ZMod 2) GF4 1),
    isScatteredLinearSet_graph_frobeniusMul_galoisField_two_two, ?_, ?_⟩
  · rw [finrank_linearMap_graph, GaloisField.finrank 2 two_ne_zero]
  · rw [finrank_linearMap_graph, GaloisField.finrank 2 two_ne_zero, Module.finrank_prod,
      Module.finrank_self]

/-- **Necessity of $2 \le [E : F]$ in Blokhuis–Lavrauw**: at `[E : F] = 1`,
`⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)` is scattered over `ZMod 2` yet
`2 * finrank (ZMod 2) ⊤ = 4 > 1 * 2`. -/
theorem isScatteredLinearSet_top_self_zmod_two :
    IsScatteredLinearSet (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ∧
      Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) = 2 ∧
      Module.finrank (ZMod 2) (ZMod 2) *
        Module.finrank (ZMod 2) (Fin 2 → ZMod 2) <
          2 * Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
  refine ⟨isScatteredLinearSet_of_finrank_field_eq_one (Module.finrank_self (ZMod 2)) _,
    by rw [finrank_top, Module.finrank_fin_fun], ?_⟩
  rw [Module.finrank_self, finrank_top, Module.finrank_fin_fun]
  omega

/-- **Negative witness**: over `ZMod 2`, the full space
`⊤ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)` is not scattered over `GaloisField 2 2`. -/
theorem not_isScatteredLinearSet_top_galoisField_two_two :
    ¬ IsScatteredLinearSet (GaloisField 2 2)
      (⊤ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)) :=
  not_isScatteredLinearSet_top_of_finrank_gt
    (by rw [GaloisField.finrank 2 two_ne_zero])
    (by rw [Module.finrank_fin_fun]; omega)

/-- **Separation witness from `IsHScattered E 1`**: a nonzero rank-`1` subspace in
`Fin 2 → GaloisField 2 2` defines a scattered linear set over `GaloisField 2 2` without spanning
the ambient space over `GaloisField 2 2`, hence is not `1`-scattered. -/
theorem exists_isScatteredLinearSet_not_isHScattered_one :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2),
      U ≠ ⊥ ∧
      IsScatteredLinearSet (GaloisField 2 2) U ∧
      ¬ IsHScattered (GaloisField 2 2) 1 U := by
  let v : Fin 2 → GF4 := Pi.single (0 : Fin 2) 1
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  let U : Submodule (ZMod 2) (Fin 2 → GF4) := Submodule.span (ZMod 2) {v}
  refine ⟨U, fun hbot ↦ hv0 ?_, IsScatteredLinearSet.of_finrank_le_one ?_, fun h1 ↦ ?_⟩
  · have hvU : v ∈ U := Submodule.subset_span (Set.mem_singleton v)
    rwa [hbot, Submodule.mem_bot] at hvU
  · rw [finrank_span_singleton hv0]
  · have hspan := h1.span_eq_top
    have he1 : Pi.single (1 : Fin 2) (1 : GF4) ∈ Submodule.span GF4 (U : Set (Fin 2 → GF4)) := by
      rw [hspan]; trivial
    have hle : Submodule.span GF4 (U : Set (Fin 2 → GF4)) ≤ Submodule.span GF4 {v} := by
      rw [Submodule.span_le]
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [← algebraMap_smul GF4 c v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle he1)
    have hcoord := congrFun hc 1
    simp [v] at hcoord

end Witnesses

end Projectivization
