module

public import PaperLib.Geometry.Incidence.PolarSpace.Residue
public import PaperLib.LinearAlgebra.Projectivization.PolarSpace
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Classical Finite Polar Spaces: $W(2n - 1, F)$ and $Q^+(2n - 1, F)$

This module constructs and classifies the two split classical polar space families on
$V = F^n \times F^n$ for $n \ge 2$ over any field $F$ (characteristic-free, including char $2$):

1. **Symplectic polar spaces $W(2n - 1, F)$**: points of $\mathbb{P}(F^n \times F^n)$, totally
   isotropic $2$-dimensional lines for `Projectivization.symplecticPolarForm`, collinearity iff
   $\omega(p, q) = 0$, Buekenhout–Shult and rank-$n$ projective polar space structure, order
   $(|F|, \dots, |F|, |F|)$, and hyperbolic order $|F| + 1$.
2. **Hyperbolic quadric polar spaces $Q^+(2n - 1, F)$**: the split quadratic form
   $Q(u, w) = u \cdot w$, singular points, totally singular $2$-dimensional lines, collinearity
   iff $B_Q(p, q) = 0$, Buekenhout–Shult and rank-$n$ projective polar space structure, and
   characteristic-free proofs of order $(|F|, \dots, |F|, 1)$ and hyperbolic order $2$.
3. **Concrete non-vacuity witnesses**: $W(3, \mathbb{F}_2)$ and $Q^+(3, \mathbb{F}_2)$ separating
   $t = 2$ vs. $t = 1$ and hyperbolic orders $3$ vs. $2$ in characteristic $2$.

## Main declarations

- `PolarSpace.SymplecticPolarPoint`, `PolarSpace.SymplecticPolarLine`,
  `PolarSpace.instMembershipSymplecticPolar`, `PolarSpace.mem_symplecticPolarLine_iff`
- `PolarSpace.symplecticPolar_collinear_iff`, `PolarSpace.symplecticPolar_isPolarSpace`,
  `PolarSpace.symplecticSubspaceOrderIso`, `PolarSpace.symplecticPolar_isProjectivePolarSpace`
- `PolarSpace.symplecticPolar_isFinitePolarSpace`, `PolarSpace.symplecticPolar_hasHyperbolicOrder`
- `PolarSpace.hyperbolicQuadForm`, `PolarSpace.hyperbolicQuadForm_apply`,
  `PolarSpace.polar_hyperbolicQuadForm`, `PolarSpace.HyperbolicQuadricPoint`,
  `PolarSpace.HyperbolicQuadricLine`, `PolarSpace.instMembershipHyperbolicQuadric`,
  `PolarSpace.mem_hyperbolicQuadricLine_iff`
- `PolarSpace.hyperbolicQuadric_collinear_iff`, `PolarSpace.hyperbolicQuadric_isPolarSpace`,
  `PolarSpace.hyperbolicSubspaceOrderIso`, `PolarSpace.hyperbolicQuadric_isProjectivePolarSpace`
- `PolarSpace.hyperbolicQuadric_isFinitePolarSpace`,
  `PolarSpace.hyperbolicQuadric_hasHyperbolicOrder`
- `PolarSpace.symplecticPolar_zmod2_two_isFinitePolarSpace`,
  `PolarSpace.hyperbolicQuadric_zmod2_two_isFinitePolarSpace`

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PolarSpace

open Configuration
open scoped LinearAlgebra.Projectivization

section SharedProjectiveHelpers

private lemma submodule_le_iff_rep_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p : ℙ F V} {U : Submodule F V} : p.submodule ≤ U ↔ p.rep ∈ U := by
  rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]

private lemma mk_submodule_le_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) {U : Submodule F V} :
    (Projectivization.mk F v hv).submodule ≤ U ↔ v ∈ U := by
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

private lemma eq_of_rep_eq_smul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p q : ℙ F V} {c : F} (h : c • q.rep = p.rep) : p = q := by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff']
  exact ⟨c, h⟩

private lemma finrank_span_pair_of_li {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u v : V} (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (Submodule.span F {u, v}) = 2 := by
  rw [show {u, v} = Set.range ![u, v] from by ext x; simp; tauto,
    finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_pair_of_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p q : ℙ F V} (hpq : p ≠ q) : Module.finrank F (Submodule.span F {p.rep, q.rep}) = 2 :=
  finrank_span_pair_of_li (Projectivization.linearIndependent_pair_iff_ne.mpr hpq)

private lemma span_rep_pair_eq_of_finrank_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {p q : ℙ F V} (hpq : p ≠ q) {U : Submodule F V}
    (hpU : p.submodule ≤ U) (hqU : q.submodule ≤ U) (hrk : Module.finrank F U = 2) :
    Submodule.span F {p.rep, q.rep} = U :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.insert_subset_iff.mpr
    ⟨submodule_le_iff_rep_mem.mp hpU, Set.singleton_subset_iff.mpr
      (submodule_le_iff_rep_mem.mp hqU)⟩)) ((finrank_span_pair_of_ne hpq).trans hrk.symm)

private lemma exists_three_proj_points_of_finrank_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {U : Submodule F V} (hrk : Module.finrank F U = 2) :
    ∃ p₁ p₂ p₃ : ℙ F V, p₁.submodule ≤ U ∧ p₂.submodule ≤ U ∧ p₃.submodule ≤ U ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  let b := (Module.finBasis F U).reindex (Fintype.equivFinOfCardEq (n := 2) (by simp [hrk]))
  have hv₁ : (b 0).val ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hv₂ : (b 1).val ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  have hv₃ : (b 0 + b 1).val ≠ 0 := fun h ↦ by
    simpa using congrArg (fun v ↦ b.repr v 0) (Subtype.ext h : b 0 + b 1 = 0)
  have hneq : ∀ {x y : U} (hx : x.val ≠ 0) (hy : y.val ≠ 0),
      b.repr x 0 * b.repr y 1 ≠ b.repr x 1 * b.repr y 0 →
      Projectivization.mk F x.val hx ≠ Projectivization.mk F y.val hy := fun {x y} _ _ h hm ↦ by
    rw [Projectivization.mk_eq_mk_iff'] at hm; obtain ⟨a, ha⟩ := hm
    apply h; rw [← (Subtype.ext ha : a • y = x), map_smul, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]; ring
  exact ⟨Projectivization.mk F _ hv₁, Projectivization.mk F _ hv₂, Projectivization.mk F _ hv₃,
    (mk_submodule_le_iff hv₁).mpr (b 0).property, (mk_submodule_le_iff hv₂).mpr (b 1).property,
    (mk_submodule_le_iff hv₃).mpr (b 0 + b 1).property,
    hneq hv₁ hv₂ (by simp), hneq hv₁ hv₃ (by simp), hneq hv₂ hv₃ (by simp)⟩

private noncomputable def projSubtypeEquivSubmodule {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (S : Submodule F V) :
    { p : ℙ F V // p.submodule ≤ S } ≃ { H : Submodule F V // H ≤ S ∧ Module.finrank F H = 1 }
    where
  toFun p := ⟨p.val.submodule, p.property, p.val.finrank_submodule⟩
  invFun H := ⟨Projectivization.mk'' H.val H.property.2, by simp [H.property.1]⟩
  left_inv p := Subtype.ext (Projectivization.mk''_submodule p.val)
  right_inv H := Subtype.ext (Projectivization.submodule_mk'' H.val H.property.2)

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

private lemma line_card_eq_succ_of_proj {P F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S : Submodule F V} (hS : Module.finrank F S = 2)
    (e : P ≃ { p : ℙ F V // p.submodule ≤ S }) : Nat.card P = Nat.card F + 1 := by
  rw [Nat.card_congr (e.trans (projSubtypeEquivSubmodule S)),
    Submodule.natCard_le_and_finrank_eq S 1, hS, qBinom_two_one]

private lemma index_le_finrank_of_strictMono {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} (f : Fin (k + 1) → Submodule F V)
    (hf : ∀ i : Fin k, f i.castSucc < f i.succ) (i : Fin (k + 1)) :
    i.val ≤ Module.finrank F (f i) :=
  Fin.induction (Nat.zero_le _) (fun m ih ↦ by
    have := Submodule.finrank_lt_finrank_of_lt (hf m)
    simp only [Fin.val_succ, Fin.val_castSucc] at *; omega) i

private lemma rank_eq_finrank_of_orderIso {P L F V : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P_iso : Submodule F V → Prop}
    (hdown : ∀ {U W : Submodule F V}, U ≤ W → P_iso W → P_iso U)
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U }) (X : SingularSubspace P L) :
    X.rank = Module.finrank F (e X).val := by
  classical
  let m : ℕ := Module.finrank F (e X).val
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_head, hs_last⟩ :=
      SingularSubspace.exists_compositionSeries_Icc (M := X) (A := ⊥) (B := ⊤) bot_le
    have hr := SingularSubspace.length_compositionSeries_eq s
    rw [hs_head, hs_last, SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot, Nat.add_zero] at hr
    have hlast := index_le_finrank_of_strictMono (fun i ↦ (e (s i).val).val)
      (fun i ↦ e.strictMono (SingularSubspace.Sub.covBy_iff_val_covBy.mp (s.step i)).lt)
      (Fin.last s.length)
    rwa [show (s (Fin.last s.length)).val = X from by
      change s.last.val = X; rw [hs_last, SingularSubspace.Sub.val_top],
      Fin.val_last, hr] at hlast
  · let b := Module.finBasis F (e X).val
    let v : Fin m → V := fun j ↦ (b j).val
    have hv_li : LinearIndependent F v :=
      b.linearIndependent.map' (e X).val.subtype (Submodule.ker_subtype _)
    let U : ∀ k ≤ m, Submodule F V := fun k hk ↦ Submodule.span F (Set.range (v ∘ Fin.castLE hk))
    have hU_le : ∀ {k} (hk : k ≤ m), U k hk ≤ (e X).val := fun _ ↦
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b _).property)
    have hU_rk : ∀ {k} (hk : k ≤ m), Module.finrank F (U k hk) = k := fun hk ↦ by
      rw [finrank_span_eq_card (hv_li.comp (Fin.castLE hk) (Fin.castLE_injective hk)),
        Fintype.card_fin]
    have hU_strict : ∀ {k} (hk : k < m), U k (Nat.le_of_lt hk) < U (k + 1) hk := fun hk ↦
      lt_of_le_of_ne (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩))
        fun heq ↦ by have h1 := hU_rk (Nat.le_of_lt hk); rw [heq] at h1
                     exact absurd (h1.symm.trans (hU_rk hk)) (by simp)
    have hc_rk : ∀ k (hk : k ≤ m), k ≤ (e.symm ⟨U k hk, hdown (hU_le hk) (e X).property⟩).rank :=
      Nat.rec (fun _ ↦ Nat.zero_le _) fun k ih hk ↦ Nat.lt_of_le_of_lt (ih (Nat.le_of_lt hk))
        (SingularSubspace.rank_lt_rank_of_lt (e.symm.strictMono (hU_strict hk)))
    exact (hc_rk m le_rfl).trans (SingularSubspace.rank_mono (e.symm_apply_le.mpr (hU_le le_rfl)))

private def stdIsoSubmodule (F : Type*) [Field F] (n k : ℕ) :
    Submodule F ((Fin n → F) × (Fin n → F)) where
  carrier := { v | (∀ j : Fin n, k ≤ j.val → v.1 j = 0) ∧ v.2 = 0 }
  add_mem' ha hb := ⟨fun j hj ↦ by simp [ha.1 j hj, hb.1 j hj], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, rfl⟩
  smul_mem' c _ ha := ⟨fun j hj ↦ by simp [ha.1 j hj], by simp [ha.2]⟩

private lemma finrank_stdIsoSubmodule {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n) :
    Module.finrank F (stdIsoSubmodule F n k) = k := by
  let φ : (Fin k → F) ≃ₗ[F] stdIsoSubmodule F n k :=
    { toFun := fun f ↦ ⟨(fun j ↦ if h : j.val < k then f ⟨j.val, h⟩ else 0, 0),
        ⟨fun j hj ↦ by simp [Nat.not_lt_of_le hj], rfl⟩⟩
      invFun := fun v i ↦ v.val.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (funext fun j ↦ by
        by_cases h : j.val < k <;> simp [h]) (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (funext fun j ↦ by
        by_cases h : j.val < k <;> simp [h]) (smul_zero _).symm)
      left_inv := fun _ ↦ funext fun i ↦ by simp [i.isLt]
      right_inv := fun v ↦ Subtype.ext (Prod.ext (funext fun j ↦ by
        by_cases h : j.val < k <;> simp [h, fun hn ↦ v.property.1 j
            (Nat.le_of_not_lt hn)]) v.property.2.symm) }
  rw [← φ.finrank_eq, Module.finrank_fin_fun]

private lemma stdIsoSubmodule_lt_succ {F : Type*} [Field F] {n k : ℕ} (hk : k < n) :
    stdIsoSubmodule F n k < stdIsoSubmodule F n (k + 1) := by
  refine lt_of_le_of_ne (fun _ hv ↦ ⟨fun j hj ↦ hv.1 j (le_trans (Nat.le_succ k) hj), hv.2⟩)
    fun h ↦ ?_
  have hmem : (Pi.single (⟨k, hk⟩ : Fin n) (1 : F), (0 : Fin n → F)) ∈
      stdIsoSubmodule F n (k + 1) := ⟨fun j _ ↦ by
    have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by have : j.val = k := congrArg Fin.val heq; omega
    simp [Pi.single_eq_of_ne hne], rfl⟩
  rw [← h] at hmem; have h0 := hmem.1 ⟨k, hk⟩ le_rfl; simp at h0

private lemma bilin_rep_mk_eq_zero_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : V → V → F} (hsmul₂ : ∀ (c : F) (u v : V), B u (c • v) = c * B u v)
    {u v : V} (hv : v ≠ 0) : B u (Projectivization.mk F v hv).rep = 0 ↔ B u v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← ha, Units.smul_def, hsmul₂, mul_eq_zero, or_iff_right a.ne_zero]

private noncomputable def pairingΦ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V → V → F) (hadd₁ : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul₁ : ∀ c u v, B (c • u) v = c * B u v)
    (hadd₂ : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul₂ : ∀ c u v, B u (c • v) = c * B u v) : V →ₗ[F] (V →ₗ[F] F) :=
  (LinearMap.mk₂ F B hadd₁ (fun _ _ _ ↦ by rw [hsmul₁, smul_eq_mul]) hadd₂
    (fun _ _ _ ↦ by rw [hsmul₂, smul_eq_mul])).flip

private lemma pairingΦ_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : V → V → F} {hadd₁ hsmul₁ hadd₂ hsmul₂}
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0) (hsym : ∀ u v, B u v = 0 → B v u = 0) :
    Function.Injective (pairingΦ B hadd₁ hsmul₁ hadd₂ hsmul₂) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  exact hnd v fun w ↦ hsym w v (LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w)

private noncomputable abbrev pairingPerp {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Φ : V →ₗ[F] (V →ₗ[F] F)) (U : Submodule F V) : Submodule F V :=
  LinearMap.ker (U.subtype.dualMap.comp Φ)

private lemma mem_pairingPerp_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Φ : V →ₗ[F] (V →ₗ[F] F)) {U : Submodule F V} {v : V} :
    v ∈ pairingPerp Φ U ↔ ∀ u ∈ U, Φ v u = 0 :=
  ⟨fun hv u hu ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨u, hu⟩,
   fun h ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun u ↦ h u.val u.property)⟩

private lemma finrank_pairingPerp {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Φ : V →ₗ[F] (V →ₗ[F] F)) (hΦ : Function.Injective Φ)
    (U : Submodule F V) :
    Module.finrank F (pairingPerp Φ U) = Module.finrank F V - Module.finrank F U := by
  have hdual : Function.Surjective (U.subtype.dualMap : (V →ₗ[F] F) →ₗ[F] (U →ₗ[F] F)) := by
    obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
    exact fun φ ↦ ⟨φ.comp (U.projectionOnto W hUW),
      LinearMap.ext fun u ↦ congrArg φ (U.projectionOnto_apply_left hUW u)⟩
  have hsurj := hdual.comp ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hΦ)
  have hrn := LinearMap.finrank_range_add_finrank_ker (U.subtype.dualMap.comp Φ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at hrn
  exact Nat.eq_sub_of_add_eq' hrn

private lemma finrank_pairingPerp_prod {F : Type*} [Field F] {n : ℕ}
    (Φ : ((Fin n → F) × (Fin n → F)) →ₗ[F] (((Fin n → F) × (Fin n → F)) →ₗ[F] F))
    (hΦ : Function.Injective Φ) (U : Submodule F ((Fin n → F) × (Fin n → F))) :
    Module.finrank F (pairingPerp Φ U) = 2 * n - Module.finrank F U := by
  rw [finrank_pairingPerp Φ hΦ U, Module.finrank_prod, Module.finrank_fin_fun, two_mul]

private lemma existsUnique_proj_ker_of_finrank_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {U : Submodule F V} (hU : Module.finrank F U = 2)
    (ψ : U →ₗ[F] F) (hψ : ψ ≠ 0) :
    ∃! q : ℙ F V, ∃ hq : q.submodule ≤ U, ψ ⟨q.rep, submodule_le_iff_rep_mem.mp hq⟩ = 0 := by
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
    obtain ⟨v, hv⟩ := not_forall.mp fun h ↦ hψ (LinearMap.ext h)
    exact ⟨(y * (ψ v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
  have hK_rk : Module.finrank F ((LinearMap.ker ψ).map U.subtype) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrange, finrank_top, Module.finrank_self, hU] at hrn
    rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype _).symm.finrank_eq]; omega
  let q₀ := Projectivization.mk'' _ hK_rk
  refine ⟨q₀, ⟨(Projectivization.submodule_mk'' _ hK_rk).symm ▸ Submodule.map_subtype_le U _, by
    obtain ⟨⟨u, _⟩, hu_ker, hu_eq⟩ := (Projectivization.submodule_mk'' _ hK_rk ▸
      submodule_le_iff_rep_mem.mp (le_rfl : q₀.submodule ≤ q₀.submodule) : q₀.rep ∈ _)
    exact (congrArg ψ (Subtype.ext hu_eq.symm)).trans (LinearMap.mem_ker.mp hu_ker)⟩,
    fun q' ⟨hq'U, hq'ker⟩ ↦ Projectivization.submodule_injective (by
      rw [Projectivization.submodule_mk'']
      exact Submodule.eq_of_le_of_finrank_eq (submodule_le_iff_rep_mem.mpr
        ⟨⟨q'.rep, submodule_le_iff_rep_mem.mp hq'U⟩, hq'ker, rfl⟩)
        (by rw [q'.finrank_submodule, hK_rk]))⟩

private lemma mkIsPolarSpace {P L F V : Type*} [Membership P L] [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (toProj : P → ℙ F V) (injP : Function.Injective toProj)
    (toSub : L → Submodule F V) (injL : Function.Injective toSub)
    (hrk2 : ∀ l : L, Module.finrank F (toSub l) = 2)
    (hmem : ∀ p l, p ∈ l ↔ (toProj p).submodule ≤ toSub l) (hne : Nonempty P)
    (hpt_of_sub : ∀ (l : L) (q : ℙ F V), q.submodule ≤ toSub l → ∃ p : P, toProj p = q)
    (hself_line : ∀ p : P, ∃ l : L, p ∈ l) (ψ_map : P → (l : L) → toSub l →ₗ[F] F)
    (hψ_iff : ∀ (p : P) (l : L) (q : P) (hq : q ∈ l),
      ψ_map p l ⟨(toProj q).rep, submodule_le_iff_rep_mem.mp ((hmem q l).mp hq)⟩ = 0 ↔
        Collinear L p q)
    (hnoncol : ∀ p : P, ∃ q : P, ¬ Collinear L p q) : IsPolarSpace P L where
  eq_or_eq {p₁ p₂ l₁ l₂} hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂ :=
    (eq_or_ne p₁ p₂).elim Or.inl fun h12 ↦ Or.inr (injL ((span_rep_pair_eq_of_finrank_two
      (fun h ↦ h12 (injP h)) ((hmem p₁ l₁).mp hp₁l₁) ((hmem p₂ l₁).mp hp₂l₁) (hrk2 l₁)).symm.trans
      (span_rep_pair_eq_of_finrank_two (fun h ↦ h12 (injP h)) ((hmem p₁ l₂).mp hp₁l₂)
        ((hmem p₂ l₂).mp hp₂l₂) (hrk2 l₂))))
  nonempty_points := hne
  three_le_pointsOn l := by
    obtain ⟨q₁, q₂, q₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      exists_three_proj_points_of_finrank_two (hrk2 l)
    obtain ⟨p₁, hp₁⟩ := hpt_of_sub l q₁ h₁; obtain ⟨p₂, hp₂⟩ := hpt_of_sub l q₂ h₂
    obtain ⟨p₃, hp₃⟩ := hpt_of_sub l q₃ h₃
    exact ⟨p₁, p₂, p₃, (hmem p₁ l).mpr (hp₁ ▸ h₁), (hmem p₂ l).mpr (hp₂ ▸ h₂),
      (hmem p₃ l).mpr (hp₃ ▸ h₃), fun h ↦ h₁₂ (hp₁ ▸ hp₂ ▸ congrArg toProj h),
      fun h ↦ h₁₃ (hp₁ ▸ hp₃ ▸ congrArg toProj h), fun h ↦ h₂₃ (hp₂ ▸ hp₃ ▸ congrArg toProj h)⟩
  one_le_linesThrough := hself_line
  collinear_or_existsUnique p l := by
    by_cases hψ : ψ_map p l = 0
    · exact Or.inl fun q hql ↦ (hψ_iff p l q hql).mp (LinearMap.congr_fun hψ _)
    · obtain ⟨q₀, ⟨hq₀l, hq₀ker⟩, huniq⟩ := existsUnique_proj_ker_of_finrank_two (hrk2 l) _ hψ
      obtain ⟨q, hq⟩ := hpt_of_sub l q₀ hq₀l; have hql : q ∈ l := (hmem q l).mpr (hq ▸ hq₀l)
      exact Or.inr ⟨q, ⟨hql, (hψ_iff p l q hql).mp ((congrArg (ψ_map p l)
        (Subtype.ext (congrArg Projectivization.rep hq))).trans hq₀ker)⟩,
        fun q' ⟨hq'l, hq'col⟩ ↦ injP (hq.symm ▸ huniq (toProj q')
          ⟨(hmem q' l).mp hq'l, (hψ_iff p l q' hq'l).mpr hq'col⟩)⟩
  not_collinear_univ := hnoncol

private lemma exists_veblenYoung_vector {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b c d p : ℙ F V} (hac_ne : a ≠ c) (hpb : p ≠ b)
    (hp_ab : p.rep ∈ Submodule.span F {a.rep, b.rep})
    (hp_cd : p.rep ∈ Submodule.span F {c.rep, d.rep}) : ∃ w : V, w ≠ 0 ∧
      w ∈ Submodule.span F {a.rep, c.rep} ∧ w ∈ Submodule.span F {b.rep, d.rep} := by
  obtain ⟨α, β, hab_eq⟩ := Submodule.mem_span_pair.mp hp_ab
  obtain ⟨γ, δ, hcd_eq⟩ := Submodule.mem_span_pair.mp hp_cd
  have hα : α ≠ 0 := fun h ↦ hpb (eq_of_rep_eq_smul (by rwa [h, zero_smul, zero_add] at hab_eq))
  have hsp : ∀ {x y : V} (r s : F), r • x - s • y ∈ Submodule.span F {x, y} := fun r s ↦
    Submodule.sub_mem _ (Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  refine ⟨α • a.rep - γ • c.rep, fun hw ↦ hac_ne (eq_of_rep_eq_smul (c := α⁻¹ * γ) (by
    rw [mul_smul, ← sub_eq_zero.mp hw, smul_smul, inv_mul_cancel₀ hα, one_smul])), hsp α γ, ?_⟩
  rw [sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (δ • _)]; exact hab_eq.trans hcd_eq.symm),
    Set.pair_comm b.rep d.rep]; exact hsp δ β

private lemma mkIsProjectivePolarSpace {P L F V : Type*} [Membership P L] [IsPolarSpace P L]
    {n : ℕ} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (toProj : P → ℙ F V) (injP : Function.Injective toProj)
    (toSub : L → Submodule F V) (hrk2 : ∀ l : L, Module.finrank F (toSub l) = 2)
    (hmem : ∀ p l, p ∈ l ↔ (toProj p).submodule ≤ toSub l)
    (mkLine : ∀ p q : P, p ≠ q → Collinear L p q →
      ∃ l : L, toSub l = Submodule.span F {(toProj p).rep, (toProj q).rep} ∧ p ∈ l ∧ q ∈ l)
    (mkPt_of_line : ∀ (l : L) (v : V) (hv : v ≠ 0), v ∈ toSub l →
      ∃ p : P, toProj p = Projectivization.mk F v hv ∧ p ∈ l) {P_iso : Submodule F V → Prop}
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U })
    (hmax : ∀ {U : Submodule F V}, P_iso U → Module.finrank F U ≤ n)
    (hchain : ∃ c : LTSeries (SingularSubspace P L), c.length = n) :
    IsProjectivePolarSpace P L n := by
  have hVY : HasSingularVeblenYoung P L := ⟨fun {a b c d p lab lcd} hac _ _ hbd hab hcd hac_ne
      hpb halab hblab hplab hclcd hdlcd hplcd ↦ by
    by_cases hbd_eq : b = d
    · subst hbd_eq; have heq := PartialLinear.eq_of_ne_point hpb.symm hblab hplab hdlcd hplcd
      subst heq; exact ⟨a, lab, lab, halab, hclcd, hblab, hblab, halab, halab⟩
    · obtain ⟨w, hw0, hw_ac, hw_bd⟩ := exists_veblenYoung_vector
        (fun h ↦ hac_ne (injP h)) (fun h ↦ hpb (injP h))
        ((span_rep_pair_eq_of_finrank_two (fun h ↦ hab (injP h)) ((hmem a lab).mp halab)
          ((hmem b lab).mp hblab) (hrk2 lab)) ▸
          submodule_le_iff_rep_mem.mp ((hmem p lab).mp hplab))
        ((span_rep_pair_eq_of_finrank_two (fun h ↦ hcd (injP h)) ((hmem c lcd).mp hclcd)
          ((hmem d lcd).mp hdlcd) (hrk2 lcd)) ▸
          submodule_le_iff_rep_mem.mp ((hmem p lcd).mp hplcd))
      obtain ⟨lac, hlac_eq, halac, hclac⟩ := mkLine a c hac_ne hac
      obtain ⟨lbd, hlbd_eq, hblbd, hdlbd⟩ := mkLine b d hbd_eq hbd
      obtain ⟨q, hq_eq, hqlac⟩ := mkPt_of_line lac w hw0 (hlac_eq ▸ hw_ac)
      exact ⟨q, lac, lbd, halac, hclac, hblbd, hdlbd, hqlac,
        (hmem q lbd).mpr (by rw [hq_eq, mk_submodule_le_iff hw0, hlbd_eq]; exact hw_bd)⟩⟩
  exact ⟨fun c ↦ (Fin.val_last c.length ▸ index_le_finrank_of_strictMono
    (fun i ↦ (e (c i)).val) (fun i ↦ e.strictMono (c.step i)) (Fin.last c.length)).trans
    (hmax (e (c (Fin.last c.length))).property), hchain⟩

private lemma span_pair_isCompl_ker_pairingMap {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Φ : V →ₗ[F] (V →ₗ[F] F))
    (hΦ : Function.Injective Φ) {u v : V} (hli : LinearIndependent F ![u, v])
    (huu : Φ u u = 0) (hvv : Φ v v = 0) (huv : Φ u v ≠ 0) (hvu : Φ v u ≠ 0) :
    let S := Submodule.span F {u, v}
    let Sperp := pairingPerp Φ S
    S ⊓ Sperp = ⊥ ∧ S ⊔ Sperp = ⊤ := by
  intro S Sperp; have hS_rk : Module.finrank F S = 2 := finrank_span_pair_of_li hli
  have hdisj : S ⊓ Sperp = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxS, hxP⟩; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxS
    have hxP' := (mem_pairingPerp_iff Φ).mp hxP
    have hu0 := hxP' u (Submodule.subset_span (Set.mem_insert _ _))
    have hv0 := hxP' v (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, hvv, mul_zero, zero_add, add_zero] at hu0 hv0
    simp [(mul_eq_zero.mp hv0).resolve_right huv, (mul_eq_zero.mp hu0).resolve_right hvu]
  refine ⟨hdisj, Submodule.eq_top_of_finrank_eq ?_⟩
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq S Sperp
  have := hS_rk ▸ Submodule.finrank_le S
  rw [hdisj, finrank_bot, add_zero, finrank_pairingPerp Φ hΦ S, hS_rk] at hgr; omega

private lemma perp_ortho_of_hyperbolicLine {P L F V : Type*} [Membership P L]
    [Field F] [AddCommGroup V] [Module F V] {B : V → V → F} (Φ : V →ₗ[F] (V →ₗ[F] F))
    (hΦ : ∀ x y, Φ y x = B x y) (hsmul₂ : ∀ (c : F) (u v : V), B u (c • v) = c * B u v)
    (hadd₁ : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v) (toProj : P → ℙ F V)
    (hcol : ∀ a b : P, Collinear L a b ↔ B (toProj a).rep (toProj b).rep = 0) {p q r : P}
    (hr : ∀ w : P, Collinear L p w → Collinear L q w → Collinear L r w) {s t u : V}
    (hst : s + t = (toProj r).rep) (hs : s ∈ Submodule.span F {(toProj p).rep, (toProj q).rep})
    (hu : u ∈ pairingPerp Φ (Submodule.span F {(toProj p).rep, (toProj q).rep}))
    (hu_pt : ∀ (hu0 : u ≠ 0), ∃ upt : P, toProj upt = Projectivization.mk F u hu0) :
    B t u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa using hsmul₂ 0 t 0
  · obtain ⟨upt, hupt⟩ := hu_pt hu0; have huker := (mem_pairingPerp_iff Φ).mp hu
    have hpt : ∀ {x : P}, (toProj x).rep ∈ Submodule.span F {(toProj p).rep, (toProj q).rep} →
        Collinear L x upt := fun {x} hx ↦ (hcol x upt).mpr (by
      rw [hupt, bilin_rep_mk_eq_zero_iff hsmul₂ hu0, ← hΦ]; exact huker _ hx)
    have hru := (hcol r upt).mp (hr upt (hpt (Submodule.subset_span (Set.mem_insert _ _)))
      (hpt (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    rwa [hupt, bilin_rep_mk_eq_zero_iff hsmul₂ hu0, ← hst, hadd₁, ← hΦ s u, huker s hs,
      zero_add] at hru

private lemma card_eq_two_of_eq_or {α : Type*} {a b : α} (hab : a ≠ b)
    (h : ∀ x : α, x = a ∨ x = b) : Nat.card α = 2 := by
  classical
  let e : α ≃ Bool :=
    { toFun := fun x ↦ decide (x = a), invFun := fun t ↦ if t then a else b
      left_inv := fun x ↦ by rcases h x with rfl | rfl <;> simp [hab.symm]
      right_inv := fun t ↦ by cases t <;> simp [hab.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private noncomputable def mkSubspaceOrderIso {P L F V : Type*} [Membership P L]
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (toProj : P → ℙ F V) (injP : Function.Injective toProj)
    (toSub : L → Submodule F V) (hrk2 : ∀ l : L, Module.finrank F (toSub l) = 2)
    (hmem : ∀ p l, p ∈ l ↔ (toProj p).submodule ≤ toSub l) (Iso : Submodule F V → Prop)
    (hIso_L : ∀ l : L, Iso (toSub l)) (hmk_pt : ∀ {U : Submodule F V}, Iso U → ∀ (v : V)
      (hv : v ≠ 0), v ∈ U → ∃ p : P, toProj p = Projectivization.mk F v hv)
    (hIso_to_col : ∀ {U : Submodule F V}, Iso U → ∀ p q : P,
      (toProj p).submodule ≤ U → (toProj q).submodule ≤ U → Collinear L p q)
    (hcol_to_Iso : ∀ U : Submodule F V, (∀ v ∈ U, ∀ hv : v ≠ 0,
      ∃ p : P, toProj p = Projectivization.mk F v hv) → (∀ p q : P,
        (toProj p).submodule ≤ U → (toProj q).submodule ≤ U → Collinear L p q) → Iso U) :
    SingularSubspace P L ≃o { U : Submodule F V // Iso U } :=
  let subOf : SingularSubspace P L → Submodule F V := fun X ↦
    { carrier := { v | v = 0 ∨ ∃ p ∈ X, v ∈ (toProj p).submodule }
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦
        hv₁.elim (fun h ↦ by subst h; simpa using hv₂) fun ⟨p₁, hp₁, hv₁p⟩ ↦
        hv₂.elim (fun h ↦ by subst h; simpa using hv₁) fun ⟨p₂, hp₂, hv₂p⟩ ↦ by
          by_cases hpeq : p₁ = p₂
          · exact Or.inr ⟨p₁, hp₁, (toProj p₁).submodule.add_mem hv₁p (hpeq ▸ hv₂p)⟩
          · refine (eq_or_ne (v₁ + v₂) 0).elim Or.inl fun h12 ↦ ?_
            obtain ⟨l, hpl₁, hpl₂⟩ := X.collinear hp₁ hp₂
            have hv₁₂l := (toSub l).add_mem (((hmem p₁ l).mp hpl₁) hv₁p)
              (((hmem p₂ l).mp hpl₂) hv₂p)
            obtain ⟨p₁₂, hp₁₂_eq⟩ := hmk_pt (hIso_L l) (v₁ + v₂) h12 hv₁₂l
            exact Or.inr ⟨p₁₂, X.mem_of_line hpeq hp₁ hp₂ hpl₁ hpl₂
              ((hmem p₁₂ l).mpr (hp₁₂_eq ▸ (mk_submodule_le_iff h12).mpr hv₁₂l)),
              hp₁₂_eq ▸ (mk_submodule_le_iff h12).mp le_rfl⟩
      zero_mem' := Or.inl rfl
      smul_mem' := fun c _ hv ↦ hv.elim (fun h ↦ by subst h; simp) fun ⟨p, hp, hvp⟩ ↦
        Or.inr ⟨p, hp, (toProj p).submodule.smul_mem c hvp⟩ }
  have mem_subOf : ∀ {X : SingularSubspace P L} {r : P}, (toProj r).submodule ≤ subOf X ↔ r ∈ X :=
    fun {X r} ↦ ⟨fun hr ↦ (submodule_le_iff_rep_mem.mp hr).elim
        (fun h0 ↦ absurd h0 (toProj r).rep_ne_zero)
        fun ⟨p, hp, hrp⟩ ↦ (injP (Projectivization.submodule_injective
          (Submodule.eq_of_le_of_finrank_eq (submodule_le_iff_rep_mem.mpr hrp)
            (by rw [(toProj r).finrank_submodule, (toProj p).finrank_submodule])))) ▸ hp,
      fun hr ↦ submodule_le_iff_rep_mem.mpr (Or.inr ⟨r, hr, submodule_le_iff_rep_mem.mp le_rfl⟩)⟩
  { toFun := fun X ↦ ⟨subOf X, hcol_to_Iso (subOf X)
      (fun _ hv hv0 ↦ hv.elim (fun h ↦ absurd h hv0) fun ⟨p, _, hvp⟩ ↦
        ⟨p, Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq
          ((mk_submodule_le_iff hv0).mpr hvp) ((Projectivization.finrank_submodule _).trans
            (Projectivization.finrank_submodule _).symm)).symm⟩)
      (fun p q hp hq ↦ X.collinear (mem_subOf.mp hp) (mem_subOf.mp hq))⟩
    invFun := fun U ↦ ⟨⟨{ p : P | (toProj p).submodule ≤ U.val },
      fun {p q l} hpq hp hq hpl hql r hr ↦ le_trans ((hmem r l).mp hr) (by
        rw [← span_rep_pair_eq_of_finrank_two (fun h ↦ hpq (injP h)) ((hmem p l).mp hpl)
          ((hmem q l).mp hql) (hrk2 l), Submodule.span_le, Set.insert_subset_iff,
          Set.singleton_subset_iff]
        exact ⟨submodule_le_iff_rep_mem.mp hp, submodule_le_iff_rep_mem.mp hq⟩)⟩,
      fun p q hp hq ↦ hIso_to_col U.property p q hp hq⟩
    left_inv := fun X ↦ by ext p; exact mem_subOf
    right_inv := fun U ↦ Subtype.ext (Submodule.ext fun v ↦
      ⟨fun hv ↦ hv.elim (fun h ↦ h ▸ U.val.zero_mem) fun ⟨_, hp, hvp⟩ ↦ hp hvp,
      fun hv ↦ (eq_or_ne v 0).elim Or.inl fun hv0 ↦ by
        obtain ⟨p, hp_eq⟩ := hmk_pt U.property v hv0 hv
        exact Or.inr ⟨p, (hp_eq ▸ (mk_submodule_le_iff hv0).mpr hv : (toProj p).submodule ≤ U.val),
          hp_eq ▸ (mk_submodule_le_iff hv0).mp le_rfl⟩⟩)
    map_rel_iff' := fun {X₁ X₂} ↦ ⟨fun h p hpX₁ ↦ mem_subOf.mp (le_trans (mem_subOf.mpr hpX₁) h),
      fun h _ hv ↦ hv.elim Or.inl fun ⟨p, hp, hvp⟩ ↦ Or.inr ⟨p, h hp, hvp⟩⟩ }

end SharedProjectiveHelpers

section SymplecticPolarSpace

open Projectivization

/-- Points of $W(2n - 1, F)$: projective points of $\mathbb{P}(F^n \times F^n)$. -/
structure SymplecticPolarPoint (F : Type*) [Field F] (n : ℕ) where
  /-- Underlying projective point. -/
  val : ℙ F ((Fin n → F) × (Fin n → F))

namespace SymplecticPolarPoint

/-- `SymplecticPolarPoint.val` is injective. -/
theorem val_injective {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (SymplecticPolarPoint.val (F := F) (n := n))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Two points of $W(2n - 1, F)$ are equal iff their underlying projective points coincide. -/
@[ext] theorem ext {F : Type*} [Field F] {n : ℕ} {p q : SymplecticPolarPoint F n}
    (h : p.val = q.val) : p = q := val_injective h

/-- Two points of $W(2n - 1, F)$ are equal iff their underlying projective points coincide. -/
@[simp] theorem val_inj {F : Type*} [Field F] {n : ℕ} {p q : SymplecticPolarPoint F n} :
    p.val = q.val ↔ p = q := val_injective.eq_iff

/-- Construct a point of $W(2n - 1, F)$ from a nonzero vector in $F^n \times F^n$. -/
@[expose] def mkPoint {F : Type*} [Field F] {n : ℕ} (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0) :
    SymplecticPolarPoint F n := ⟨Projectivization.mk F v hv⟩

/-- Definitional unfolding of `PolarSpace.SymplecticPolarPoint.mkPoint`. -/
theorem mkPoint_def {F : Type*} [Field F] {n : ℕ} (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0) :
    mkPoint v hv = ⟨Projectivization.mk F v hv⟩ := rfl

/-- Underlying projective point of `SymplecticPolarPoint.mkPoint`. -/
@[simp, grind =] theorem val_mkPoint {F : Type*} [Field F] {n : ℕ}
    (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0) :
    (mkPoint v hv).val = Projectivization.mk F v hv := rfl

/-- Equivalence between `SymplecticPolarPoint F n` and $\mathbb{P}(F^n \times F^n)$. -/
@[expose] def equiv (F : Type*) [Field F] (n : ℕ) :
    SymplecticPolarPoint F n ≃ ℙ F ((Fin n → F) × (Fin n → F)) where
  toFun p := p.val; invFun p := ⟨p⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Forward application of `SymplecticPolarPoint.equiv`. -/
@[simp] theorem equiv_apply {F : Type*} [Field F] {n : ℕ} (p : SymplecticPolarPoint F n) :
    equiv F n p = p.val := rfl

/-- Inverse application of `SymplecticPolarPoint.equiv`. -/
@[simp] theorem equiv_symm_apply {F : Type*} [Field F] {n : ℕ}
    (p : ℙ F ((Fin n → F) × (Fin n → F))) : (equiv F n).symm p = ⟨p⟩ := rfl

/-- Finiteness of `SymplecticPolarPoint F n` over a finite field $F$. -/
instance instFinite {F : Type*} [Field F] [Finite F] {n : ℕ} :
    Finite (SymplecticPolarPoint F n) :=
  Finite.of_injective SymplecticPolarPoint.val SymplecticPolarPoint.val_injective

end SymplecticPolarPoint

/-- Lines of $W(2n - 1, F)$: totally isotropic $2$-dimensional subspaces of $F^n \times F^n$. -/
structure SymplecticPolarLine (F : Type*) [Field F] (n : ℕ) where
  /-- Underlying $2$-dimensional totally isotropic subspace. -/
  val : Submodule F ((Fin n → F) × (Fin n → F))
  /-- Dimension two over $F$. -/
  finrank_eq : Module.finrank F val = 2
  /-- Total isotropy with respect to `Projectivization.symplecticPolarForm`. -/
  isotropic : IsSymplecticIsotropic val

namespace SymplecticPolarLine

/-- `SymplecticPolarLine.val` is injective. -/
theorem val_injective {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (SymplecticPolarLine.val (F := F) (n := n))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two lines of $W(2n - 1, F)$ are equal iff their underlying subspaces coincide. -/
@[ext] theorem ext {F : Type*} [Field F] {n : ℕ} {l₁ l₂ : SymplecticPolarLine F n}
    (h : l₁.val = l₂.val) : l₁ = l₂ := val_injective h

/-- Two lines of $W(2n - 1, F)$ are equal iff their underlying subspaces coincide. -/
@[simp] theorem val_inj {F : Type*} [Field F] {n : ℕ} {l₁ l₂ : SymplecticPolarLine F n} :
    l₁.val = l₂.val ↔ l₁ = l₂ := val_injective.eq_iff

end SymplecticPolarLine

/-- Incidence in $W(2n - 1, F)$: projective point inclusion `p.val.submodule ≤ l.val`. -/
instance instMembershipSymplecticPolar (F : Type*) [Field F] (n : ℕ) :
    Membership (SymplecticPolarPoint F n) (SymplecticPolarLine F n) where
  mem l p := p.val.submodule ≤ l.val

/-- Unfolding of point–line incidence in $W(2n - 1, F)$. -/
@[simp, grind =] theorem mem_symplecticPolarLine_iff {F : Type*} [Field F] {n : ℕ}
    {p : SymplecticPolarPoint F n} {l : SymplecticPolarLine F n} :
    p ∈ l ↔ p.val.submodule ≤ l.val := Iff.rfl

private lemma mem_symplecticPolarLine_iff_rep {F : Type*} [Field F] {n : ℕ}
    {p : SymplecticPolarPoint F n} {l : SymplecticPolarLine F n} : p ∈ l ↔ p.val.rep ∈ l.val :=
  mem_symplecticPolarLine_iff.trans submodule_le_iff_rep_mem

private lemma symp_add_l {F : Type*} [Field F] {n : ℕ} (u₁ u₂ v : (Fin n → F) × (Fin n → F)) :
    symplecticPolarForm (u₁ + u₂) v = symplecticPolarForm u₁ v + symplecticPolarForm u₂ v :=
  hermitianPolarForm_add_left (RingHom.id F) u₁ u₂ v

private lemma symp_smul_l {F : Type*} [Field F] {n : ℕ} (c : F)
    (u v : (Fin n → F) × (Fin n → F)) :
    symplecticPolarForm (c • u) v = c * symplecticPolarForm u v :=
  hermitianPolarForm_smul_left (RingHom.id F) c u v

private lemma symp_add_r {F : Type*} [Field F] {n : ℕ} (u v₁ v₂ : (Fin n → F) × (Fin n → F)) :
    symplecticPolarForm u (v₁ + v₂) = symplecticPolarForm u v₁ + symplecticPolarForm u v₂ :=
  hermitianPolarForm_add_right (RingHom.id F) u v₁ v₂

private lemma symp_smul_r {F : Type*} [Field F] {n : ℕ} (c : F)
    (u v : (Fin n → F) × (Fin n → F)) :
    symplecticPolarForm u (c • v) = c * symplecticPolarForm u v :=
  hermitianPolarForm_smul_right (RingHom.id F) c u v

private lemma symplectic_nondegenerate {F : Type*} [Field F] {n : ℕ}
    {v : (Fin n → F) × (Fin n → F)}
    (hv : ∀ w : (Fin n → F) × (Fin n → F), symplecticPolarForm v w = 0) : v = 0 :=
  Prod.ext (funext fun i ↦ by simpa [symplecticPolarForm_apply] using hv (0, Pi.single i 1))
    (funext fun i ↦ by simpa [symplecticPolarForm_apply] using hv (Pi.single i 1, 0))

private lemma isSymplecticIsotropic_span_pair {F : Type*} [Field F] {n : ℕ}
    {u v : (Fin n → F) × (Fin n → F)} (huv : symplecticPolarForm u v = 0) :
    IsSymplecticIsotropic (Submodule.span F {u, v}) := by
  rw [isSymplecticIsotropic_iff]; intro x hx y hy
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  have hvu : symplecticPolarForm v u = 0 := by rw [symplecticPolarForm_swap, huv, neg_zero]
  simp only [symp_add_l, symp_add_r, symp_smul_l, symp_smul_r, symplecticPolarForm_self, huv,
    hvu, mul_zero, add_zero]

private noncomputable def symplecticΦ (F : Type*) [Field F] (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) →ₗ[F] (((Fin n → F) × (Fin n → F)) →ₗ[F] F) :=
  pairingΦ symplecticPolarForm symp_add_l symp_smul_l symp_add_r symp_smul_r

private lemma symplecticΦ_injective {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (symplecticΦ F n) :=
  pairingΦ_injective (fun _ ↦ symplectic_nondegenerate) fun _ _ h ↦ by
    rw [symplecticPolarForm_swap, h, neg_zero]

private noncomputable abbrev sympPerp {F : Type*} [Field F] {n : ℕ} :
    Submodule F ((Fin n → F) × (Fin n → F)) → Submodule F ((Fin n → F) × (Fin n → F)) :=
  pairingPerp (symplecticΦ F n)

private lemma mem_sympPerp_iff {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F ((Fin n → F) × (Fin n → F))} {v : (Fin n → F) × (Fin n → F)} :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symplecticPolarForm u v = 0 := mem_pairingPerp_iff _

/-- Two points of $W(2n - 1, F)$ ($n \ge 2$) are collinear if and only if their homogeneous
representatives are orthogonal with respect to `Projectivization.symplecticPolarForm`. -/
theorem symplecticPolar_collinear_iff {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (p q : SymplecticPolarPoint F n) :
    Collinear (SymplecticPolarLine F n) p q ↔ symplecticPolarForm p.val.rep q.val.rep = 0 := by
  refine ⟨fun ⟨l, hp, hq⟩ ↦ l.isotropic _ (mem_symplecticPolarLine_iff_rep.mp hp) _
      (mem_symplecticPolarLine_iff_rep.mp hq), fun hω ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨w, hw⟩ := not_forall.mp fun h ↦ by
      have hle := Submodule.finrank_mono (show sympPerp (F ∙ p.val.rep) ≤ F ∙ p.val.rep from h)
      rw [finrank_pairingPerp_prod _ symplecticΦ_injective,
        finrank_span_singleton p.val.rep_ne_zero] at hle; omega
    obtain ⟨hwker, hwspan⟩ := Classical.not_imp.mp hw
    have hli : LinearIndependent F ![p.val.rep, w] := (LinearIndependent.pair_iff'
      p.val.rep_ne_zero).mpr fun a ha ↦ hwspan (ha ▸ Submodule.smul_mem _ a
        (Submodule.mem_span_singleton_self _))
    have hp_mem : p ∈ (⟨Submodule.span F {p.val.rep, w}, finrank_span_pair_of_li hli,
        isSymplecticIsotropic_span_pair (mem_sympPerp_iff.mp hwker _
          (Submodule.mem_span_singleton_self _))⟩ : SymplecticPolarLine F n) :=
      mem_symplecticPolarLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _))
    exact ⟨_, hp_mem, hp_mem⟩
  · exact ⟨⟨Submodule.span F {p.val.rep, q.val.rep},
        finrank_span_pair_of_ne fun h ↦ hpq (SymplecticPolarPoint.ext h),
        isSymplecticIsotropic_span_pair hω⟩,
      mem_symplecticPolarLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _)),
      mem_symplecticPolarLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩

/-- For $n \ge 2$, $W(2n - 1, F)$ satisfies the Buekenhout–Shult polar space axioms. -/
theorem symplecticPolar_isPolarSpace {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsPolarSpace (SymplecticPolarPoint F n) (SymplecticPolarLine F n) :=
  mkIsPolarSpace SymplecticPolarPoint.val SymplecticPolarPoint.val_injective
    SymplecticPolarLine.val SymplecticPolarLine.val_injective (fun l ↦ l.finrank_eq)
    (fun _ _ ↦ mem_symplecticPolarLine_iff)
    ⟨SymplecticPolarPoint.mkPoint (Pi.single (⟨0, by omega⟩ : Fin n) (1 : F), (0 : Fin n → F))
      (fun h ↦ by have h0 := congr_fun (congrArg Prod.fst h) ⟨0, by omega⟩; simp at h0)⟩
    (fun _ q _ ↦ ⟨⟨q⟩, rfl⟩)
    (fun p ↦ by obtain ⟨l, hl, _⟩ := (symplecticPolar_collinear_iff hn p p).mpr
                  (symplecticPolarForm_self p.val.rep); exact ⟨l, hl⟩)
    (fun p _ ↦ { toFun := fun v ↦ symplecticPolarForm p.val.rep v.val
                 map_add' := fun _ _ ↦ symp_add_r ..
                 map_smul' := fun c v ↦ by
                   change symplecticPolarForm p.val.rep (c • v.val) = _
                   rw [symp_smul_r, smul_eq_mul, RingHom.id_apply] })
    (fun p _ q _ ↦ (symplecticPolar_collinear_iff hn p q).symm)
    (fun p ↦ by
      obtain ⟨w, hw⟩ := not_forall.mp fun hall ↦ p.val.rep_ne_zero (symplectic_nondegenerate hall)
      have hw0 : w ≠ 0 := by rintro rfl; simp [symplecticPolarForm_apply] at hw
      exact ⟨SymplecticPolarPoint.mkPoint w hw0, fun hc ↦ hw ((bilin_rep_mk_eq_zero_iff
        symp_smul_r hw0).mp ((symplecticPolar_collinear_iff hn _ _).mp hc))⟩)

/-- Order isomorphism between singular subspaces of $W(2n - 1, F)$ ($n \ge 2$) and totally
isotropic subspaces of $F^n \times F^n$. -/
noncomputable def symplecticSubspaceOrderIso {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    SingularSubspace (SymplecticPolarPoint F n) (SymplecticPolarLine F n) ≃o
      { U : Submodule F ((Fin n → F) × (Fin n → F)) // IsSymplecticIsotropic U } :=
  mkSubspaceOrderIso SymplecticPolarPoint.val SymplecticPolarPoint.val_injective
    SymplecticPolarLine.val (fun l ↦ l.finrank_eq) (fun _ _ ↦ mem_symplecticPolarLine_iff)
    IsSymplecticIsotropic (fun l ↦ l.isotropic)
    (fun _ v hv _ ↦ ⟨SymplecticPolarPoint.mkPoint v hv, SymplecticPolarPoint.val_mkPoint v hv⟩)
    (fun hU p q hp hq ↦ (symplecticPolar_collinear_iff hn p q).mpr
      (hU p.val.rep (submodule_le_iff_rep_mem.mp hp) q.val.rep (submodule_le_iff_rep_mem.mp hq)))
    (fun _ hmk hcol ↦ isSymplecticIsotropic_iff.mpr fun x hx y hy ↦
      (eq_or_ne x 0).elim (by rintro rfl; simp [symplecticPolarForm_apply]) fun hx0 ↦
      (eq_or_ne y 0).elim (by rintro rfl; simp [symplecticPolarForm_apply]) fun hy0 ↦ by
        obtain ⟨p, hp⟩ := hmk x hx hx0; obtain ⟨q, hq⟩ := hmk y hy hy0
        have hc := (symplecticPolar_collinear_iff hn p q).mp (hcol p q
          (hp ▸ (mk_submodule_le_iff hx0).mpr hx) (hq ▸ (mk_submodule_le_iff hy0).mpr hy))
        rw [hp, hq, bilin_rep_mk_eq_zero_iff symp_smul_r hy0, symplecticPolarForm_swap,
          neg_eq_zero, bilin_rep_mk_eq_zero_iff symp_smul_r hx0, symplecticPolarForm_swap,
          neg_eq_zero] at hc; exact hc)

/-- For $n \ge 2$, $W(2n - 1, F)$ is a projective polar space of rank $n$. -/
theorem symplecticPolar_isProjectivePolarSpace {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsProjectivePolarSpace (SymplecticPolarPoint F n) (SymplecticPolarLine F n) n := by
  have := symplecticPolar_isPolarSpace (F := F) hn
  let e := symplecticSubspaceOrderIso (F := F) hn
  have hiso : ∀ k, IsSymplecticIsotropic (stdIsoSubmodule F n k) := fun _ ↦
    isSymplecticIsotropic_iff.mpr fun _ hv₁ _ hv₂ ↦ by
      simp [symplecticPolarForm_apply, hv₁.2, hv₂.2]
  exact mkIsProjectivePolarSpace SymplecticPolarPoint.val SymplecticPolarPoint.val_injective
    SymplecticPolarLine.val (fun l ↦ l.finrank_eq) (fun _ _ ↦ mem_symplecticPolarLine_iff)
    (fun p q hpq hcol ↦ ⟨⟨Submodule.span F {p.val.rep, q.val.rep},
        finrank_span_pair_of_ne fun h ↦ hpq (SymplecticPolarPoint.ext h),
        isSymplecticIsotropic_span_pair ((symplecticPolar_collinear_iff hn p q).mp hcol)⟩, rfl,
      mem_symplecticPolarLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _)),
      mem_symplecticPolarLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩)
    (fun l v hv hvl ↦ ⟨SymplecticPolarPoint.mkPoint v hv, SymplecticPolarPoint.val_mkPoint _ _,
      mem_symplecticPolarLine_iff.mpr ((mk_submodule_le_iff hv).mpr hvl)⟩)
    e (fun hU ↦ by simpa [Fintype.card_fin] using finrank_le_of_isSymplecticIsotropic hU)
    ⟨⟨n, fun i ↦ e.symm ⟨stdIsoSubmodule F n i.val, hiso i.val⟩,
      fun i ↦ e.symm.strictMono (stdIsoSubmodule_lt_succ i.isLt)⟩, rfl⟩

/-- Over a finite field $F$, $W(2n - 1, F)$ ($n \ge 2$) is a finite polar space of rank $n$ and
order $(|F|, \dots, |F|, |F|)$. -/
theorem symplecticPolar_isFinitePolarSpace {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 2 ≤ n) :
    IsFinitePolarSpace (SymplecticPolarPoint F n) (SymplecticPolarLine F n) n
      (Nat.card F) (Nat.card F) := by
  have := symplecticPolar_isPolarSpace (F := F) hn
  have := symplecticPolar_isProjectivePolarSpace (F := F) hn
  refine ⟨Finite.one_lt_card, Nat.le_of_lt Finite.one_lt_card, fun l ↦
    line_card_eq_succ_of_proj l.finrank_eq
      ⟨fun p ↦ ⟨p.val.val, mem_symplecticPolarLine_iff.mp p.property⟩, fun p ↦ ⟨⟨p.val⟩,
          p.property⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩, fun K hK ↦ ?_⟩
  let iso := symplecticSubspaceOrderIso (F := F) hn
  have hrk_iso : ∀ X, X.rank = Module.finrank F (iso X).val :=
    rank_eq_finrank_of_orderIso (fun hUW hW v₁ hv₁ v₂ hv₂ ↦ hW v₁ (hUW hv₁) v₂ (hUW hv₂)) iso
  let U := (iso K).val; let Uperp := sympPerp U
  have hUrk : Module.finrank F U = n - 1 := by have := hrk_iso K; dsimp [U] at *; omega
  have hUperp_rk : Module.finrank F Uperp = n + 1 := by
    rw [finrank_pairingPerp_prod _ symplecticΦ_injective, hUrk]; omega
  have hU_le_perp : U ≤ Uperp :=
      fun _ hv ↦ mem_sympPerp_iff.mpr fun _ hu ↦ (iso K).property _ hu _ hv
  have hiso_eq : ∀ M, U ≤ M → M ≤ Uperp → Module.finrank F M = Module.finrank F U + 1 →
      IsSymplecticIsotropic M := fun M hUM hMUperp hMrk ↦ by
    obtain ⟨v, hvM, hvU⟩ := exists_mem_notMem_of_lt
      (lt_of_le_of_ne hUM fun heq ↦ by rw [heq] at hMrk; omega)
    have hv_perp := mem_sympPerp_iff.mp (hMUperp hvM)
    rw [← Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hUM hvM hvU hMrk,
      isSymplecticIsotropic_iff]
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨u₁, hu₁, _, hz₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨u₂, hu₂, _, hz₂, rfl⟩ := Submodule.mem_sup.mp hx₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
    simp only [symp_add_l, symp_add_r, symp_smul_l, symp_smul_r, (iso K).property u₁ hu₁ u₂ hu₂,
      hv_perp u₁ hu₁, symplecticPolarForm_self, mul_zero, add_zero, zero_add]
    rw [symplecticPolarForm_swap, hv_perp u₂ hu₂, neg_zero, mul_zero]
  let eM : { M // K ≤ M ∧ IsMax M } ≃
      { M // U ≤ M ∧ M ≤ Uperp ∧ Module.finrank F M = Module.finrank F U + 1 } :=
    { toFun := fun M ↦ ⟨(iso M.val).val, iso.monotone M.property.1,
        fun _ hv ↦ mem_sympPerp_iff.mpr fun _ hu ↦ (iso M.val).property _
            (iso.monotone M.property.1 hu) _ hv,
        by have hm := SingularSubspace.isMax_iff_rank_eq.mp M.property.2; rw [hrk_iso M.val] at hm
           change Module.finrank F (iso M.val).val = Module.finrank F U + 1; omega⟩
      invFun := fun M ↦ ⟨iso.symm ⟨M.val, hiso_eq M.val M.property.1 M.property.2.1 M.property.2.2⟩,
        iso.le_symm_apply.mpr M.property.1, SingularSubspace.isMax_iff_rank_eq.mpr (by
          rw [hrk_iso, congrArg Subtype.val (iso.apply_symm_apply _), M.property.2.2, hUrk]; omega)⟩
      left_inv := fun M ↦ Subtype.ext (iso.symm_apply_apply M.val)
      right_inv := fun _ ↦ by
        apply Subtype.ext; dsimp; exact congrArg Subtype.val (iso.apply_symm_apply _) }
  rw [Nat.card_congr eM, Submodule.natCard_le_and_le_and_finrank_eq hU_le_perp 1,
    hUperp_rk, hUrk, (by omega : n + 1 - (n - 1) = 2), qBinom_two_one]

/-- Over a finite field $F$, $W(2n - 1, F)$ ($n \ge 2$) has hyperbolic order $|F| + 1$. -/
theorem symplecticPolar_hasHyperbolicOrder {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 2 ≤ n) :
    HasHyperbolicOrder (SymplecticPolarPoint F n) (SymplecticPolarLine F n) (Nat.card F + 1) := by
  have := symplecticPolar_isPolarSpace (F := F) hn
  refine hasHyperbolicOrder_iff.mpr ⟨by have hq : 2 ≤ Nat.card F := Finite.one_lt_card; omega,
    fun {p q} hpq hnoncol ↦ ?_⟩
  let S := Submodule.span F {p.val.rep, q.val.rep}
  have hω_ne := mt (symplecticPolar_collinear_iff hn p q).mpr hnoncol
  have hω_qp : symplecticPolarForm q.val.rep p.val.rep ≠ 0 := by
    rwa [symplecticPolarForm_swap, neg_ne_zero]
  have ⟨_, hsup_top⟩ := span_pair_isCompl_ker_pairingMap (symplecticΦ F n) symplecticΦ_injective
    (Projectivization.linearIndependent_pair_iff_ne.mpr fun h ↦ hpq (SymplecticPolarPoint.ext h))
    (symplecticPolarForm_self _) (symplecticPolarForm_self _) hω_qp hω_ne
  have hmem_iff : ∀ r : SymplecticPolarPoint F n,
      r ∈ hyperbolicLine (SymplecticPolarLine F n) p q ↔ r.val.submodule ≤ S := fun r ↦ by
    rw [mem_hyperbolicLine_iff]; constructor
    · intro hr; rw [submodule_le_iff_rep_mem]
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hsup_top.symm ▸ Submodule.mem_top :
        r.val.rep ∈ S ⊔ sympPerp S)
      have ht0 : t = 0 := symplectic_nondegenerate fun v ↦ by
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp
          (hsup_top.symm ▸ Submodule.mem_top : v ∈ S ⊔ sympPerp S)
        have htv₂ := perp_ortho_of_hyperbolicLine (B := symplecticPolarForm) (symplecticΦ F n)
          (fun _ _ ↦ rfl) symp_smul_r symp_add_l SymplecticPolarPoint.val
          (symplecticPolar_collinear_iff hn) hr hst hs hv₂ fun hu0 ↦
            ⟨SymplecticPolarPoint.mkPoint v₂ hu0, SymplecticPolarPoint.val_mkPoint _ _⟩
        rw [symp_add_r, symplecticPolarForm_swap v₁ t, mem_sympPerp_iff.mp ht v₁ hv₁,
          neg_zero, htv₂, add_zero]
      rwa [← hst, ht0, add_zero]
    · intro hr w hpw hqw; rw [symplecticPolar_collinear_iff hn] at hpw hqw ⊢
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (submodule_le_iff_rep_mem.mp hr)
      rw [← hab, symp_add_l, symp_smul_l, symp_smul_l, hpw, hqw, mul_zero, mul_zero, add_zero]
  exact line_card_eq_succ_of_proj (finrank_span_pair_of_ne fun h ↦
      hpq (SymplecticPolarPoint.ext h))
    ⟨fun r ↦ ⟨r.val.val, (hmem_iff r.val).mp r.property⟩, fun r ↦ ⟨⟨r.val⟩,
        (hmem_iff ⟨r.val⟩).mpr r.property⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

end SymplecticPolarSpace

section HyperbolicQuadricPolarSpace

/-- The canonical split hyperbolic quadratic form $Q(u, w) = u \cdot w$ on $F^n \times F^n$. -/
@[expose] def hyperbolicQuadForm (F : Type*) [Field F] (n : ℕ) :
    QuadraticForm F ((Fin n → F) × (Fin n → F)) where
  toFun v := dotProduct v.1 v.2
  toFun_smul a v := by simp [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ F (fun v₁ v₂ ↦ dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2)
      (fun _ _ _ ↦ by simp [add_dotProduct, dotProduct_add]; ring)
      (fun _ _ _ ↦ by simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp [dotProduct_add, add_dotProduct]; ring)
      (fun _ _ _ ↦ by simp [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring),
     fun _ _ ↦ by simp [add_dotProduct, dotProduct_add]; ring⟩

/-- Evaluation of `PolarSpace.hyperbolicQuadForm`. -/
@[simp, grind =] theorem hyperbolicQuadForm_apply (F : Type*) [Field F] (n : ℕ)
    (v : (Fin n → F) × (Fin n → F)) : hyperbolicQuadForm F n v = dotProduct v.1 v.2 := rfl

/-- Evaluation of the companion polar bilinear form of `PolarSpace.hyperbolicQuadForm`. -/
@[simp, grind =] theorem polar_hyperbolicQuadForm (F : Type*) [Field F] (n : ℕ)
    (v₁ v₂ : (Fin n → F) × (Fin n → F)) :
    QuadraticMap.polar (hyperbolicQuadForm F n) v₁ v₂ =
      dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2 := by
  simp only [QuadraticMap.polar, hyperbolicQuadForm_apply, Prod.fst_add, Prod.snd_add,
    add_dotProduct, dotProduct_add]; ring

private lemma hq_add {F : Type*} [Field F] {n : ℕ} (x y : (Fin n → F) × (Fin n → F)) :
    hyperbolicQuadForm F n (x + y) = hyperbolicQuadForm F n x + hyperbolicQuadForm F n y +
      QuadraticMap.polar (hyperbolicQuadForm F n) x y :=
  QuadraticMap.map_add (hyperbolicQuadForm F n) x y

private lemma hq_smul {F : Type*} [Field F] {n : ℕ} (a : F) (x : (Fin n → F) × (Fin n → F)) :
    hyperbolicQuadForm F n (a • x) = (a * a) * hyperbolicQuadForm F n x := by
  rw [QuadraticMap.map_smul, smul_eq_mul]

/-- Points of $Q^+(2n - 1, F)$: singular projective points of $\mathbb{P}(F^n \times F^n)$. -/
structure HyperbolicQuadricPoint (F : Type*) [Field F] (n : ℕ) where
  /-- Underlying projective point. -/
  val : ℙ F ((Fin n → F) × (Fin n → F))
  /-- Vanishing of `hyperbolicQuadForm F n` on a homogeneous representative. -/
  isotropic : hyperbolicQuadForm F n val.rep = 0

namespace HyperbolicQuadricPoint

/-- `HyperbolicQuadricPoint.val` is injective. -/
theorem val_injective {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (HyperbolicQuadricPoint.val (F := F) (n := n))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two points of $Q^+(2n - 1, F)$ are equal iff their underlying projective points coincide. -/
@[ext] theorem ext {F : Type*} [Field F] {n : ℕ} {p q : HyperbolicQuadricPoint F n}
    (h : p.val = q.val) : p = q := val_injective h

/-- Two points of $Q^+(2n - 1, F)$ are equal iff their underlying projective points coincide. -/
@[simp] theorem val_inj {F : Type*} [Field F] {n : ℕ} {p q : HyperbolicQuadricPoint F n} :
    p.val = q.val ↔ p = q := val_injective.eq_iff

/-- Every vector in `p.val.submodule` is singular for `hyperbolicQuadForm F n`. -/
theorem isotropic_of_mem {F : Type*} [Field F] {n : ℕ} (p : HyperbolicQuadricPoint F n)
    {v : (Fin n → F) × (Fin n → F)} (hv : v ∈ p.val.submodule) :
    hyperbolicQuadForm F n v = 0 := by
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv; rw [hq_smul, p.isotropic, mul_zero]

/-- Construct a point of $Q^+(2n - 1, F)$ from a nonzero singular vector. -/
@[expose] def mkPoint {F : Type*} [Field F] {n : ℕ} (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0)
    (hQ : hyperbolicQuadForm F n v = 0) : HyperbolicQuadricPoint F n where
  val := Projectivization.mk F v hv
  isotropic := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    rw [← ha, Units.smul_def, hq_smul, hQ, mul_zero]

/-- Underlying projective point of `HyperbolicQuadricPoint.mkPoint`. -/
@[simp, grind =] theorem val_mkPoint {F : Type*} [Field F] {n : ℕ}
    (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0) (hQ : hyperbolicQuadForm F n v = 0) :
    (mkPoint v hv hQ).val = Projectivization.mk F v hv := rfl

/-- Finiteness of `HyperbolicQuadricPoint F n` over a finite field $F$. -/
instance instFinite {F : Type*} [Field F] [Finite F] {n : ℕ} :
    Finite (HyperbolicQuadricPoint F n) :=
  Finite.of_injective HyperbolicQuadricPoint.val HyperbolicQuadricPoint.val_injective

end HyperbolicQuadricPoint

/-- Lines of $Q^+(2n - 1, F)$: totally singular $2$-dimensional subspaces of $F^n \times F^n$. -/
structure HyperbolicQuadricLine (F : Type*) [Field F] (n : ℕ) where
  /-- Underlying $2$-dimensional totally singular subspace. -/
  val : Submodule F ((Fin n → F) × (Fin n → F))
  /-- Dimension two over $F$. -/
  finrank_eq : Module.finrank F val = 2
  /-- Vanishing of `hyperbolicQuadForm F n` on every vector in `val`. -/
  totallySingular : ∀ v ∈ val, hyperbolicQuadForm F n v = 0

namespace HyperbolicQuadricLine

/-- `HyperbolicQuadricLine.val` is injective. -/
theorem val_injective {F : Type*} [Field F] {n : ℕ} :
    Function.Injective (HyperbolicQuadricLine.val (F := F) (n := n))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two lines of $Q^+(2n - 1, F)$ are equal iff their underlying subspaces coincide. -/
@[ext] theorem ext {F : Type*} [Field F] {n : ℕ} {l₁ l₂ : HyperbolicQuadricLine F n}
    (h : l₁.val = l₂.val) : l₁ = l₂ := val_injective h

/-- Two lines of $Q^+(2n - 1, F)$ are equal iff their underlying subspaces coincide. -/
@[simp] theorem val_inj {F : Type*} [Field F] {n : ℕ} {l₁ l₂ : HyperbolicQuadricLine F n} :
    l₁.val = l₂.val ↔ l₁ = l₂ := val_injective.eq_iff

end HyperbolicQuadricLine

/-- Incidence in $Q^+(2n - 1, F)$: projective point inclusion `p.val.submodule ≤ l.val`. -/
instance instMembershipHyperbolicQuadric (F : Type*) [Field F] (n : ℕ) :
    Membership (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) where
  mem l p := p.val.submodule ≤ l.val

/-- Unfolding of point–line incidence in $Q^+(2n - 1, F)$. -/
@[simp, grind =] theorem mem_hyperbolicQuadricLine_iff {F : Type*} [Field F] {n : ℕ}
    {p : HyperbolicQuadricPoint F n} {l : HyperbolicQuadricLine F n} :
    p ∈ l ↔ p.val.submodule ≤ l.val := Iff.rfl

private lemma mem_hyperbolicQuadricLine_iff_rep {F : Type*} [Field F] {n : ℕ}
    {p : HyperbolicQuadricPoint F n} {l : HyperbolicQuadricLine F n} :
    p ∈ l ↔ p.val.rep ∈ l.val :=
  mem_hyperbolicQuadricLine_iff.trans submodule_le_iff_rep_mem

private lemma totallySingular_span_pair {F : Type*} [Field F] {n : ℕ}
    {u v : (Fin n → F) × (Fin n → F)} (hu : hyperbolicQuadForm F n u = 0)
    (hv : hyperbolicQuadForm F n v = 0)
    (hpol : QuadraticMap.polar (hyperbolicQuadForm F n) u v = 0) :
    ∀ w ∈ Submodule.span F {u, v}, hyperbolicQuadForm F n w = 0 := fun _ hw ↦ by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
  rw [hq_add, hq_smul, hq_smul, hu, hv, mul_zero, mul_zero, add_zero,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol, smul_zero, smul_zero,
    add_zero]

private lemma polar_eq_zero_of_totallySingular {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F ((Fin n → F) × (Fin n → F))}
    (hU : ∀ v ∈ U, hyperbolicQuadForm F n v = 0) {u v : (Fin n → F) × (Fin n → F)}
    (hu : u ∈ U) (hv : v ∈ U) : QuadraticMap.polar (hyperbolicQuadForm F n) u v = 0 := by
  rw [QuadraticMap.polar, hU (u + v) (U.add_mem hu hv), hU u hu, hU v hv, sub_zero, sub_self]

private lemma hq_nondegenerate {F : Type*} [Field F] {n : ℕ} {v : (Fin n → F) × (Fin n → F)}
    (hv : ∀ w : (Fin n → F) × (Fin n → F), QuadraticMap.polar (hyperbolicQuadForm F n) v w = 0) :
    v = 0 :=
  Prod.ext (funext fun i ↦ by simpa [polar_hyperbolicQuadForm] using hv (0, Pi.single i 1))
    (funext fun i ↦ by simpa [polar_hyperbolicQuadForm] using hv (Pi.single i 1, 0))

private noncomputable def hqΦ (F : Type*) [Field F] (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) →ₗ[F] (((Fin n → F) × (Fin n → F)) →ₗ[F] F) :=
  pairingΦ (QuadraticMap.polar (hyperbolicQuadForm F n)) (QuadraticMap.polar_add_left _)
    (fun _ _ _ ↦ by rw [QuadraticMap.polar_smul_left, smul_eq_mul])
    (QuadraticMap.polar_add_right _)
    (fun _ _ _ ↦ by rw [QuadraticMap.polar_smul_right, smul_eq_mul])

private lemma hqΦ_injective {F : Type*} [Field F] {n : ℕ} : Function.Injective (hqΦ F n) :=
  pairingΦ_injective (fun _ ↦ hq_nondegenerate) fun _ _ h ↦ by rwa [QuadraticMap.polar_comm]

private noncomputable abbrev hqPerp {F : Type*} [Field F] {n : ℕ} :
    Submodule F ((Fin n → F) × (Fin n → F)) → Submodule F ((Fin n → F) × (Fin n → F)) :=
  pairingPerp (hqΦ F n)

private lemma mem_hqPerp_iff {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F ((Fin n → F) × (Fin n → F))} {v : (Fin n → F) × (Fin n → F)} :
    v ∈ hqPerp U ↔ ∀ u ∈ U, QuadraticMap.polar (hyperbolicQuadForm F n) u v = 0 :=
  mem_pairingPerp_iff _

private lemma polar_self_of_eq_zero {F : Type*} [Field F] {n : ℕ}
    {v : (Fin n → F) × (Fin n → F)} (hv : hyperbolicQuadForm F n v = 0) :
    QuadraticMap.polar (hyperbolicQuadForm F n) v v = 0 := by
  rw [QuadraticMap.polar_self, hv, smul_zero]

private lemma hyperbolicQuadForm_shift {F : Type*} [Field F] {n : ℕ}
    {v w : (Fin n → F) × (Fin n → F)} (hv : hyperbolicQuadForm F n v = 0)
    (hpol : QuadraticMap.polar (hyperbolicQuadForm F n) v w ≠ 0) :
    hyperbolicQuadForm F n (w - ((hyperbolicQuadForm F n w) *
      (QuadraticMap.polar (hyperbolicQuadForm F n) v w)⁻¹) • v) = 0 := by
  rw [sub_eq_add_neg, ← neg_smul, hq_add, hq_smul, hv, mul_zero, add_zero,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_comm (hyperbolicQuadForm F n) w v,
    smul_eq_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hpol, mul_one, add_neg_cancel]

private lemma polar_hyperbolicQuadForm_shift {F : Type*} [Field F] {n : ℕ}
    {v w : (Fin n → F) × (Fin n → F)} (hv : hyperbolicQuadForm F n v = 0) (c : F) :
    QuadraticMap.polar (hyperbolicQuadForm F n) v (w - c • v) =
      QuadraticMap.polar (hyperbolicQuadForm F n) v w := by
  rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
    polar_self_of_eq_zero hv, smul_zero, sub_zero]

private lemma exists_sing_perp_not_mem {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F ((Fin n → F) × (Fin n → F))}
    (hU_sing : ∀ v ∈ U, hyperbolicQuadForm F n v = 0) (hU_lt : Module.finrank F U < n) :
    ∃ v, v ∈ hqPerp U ∧ v ∉ U ∧ hyperbolicQuadForm F n v = 0 := by
  let Mstd := stdIsoSubmodule F n n
  have hMstd_sing : ∀ v ∈ Mstd, hyperbolicQuadForm F n v = 0 := fun _ hv ↦ by simp [hv.2]
  have hMstd_rk : Module.finrank F Mstd = n := finrank_stdIsoSubmodule le_rfl
  have h1 := Submodule.finrank_mono (sup_le
    (fun _ hv ↦ mem_hqPerp_iff.mpr fun _ hx ↦ mem_hqPerp_iff.mp hv _ hx.1)
    (fun _ hv ↦ mem_hqPerp_iff.mpr fun _ hx ↦
      polar_eq_zero_of_totallySingular hMstd_sing hx.2 hv) : hqPerp U ⊔ Mstd ≤ hqPerp (U ⊓ Mstd))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (hqPerp U) Mstd
  rw [finrank_pairingPerp_prod _ hqΦ_injective] at h1 hgr
  have hI_le := (Submodule.finrank_mono (inf_le_right : U ⊓ Mstd ≤ Mstd)).trans hMstd_rk.le
  obtain ⟨v, hv, hvI⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne (inf_le_inf_right Mstd
    (fun _ hv ↦ mem_hqPerp_iff.mpr fun _ hu ↦ polar_eq_zero_of_totallySingular hU_sing hu hv))
    fun h ↦ by rw [← h, hMstd_rk] at hgr; omega)
  exact ⟨v, hv.1, fun hvU ↦ hvI ⟨hvU, hv.2⟩, hMstd_sing v hv.2⟩

/-- Two points of $Q^+(2n - 1, F)$ ($n \ge 2$) are collinear if and only if their homogeneous
representatives are orthogonal with respect to `QuadraticMap.polar (hyperbolicQuadForm F n)`. -/
theorem hyperbolicQuadric_collinear_iff {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (p q : HyperbolicQuadricPoint F n) :
    Collinear (HyperbolicQuadricLine F n) p q ↔
      QuadraticMap.polar (hyperbolicQuadForm F n) p.val.rep q.val.rep = 0 := by
  refine ⟨fun ⟨l, hp, hq⟩ ↦ polar_eq_zero_of_totallySingular l.totallySingular
      (mem_hyperbolicQuadricLine_iff_rep.mp hp) (mem_hyperbolicQuadricLine_iff_rep.mp hq),
    fun hpol ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨w, hwperp, hwU, hwQ⟩ := exists_sing_perp_not_mem (U := F ∙ p.val.rep)
      (fun _ hv ↦ by obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
                     rw [hq_smul, p.isotropic, mul_zero])
      (by rw [finrank_span_singleton p.val.rep_ne_zero]; omega)
    have hli : LinearIndependent F ![p.val.rep, w] := (LinearIndependent.pair_iff'
      p.val.rep_ne_zero).mpr fun a ha ↦ hwU (ha ▸ Submodule.smul_mem _ a
        (Submodule.mem_span_singleton_self _))
    have hp_mem : p ∈ (⟨Submodule.span F {p.val.rep, w}, finrank_span_pair_of_li hli,
        totallySingular_span_pair p.isotropic hwQ (mem_hqPerp_iff.mp hwperp _
          (Submodule.mem_span_singleton_self _))⟩ : HyperbolicQuadricLine F n) :=
      mem_hyperbolicQuadricLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _))
    exact ⟨_, hp_mem, hp_mem⟩
  · exact ⟨⟨Submodule.span F {p.val.rep, q.val.rep},
        finrank_span_pair_of_ne fun h ↦ hpq (HyperbolicQuadricPoint.ext h),
        totallySingular_span_pair p.isotropic q.isotropic hpol⟩,
      mem_hyperbolicQuadricLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _)),
      mem_hyperbolicQuadricLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩

/-- For $n \ge 2$, $Q^+(2n - 1, F)$ satisfies the Buekenhout–Shult polar space axioms. -/
theorem hyperbolicQuadric_isPolarSpace {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsPolarSpace (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) :=
  mkIsPolarSpace HyperbolicQuadricPoint.val HyperbolicQuadricPoint.val_injective
    HyperbolicQuadricLine.val HyperbolicQuadricLine.val_injective (fun l ↦ l.finrank_eq)
    (fun _ _ ↦ mem_hyperbolicQuadricLine_iff)
    ⟨HyperbolicQuadricPoint.mkPoint (Pi.single (⟨0, by omega⟩ : Fin n) (1 : F), (0 : Fin n → F))
      (fun h ↦ by have h0 := congr_fun (congrArg Prod.fst h) ⟨0, by omega⟩; simp at h0)
      (by rw [hyperbolicQuadForm_apply, dotProduct_zero])⟩
    (fun l q hq ↦ ⟨⟨q, l.totallySingular q.rep (submodule_le_iff_rep_mem.mp hq)⟩, rfl⟩)
    (fun p ↦ by obtain ⟨l, hl, _⟩ := (hyperbolicQuadric_collinear_iff hn p p).mpr
                  (polar_self_of_eq_zero p.isotropic); exact ⟨l, hl⟩)
    (fun p _ ↦ { toFun := fun v ↦ QuadraticMap.polar (hyperbolicQuadForm F n) p.val.rep v.val
                 map_add' := fun _ _ ↦ QuadraticMap.polar_add_right _ _ _ _
                 map_smul' := fun c v ↦ by
                   change QuadraticMap.polar _ _ (c • v.val) = _
                   rw [QuadraticMap.polar_smul_right, RingHom.id_apply] })
    (fun p _ q _ ↦ (hyperbolicQuadric_collinear_iff hn p q).symm)
    (fun p ↦ by
      obtain ⟨w, hw⟩ := not_forall.mp fun hall ↦ p.val.rep_ne_zero (hq_nondegenerate hall)
      let v := w - ((hyperbolicQuadForm F n w) *
        (QuadraticMap.polar (hyperbolicQuadForm F n) p.val.rep w)⁻¹) • p.val.rep
      have hpol_v : QuadraticMap.polar (hyperbolicQuadForm F n) p.val.rep v ≠ 0 := by
        dsimp [v]; rwa [polar_hyperbolicQuadForm_shift p.isotropic]
      have hv0 : v ≠ 0 := fun h ↦ hpol_v (by rw [h, QuadraticMap.polar_zero_right])
      let q := HyperbolicQuadricPoint.mkPoint v hv0 (hyperbolicQuadForm_shift p.isotropic hw)
      refine ⟨q, fun hc ↦ hpol_v ((bilin_rep_mk_eq_zero_iff (fun _ _ _ ↦ by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul]) hv0).mp (by
          have hc' := (hyperbolicQuadric_collinear_iff hn p q).mp hc
          rwa [HyperbolicQuadricPoint.val_mkPoint] at hc'))⟩)

/-- Order isomorphism between singular subspaces of $Q^+(2n - 1, F)$ ($n \ge 2$) and totally
singular subspaces of $F^n \times F^n$. -/
noncomputable def hyperbolicSubspaceOrderIso {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    SingularSubspace (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) ≃o
      { U : Submodule F ((Fin n → F) × (Fin n → F)) //
        ∀ v ∈ U, hyperbolicQuadForm F n v = 0 } :=
  mkSubspaceOrderIso HyperbolicQuadricPoint.val HyperbolicQuadricPoint.val_injective
    HyperbolicQuadricLine.val (fun l ↦ l.finrank_eq) (fun _ _ ↦ mem_hyperbolicQuadricLine_iff)
    (fun U ↦ ∀ v ∈ U, hyperbolicQuadForm F n v = 0) (fun l ↦ l.totallySingular)
    (fun hU v hv0 hvU ↦ ⟨HyperbolicQuadricPoint.mkPoint v hv0 (hU v hvU),
      HyperbolicQuadricPoint.val_mkPoint _ _ _⟩)
    (fun hU p q hp hq ↦ (hyperbolicQuadric_collinear_iff hn p q).mpr
      (polar_eq_zero_of_totallySingular hU (submodule_le_iff_rep_mem.mp hp)
        (submodule_le_iff_rep_mem.mp hq)))
    (fun _ hmk _ v hv ↦ (eq_or_ne v 0).elim (by rintro rfl; simp) fun hv0 ↦ by
      obtain ⟨p, hp⟩ := hmk v hv hv0
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv0
      have hQ : hyperbolicQuadForm F n (a • v) = 0 :=
        (ha.trans (congrArg Projectivization.rep hp.symm)) ▸ p.isotropic
      rw [Units.smul_def, hq_smul] at hQ
      exact (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero a.ne_zero a.ne_zero))

/-- For $n \ge 2$, $Q^+(2n - 1, F)$ is a projective polar space of rank $n$. -/
theorem hyperbolicQuadric_isProjectivePolarSpace {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsProjectivePolarSpace (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) n := by
  have := hyperbolicQuadric_isPolarSpace (F := F) hn
  let e := hyperbolicSubspaceOrderIso (F := F) hn
  have hiso : ∀ k v, v ∈ stdIsoSubmodule F n k → hyperbolicQuadForm F n v = 0 := fun _ _ hv ↦ by
    simp [hv.2]
  exact mkIsProjectivePolarSpace HyperbolicQuadricPoint.val HyperbolicQuadricPoint.val_injective
    HyperbolicQuadricLine.val (fun l ↦ l.finrank_eq) (fun _ _ ↦ mem_hyperbolicQuadricLine_iff)
    (fun p q hpq hcol ↦ ⟨⟨Submodule.span F {p.val.rep, q.val.rep},
        finrank_span_pair_of_ne fun h ↦ hpq (HyperbolicQuadricPoint.ext h),
        totallySingular_span_pair p.isotropic q.isotropic
          ((hyperbolicQuadric_collinear_iff hn p q).mp hcol)⟩, rfl,
      mem_hyperbolicQuadricLine_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _)),
      mem_hyperbolicQuadricLine_iff_rep.mpr
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩)
    (fun l v hv hvl ↦ ⟨HyperbolicQuadricPoint.mkPoint v hv (l.totallySingular v hvl),
      HyperbolicQuadricPoint.val_mkPoint _ _ _,
      mem_hyperbolicQuadricLine_iff.mpr ((mk_submodule_le_iff hv).mpr hvl)⟩)
    e (fun {U} hU ↦ by
      have h1 := Submodule.finrank_mono (show U ≤ hqPerp U from fun _ hv ↦
        mem_hqPerp_iff.mpr fun _ hu ↦ polar_eq_zero_of_totallySingular hU hu hv)
      rw [finrank_pairingPerp_prod _ hqΦ_injective] at h1; omega)
    ⟨⟨n, fun i ↦ e.symm ⟨stdIsoSubmodule F n i.val, hiso i.val⟩,
      fun i ↦ e.symm.strictMono (stdIsoSubmodule_lt_succ i.isLt)⟩, rfl⟩

/-- Over any field $F$ (including characteristic $2$) and any $n \ge 2$, the finite hyperbolic
quadric $Q^+(2n - 1, F)$ is a finite polar space of rank $n$ and order $(|F|, \dots, |F|, 1)$. -/
theorem hyperbolicQuadric_isFinitePolarSpace {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 2 ≤ n) :
    IsFinitePolarSpace (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) n
      (Nat.card F) 1 := by
  classical
  have := hyperbolicQuadric_isPolarSpace (F := F) hn
  have := hyperbolicQuadric_isProjectivePolarSpace (F := F) hn
  refine ⟨Finite.one_lt_card, le_rfl, fun l ↦ line_card_eq_succ_of_proj l.finrank_eq
    ⟨fun p ↦ ⟨p.val.val, mem_hyperbolicQuadricLine_iff.mp p.property⟩,
     fun p ↦ ⟨⟨p.val, l.totallySingular p.val.rep
         (submodule_le_iff_rep_mem.mp p.property)⟩, p.property⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩, fun K hK ↦ ?_⟩
  let iso := hyperbolicSubspaceOrderIso (F := F) hn
  have hrk_iso : ∀ X, X.rank = Module.finrank F (iso X).val :=
    rank_eq_finrank_of_orderIso (fun hUW hW v hv ↦ hW v (hUW hv)) iso
  let U := (iso K).val; let Uperp := hqPerp U
  have hUrk : Module.finrank F U = n - 1 := by have := hrk_iso K; dsimp [U] at *; omega
  have hUperp_rk : Module.finrank F Uperp = n + 1 := by
    rw [finrank_pairingPerp_prod _ hqΦ_injective, hUrk]; omega
  have hU_le_perp : U ≤ Uperp := fun _ hv ↦ mem_hqPerp_iff.mpr fun _ hu ↦
    polar_eq_zero_of_totallySingular (iso K).property hu hv
  obtain ⟨v₁, hv₁_perp, hv₁_U, hv₁_Q⟩ := exists_sing_perp_not_mem (U :=
      U) (iso K).property (by omega)
  have hsup_sing : ∀ {v}, v ∈ Uperp → hyperbolicQuadForm F n v = 0 →
      ∀ x ∈ U ⊔ F ∙ v, hyperbolicQuadForm F n x = 0 := fun hv_p hv_Q _ hx ↦ by
    obtain ⟨u, huU, _, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [hq_add, hq_smul, (iso K).property u huU, hv_Q, mul_zero, zero_add,
      QuadraticMap.polar_smul_right, mem_hqPerp_iff.mp hv_p u huU, smul_zero, add_zero]
  let M₁ := U ⊔ F ∙ v₁
  have hM₁_rk : Module.finrank F ↥(U ⊔ F ∙ v₁) = n := by
    rw [Submodule.finrank_sup_span_singleton hv₁_U, hUrk]; omega
  have hM₁_sing := hsup_sing hv₁_perp hv₁_Q
  obtain ⟨v₂, hv₂_perp, hv₂_M₁, hv₂_Q, hpol12⟩ : ∃ v₂, v₂ ∈ Uperp ∧ v₂ ∉ M₁ ∧
      hyperbolicQuadForm F n v₂ = 0 ∧ QuadraticMap.polar (hyperbolicQuadForm F n) v₁ v₂ ≠ 0 := by
    obtain ⟨w, hwperp, hwM₁⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne (sup_le hU_le_perp
      ((Submodule.span_singleton_le_iff_mem ..).mpr hv₁_perp)) fun h ↦ by
        rw [h, hUperp_rk] at hM₁_rk; omega)
    have hM₁_eq : M₁ = hqPerp M₁ := Submodule.eq_of_le_of_finrank_eq
      (fun _ hv ↦ mem_hqPerp_iff.mpr fun _ hu ↦ polar_eq_zero_of_totallySingular hM₁_sing hu hv)
      (by rw [finrank_pairingPerp_prod _ hqΦ_injective]; dsimp [M₁]; omega)
    have hc : QuadraticMap.polar (hyperbolicQuadForm F n) v₁ w ≠ 0 := fun hvw ↦ hwM₁ (by
      rw [show U ⊔ F ∙ v₁ = hqPerp M₁ from hM₁_eq]; refine mem_hqPerp_iff.mpr fun _ hu ↦ ?_
      obtain ⟨u₀, hu₀U, _, hz, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        mem_hqPerp_iff.mp hwperp u₀ hu₀U, hvw, smul_zero, add_zero])
    refine ⟨w - (hyperbolicQuadForm F n w *
        (QuadraticMap.polar (hyperbolicQuadForm F n) v₁ w)⁻¹) • v₁,
      Uperp.sub_mem hwperp (Uperp.smul_mem _ hv₁_perp), fun hv₂M₁ ↦ hwM₁ (by
        rw [← sub_add_cancel w ((hyperbolicQuadForm F n w * _) • v₁)]
        exact M₁.add_mem hv₂M₁ (M₁.smul_mem _ (Submodule.mem_sup_right (by simp)))),
      hyperbolicQuadForm_shift hv₁_Q hc, by rwa [polar_hyperbolicQuadForm_shift hv₁_Q]⟩
  let M₂ := U ⊔ F ∙ v₂
  have hM₂_rk : Module.finrank F M₂ = n := by
    rw [Submodule.finrank_sup_span_singleton (mt Submodule.mem_sup_left hv₂_M₁), hUrk]; omega
  have hM₂_sing := hsup_sing hv₂_perp hv₂_Q
  have hM_ne : M₁ ≠ M₂ := fun heq ↦ hv₂_M₁ (heq ▸ Submodule.mem_sup_right (by simp))
  have hUperp_eq : M₂ ⊔ F ∙ v₁ = Uperp := Submodule.eq_of_le_of_finrank_eq
    (sup_le (sup_le hU_le_perp ((Submodule.span_singleton_le_iff_mem ..).mpr hv₂_perp))
      ((Submodule.span_singleton_le_iff_mem ..).mpr hv₁_perp))
    (by rw [Submodule.finrank_sup_span_singleton fun h ↦ hpol12
          (polar_eq_zero_of_totallySingular hM₂_sing h (Submodule.mem_sup_right (by simp))),
        hM₂_rk, hUperp_rk])
  have hclassify : ∀ W, U ≤ W → (∀ v ∈ W, hyperbolicQuadForm F n v = 0) →
      Module.finrank F W = n → W = M₁ ∨ W = M₂ := fun W hUW hWsing hWrk ↦ by
    obtain ⟨x, hxW, hxU⟩ := exists_mem_notMem_of_lt
      (lt_of_le_of_ne hUW fun h ↦ by rw [h, hWrk] at hUrk; omega)
    have hxP : x ∈ Uperp := mem_hqPerp_iff.mpr fun _ hu ↦
      polar_eq_zero_of_totallySingular hWsing (hUW hu) hxW
    rw [← hUperp_eq] at hxP; obtain ⟨m₂, hm₂, _, hz₁, rfl⟩ := Submodule.mem_sup.mp hxP
    obtain ⟨u, huU, _, hz₂, rfl⟩ := Submodule.mem_sup.mp hm₂
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
    have hxQ := hWsing (u + b • v₂ + a • v₁) hxW
    have hu_b : hyperbolicQuadForm F n (u + b • v₂) = 0 := hM₂_sing _ (M₂.add_mem
      (Submodule.mem_sup_left huU) (Submodule.mem_sup_right (Submodule.smul_mem _ b (by simp))))
    simp only [hq_add, hu_b, zero_add, hq_smul, hv₁_Q, mul_zero, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      mem_hqPerp_iff.mp hv₁_perp u huU, smul_eq_mul] at hxQ
    rw [QuadraticMap.polar_comm (hyperbolicQuadForm F n) v₂ v₁, ← mul_assoc] at hxQ
    have h_step : ∀ {v : (Fin n → F) × (Fin n → F)} {c : F},
        Module.finrank F ↥(U ⊔ F ∙ v) = n → u + c • v ∈ W → u + c • v ∉ U → W = U ⊔ F ∙ v :=
      fun {_ c} hMrk hmem hnotU ↦ by
      have hc0 : c ≠ 0 := by rintro rfl; simp only [zero_smul, add_zero] at hnotU; exact hnotU huU
      exact (Submodule.eq_of_le_of_finrank_eq (sup_le hUW ((Submodule.span_singleton_le_iff_mem
        ..).mpr (by simpa [smul_smul, inv_mul_cancel₀ hc0] using
          W.smul_mem c⁻¹ (W.sub_mem hmem (hUW huU))))) (by rw [hMrk, hWrk])).symm
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hxQ).resolve_right hpol12) with rfl | rfl
    · right; simp only [zero_smul, add_zero] at hxW hxU; exact h_step hM₂_rk hxW hxU
    · left; simp only [zero_smul, add_zero] at hxW hxU; exact h_step hM₁_rk hxW hxU
  have h_rt : ∀ W hW, (iso (iso.symm ⟨W, hW⟩)).val = W :=
    fun W hW ↦ congrArg Subtype.val (iso.apply_symm_apply ⟨W, hW⟩)
  let mkM (M : Submodule F _) (hM : ∀ v ∈ M, hyperbolicQuadForm F n v = 0)
      (hMrk : Module.finrank F M = n) (hUM : U ≤ M) : { X // K ≤ X ∧ IsMax X } :=
    ⟨iso.symm ⟨M, hM⟩, iso.le_symm_apply.mpr hUM,
      SingularSubspace.isMax_iff_rank_eq.mpr (by rw [hrk_iso, h_rt, hMrk])⟩
  refine card_eq_two_of_eq_or (a := mkM M₁ hM₁_sing hM₁_rk le_sup_left)
    (b := mkM M₂ hM₂_sing hM₂_rk le_sup_left) (fun h ↦ hM_ne ((h_rt M₁ hM₁_sing).symm.trans
      ((congrArg (fun M ↦ (iso M.val).val) h).trans (h_rt M₂ hM₂_sing)))) fun M ↦ ?_
  have hm := SingularSubspace.isMax_iff_rank_eq.mp M.property.2; rw [hrk_iso M.val] at hm
  rcases hclassify (iso M.val).val (iso.monotone M.property.1)
      (iso M.val).property hm with h | h <;>
    [left; right] <;> exact Subtype.ext (iso.injective (Subtype.ext (h.trans (h_rt _ _).symm)))

/-- Over any field $F$ (including characteristic $2$), $Q^+(2n - 1, F)$ ($n \ge 2$) has
hyperbolic order $2$. -/
theorem hyperbolicQuadric_hasHyperbolicOrder {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) :
    HasHyperbolicOrder (HyperbolicQuadricPoint F n) (HyperbolicQuadricLine F n) 2 := by
  classical
  have := hyperbolicQuadric_isPolarSpace (F := F) hn
  refine hasHyperbolicOrder_iff.mpr ⟨le_rfl, fun {p q} hpq hnoncol ↦ ?_⟩
  let S := Submodule.span F {p.val.rep, q.val.rep}; let Sperp := hqPerp S
  have hc : QuadraticMap.polar (hyperbolicQuadForm F n) p.val.rep q.val.rep ≠ 0 :=
    mt (hyperbolicQuadric_collinear_iff hn p q).mpr hnoncol
  have ⟨_, hsup_top⟩ := span_pair_isCompl_ker_pairingMap (hqΦ F n) hqΦ_injective
    (Projectivization.linearIndependent_pair_iff_ne.mpr fun h ↦
      hpq (HyperbolicQuadricPoint.ext h))
    (polar_self_of_eq_zero p.isotropic) (polar_self_of_eq_zero q.isotropic)
    (by change QuadraticMap.polar _ q.val.rep p.val.rep ≠ 0; rwa [QuadraticMap.polar_comm]) hc
  obtain ⟨l, hpl⟩ := IsPolarSpace.one_le_linesThrough (L := HyperbolicQuadricLine F n) p
  obtain ⟨v₁pt, hv₁l, hqv₁⟩ := ((IsPolarSpace.collinear_or_existsUnique
    (L := HyperbolicQuadricLine F n) q l).resolve_left fun h ↦ hnoncol (h p hpl).symm).exists
  let v₁ := v₁pt.val.rep
  have hv₁_perp : v₁ ∈ Sperp := mem_hqPerp_iff.mpr fun _ hu ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu; dsimp only [v₁]
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      (hyperbolicQuadric_collinear_iff hn p v₁pt).mp ⟨l, hpl, hv₁l⟩,
      (hyperbolicQuadric_collinear_iff hn q v₁pt).mp hqv₁, smul_zero, add_zero]
  obtain ⟨w', hw'⟩ := not_forall.mp fun hall ↦ v₁pt.val.rep_ne_zero (hq_nondegenerate hall)
  obtain ⟨s', hs', w, hw_perp, hw'eq⟩ := Submodule.mem_sup.mp
    (hsup_top.symm ▸ Submodule.mem_top : w' ∈ S ⊔ Sperp)
  have hd : QuadraticMap.polar (hyperbolicQuadForm F n) v₁ w ≠ 0 := by
    rwa [← hw'eq, QuadraticMap.polar_add_right, QuadraticMap.polar_comm (hyperbolicQuadForm F n)
      v₁, mem_hqPerp_iff.mp hv₁_perp s' hs', zero_add] at hw'
  let v₂ := w - (hyperbolicQuadForm F n w *
    (QuadraticMap.polar (hyperbolicQuadForm F n) v₁ w)⁻¹) • v₁
  have hv₂_perp : v₂ ∈ Sperp := Sperp.sub_mem hw_perp (Sperp.smul_mem _ hv₁_perp)
  refine card_eq_two_of_eq_or (a := ⟨p, mem_hyperbolicLine_left _ _ _⟩)
    (b := ⟨q, mem_hyperbolicLine_right _ _ _⟩) (fun h ↦ hpq (congrArg Subtype.val h))
    fun ⟨r, hr⟩ ↦ ?_
  rw [mem_hyperbolicLine_iff] at hr
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp
    (hsup_top.symm ▸ Submodule.mem_top : r.val.rep ∈ S ⊔ Sperp)
  have hortho_sing : ∀ u ∈ Sperp, hyperbolicQuadForm F n u = 0 →
      QuadraticMap.polar (hyperbolicQuadForm F n) t u = 0 := fun u hu hwQ ↦
    perp_ortho_of_hyperbolicLine (B := QuadraticMap.polar (hyperbolicQuadForm F n)) (hqΦ F n)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ by rw [QuadraticMap.polar_smul_right, smul_eq_mul])
      (QuadraticMap.polar_add_left _) HyperbolicQuadricPoint.val
      (hyperbolicQuadric_collinear_iff hn) hr hst hs hu fun hu0 ↦
        ⟨HyperbolicQuadricPoint.mkPoint u hu0 hwQ, HyperbolicQuadricPoint.val_mkPoint _ _ _⟩
  have ht_v₁ := hortho_sing v₁ hv₁_perp v₁pt.isotropic
  have ht_v₂ := hortho_sing v₂ hv₂_perp (hyperbolicQuadForm_shift v₁pt.isotropic hd)
  have h_shift : ∀ w ∈ Sperp, QuadraticMap.polar (hyperbolicQuadForm F n) v₁ w ≠ 0 →
      QuadraticMap.polar (hyperbolicQuadForm F n) t w = 0 := fun w hw hvw ↦ by
    have htu := hortho_sing _ (Sperp.sub_mem hw (Sperp.smul_mem _ hv₁_perp))
      (hyperbolicQuadForm_shift v₁pt.isotropic hvw)
    rwa [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, ht_v₁,
      smul_zero, sub_zero] at htu
  have ht0 : t = 0 := hq_nondegenerate fun x ↦ by
    obtain ⟨xS, hxS, xP, hxP, rfl⟩ := Submodule.mem_sup.mp
      (hsup_top.symm ▸ Submodule.mem_top : x ∈ S ⊔ Sperp)
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_comm (hyperbolicQuadForm F n) t xS,
      mem_hqPerp_iff.mp ht xS hxS, zero_add]
    by_cases hv₁x : QuadraticMap.polar (hyperbolicQuadForm F n) v₁ xP = 0
    · have hsum := h_shift (xP + v₂) (Sperp.add_mem hxP hv₂_perp) (by
        rw [QuadraticMap.polar_add_right, hv₁x, zero_add]
        dsimp [v₂]; rwa [polar_hyperbolicQuadForm_shift v₁pt.isotropic])
      rwa [QuadraticMap.polar_add_right, ht_v₂, add_zero] at hsum
    · exact h_shift xP hxP hv₁x
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (show r.val.rep ∈ S by
    rw [← hst, ht0, add_zero]; exact hs)
  have hQ := r.isotropic
  rw [← hab, hq_add, hq_smul, hq_smul, p.isotropic, q.isotropic, mul_zero, mul_zero, add_zero,
    zero_add, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at hQ
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_right hc) with rfl | rfl <;>
    [right; left] <;> exact Subtype.ext (HyperbolicQuadricPoint.ext (eq_of_rep_eq_smul
      (by simp only [zero_smul, zero_add, add_zero] at hab; exact hab)))

end HyperbolicQuadricPolarSpace

section ClassicalModelWitnesses

/-- Concrete witness over $\mathbb{F}_2$: $W(3, \mathbb{F}_2)$ is a finite polar space of rank
$2$ and order $(2, 2)$ with hyperbolic order $3$. -/
theorem symplecticPolar_zmod2_two_isFinitePolarSpace :
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 2) (SymplecticPolarLine (ZMod 2) 2) 2 2 2 ∧
      HasHyperbolicOrder (SymplecticPolarPoint (ZMod 2) 2)
        (SymplecticPolarLine (ZMod 2) 2) 3 := by
  have h1 := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 2) le_rfl
  have h2 := symplecticPolar_hasHyperbolicOrder (F := ZMod 2) (n := 2) le_rfl
  rw [Nat.card_zmod] at h1 h2; exact ⟨h1, h2⟩

/-- Concrete characteristic-$2$ witness over $\mathbb{F}_2$: $Q^+(3, \mathbb{F}_2)$ is a finite
polar space of rank $2$ and order $(2, 1)$ with hyperbolic order $2$. -/
theorem hyperbolicQuadric_zmod2_two_isFinitePolarSpace :
    IsFinitePolarSpace (HyperbolicQuadricPoint (ZMod 2) 2)
        (HyperbolicQuadricLine (ZMod 2) 2) 2 2 1 ∧
      HasHyperbolicOrder (HyperbolicQuadricPoint (ZMod 2) 2)
        (HyperbolicQuadricLine (ZMod 2) 2) 2 := by
  have h1 := hyperbolicQuadric_isFinitePolarSpace (F := ZMod 2) (n := 2) le_rfl
  have h2 := hyperbolicQuadric_hasHyperbolicOrder (F := ZMod 2) (n := 2) le_rfl
  rw [Nat.card_zmod] at h1; exact ⟨h1, h2⟩

end ClassicalModelWitnesses

end PolarSpace
