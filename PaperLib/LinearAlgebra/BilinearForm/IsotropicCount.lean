module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Isotropic Subspace Enumeration and Isotropic Homomorphism Congruences

For a finite field `F` of cardinality `q = Nat.card F`, a finite-dimensional `F`-vector space `A`
of dimension `a`, and a finite-dimensional `F`-vector space `V` of dimension `r` equipped with a
nondegenerate alternating bilinear form `B`, this module enumerates:

1. **Surjective linear maps (`surjectiveLinearMapCount`)**:
   `I_d = ∏ j ∈ Finset.range d, (q ^ a - q ^ j)` counts surjective `F`-linear maps `A →ₗ[F] W`
   onto a `d`-dimensional space `W`, and satisfies the universal congruence
   `(surjectiveLinearMapCount q a d : ℤ) ≡ (-1) ^ d * q ^ (d.choose 2) [ZMOD q ^ a]` for all
   `1 ≤ q` and `a, d : ℕ`.
2. **Isotropic subspaces (`isotropicSubspaceCount` and `isotropicSubspaceTerm`)**:
   `M_d` counts `d`-dimensional `B`-isotropic subspaces `U ≤ V` (`d ≤ r / 2`), satisfies the exact
   clearing-denominator product identity
   `isotropicSubspaceCount q r d * ∏ j ∈ Finset.range d, (q ^ d - q ^ j) =
     ∏ j ∈ Finset.range d, (q ^ (r - j) - q ^ j)`
   and the Gaussian `q²`-binomial factorization
   `isotropicSubspaceTerm q r d = q ^ (d.choose 2) * qBinom (q ^ 2) (r / 2) d *
     ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1)`,
   and its weighted sequence `a(d) = q ^ (d.choose 2) * M_d` is strictly increasing on
   `0 ≤ d ≤ r / 2` whenever `2 ≤ q` and `Even r`.
3. **Isotropic linear maps and `q ^ a`-congruences (`isotropicHomLimit`)**:
   Partitioning `{φ : A →ₗ[F] V | B.comp φ φ = 0}` by `LinearMap.range φ` yields
   `Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} =
     ∑ d ∈ Finset.range (min a (r / 2) + 1),
       surjectiveLinearMapCount q a d * isotropicSubspaceCount q r d`.
   Whenever `r / 2 ≤ a` (in particular `2 * r ≤ a`), reducing modulo `q ^ a` gives
   `(Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} : ℤ) ≡ isotropicHomLimit q r [ZMOD q ^ a]`,
   where `isotropicHomLimit q r ≠ 0` has sign `(-1) ^ (r / 2)` for `2 ≤ q` and `Even r`, pinning
   down `padicValNat p` when `Nat.card F = p` and
   `padicValNat p (isotropicHomLimit p r).natAbs < a`.

## Main declarations

- `LinearMap.BilinForm.surjectiveLinearMapCount`, `surjectiveLinearMapCount_def`,
  `surjectiveLinearMapCount_zero`, `surjectiveLinearMapCount_succ`,
  `surjectiveLinearMapCount_eq_zero_of_lt`, `natCard_surjective_linearMap_eq`,
  `surjectiveLinearMapCount_modEq`:
  closed-form product for surjective linear maps, exact `Nat.card` enumeration, and `q ^ a`
  congruence.
- `LinearMap.BilinForm.isotropicSubspaceCount`, `isotropicSubspaceCount_def`,
  `isotropicSubspaceCount_zero`, `isotropicSubspaceCount_eq_zero_of_gt`,
  `isotropicSubspaceCount_mul_prod_eq`, `natCard_isotropicSubspace_eq`:
  isotropic Grassmannian count, product identity, vanishing above `r / 2`, and exact `Nat.card`
  enumeration on any finite-dimensional nondegenerate alternating space.
- `LinearMap.BilinForm.isotropicSubspaceTerm`, `isotropicSubspaceTerm_def`,
  `isotropicSubspaceTerm_zero`, `isotropicSubspaceTerm_mul_pow_sub_one`,
  `isotropicSubspaceTerm_eq_qBinom_mul_prod`, `strictMonoOn_isotropicSubspaceTerm`:
  weighted term `q ^ (d.choose 2) * M_d`, step recurrence, Gaussian `q²`-binomial identity, and
  strict monotonicity.
- `LinearMap.BilinForm.isotropicHomLimit`, `isotropicHomLimit_def`, `isotropicHomLimit_zero`,
  `isotropicHomLimit_two`, `sign_mul_isotropicHomLimit_pos`, `isotropicHomLimit_ne_zero`,
  `natCard_isotropic_linearMap_pos`, `natCard_isotropic_linearMap_eq_sum`,
  `natCard_isotropic_linearMap_modEq`, `natCard_isotropic_linearMap_modEq_of_two_mul_le`,
  `padicValNat_natCard_isotropic_linearMap_eq`:
  alternating `q`-adic limit integer `C(q, r)`, strict positivity after sign normalization,
  nonvanishing, positivity and exact sum decomposition of isotropic homomorphisms, `q ^ a`
  congruence, and `p`-adic valuation stabilization.
- `LinearMap.BilinForm.stdSymplecticFinTwoZModThree`,
  `LinearMap.BilinForm.natCard_isotropicSubspace_stdSymplecticFinTwoZModThree_one`,
  `LinearMap.BilinForm.natCard_isotropic_linearMap_stdSymplecticFinTwoZModThree`,
  `LinearMap.BilinForm.padicValNat_natCard_isotropic_linearMap_stdSymplecticFinTwoZModThree`:
  concrete computations on `Fin 2 → ZMod 3` (`a = 4`, `r = 2`).

## References

* Julian Lawrence Demeio, *Ramified descent*, arXiv:2112.00843 (2021) (source licensed under CC
  BY 4.0).
-/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule PaperLib.LinearMap.BilinForm

/-! ### Part 1: Surjective Linear Map Count and Universal Congruence -/

section SurjectiveLinearMapCount

/-- Closed-form count `∏ j ∈ Finset.range d, (q ^ a - q ^ j)` of surjective linear maps from an
`a`-dimensional space onto a `d`-dimensional space over a finite field of size `q`. -/
@[expose] public def surjectiveLinearMapCount (q a d : ℕ) : ℕ :=
  ∏ j ∈ Finset.range d, (q ^ a - q ^ j)

/-- Definitional unfolding of `LinearMap.BilinForm.surjectiveLinearMapCount`. -/
public lemma surjectiveLinearMapCount_def (q a d : ℕ) :
    surjectiveLinearMapCount q a d = ∏ j ∈ Finset.range d, (q ^ a - q ^ j) := rfl

@[simp, grind =]
public lemma surjectiveLinearMapCount_zero (q a : ℕ) : surjectiveLinearMapCount q a 0 = 1 := rfl

@[simp, grind =]
public lemma surjectiveLinearMapCount_succ (q a d : ℕ) :
    surjectiveLinearMapCount q a (d + 1) = surjectiveLinearMapCount q a d * (q ^ a - q ^ d) :=
  Finset.prod_range_succ _ d

/-- When `a < d`, `surjectiveLinearMapCount q a d = 0` because the `j = a` factor vanishes. -/
public theorem surjectiveLinearMapCount_eq_zero_of_lt {q a d : ℕ} (had : a < d) :
    surjectiveLinearMapCount q a d = 0 := by
  rw [surjectiveLinearMapCount_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr had) (Nat.sub_self (q ^ a))

/-- Over a finite field `F`, for finite-dimensional `F`-vector spaces `A` and `W` of dimensions
`Module.finrank F A = a` and `Module.finrank F W = d`, the number of surjective `F`-linear maps
`A →ₗ[F] W` is `surjectiveLinearMapCount (Nat.card F) a d`. -/
public theorem natCard_surjective_linearMap_eq {F A W : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {a d : ℕ} (hA : Module.finrank F A = a) (hW : Module.finrank F W = d) :
    Nat.card {f : A →ₗ[F] W | Function.Surjective f} =
      surjectiveLinearMapCount (Nat.card F) a d := by
  have : Finite (Module.Dual F A) := Module.finite_of_finite F
  cases nonempty_fintype F
  classical
  let bW : Basis (Fin d) F (Module.Dual F W) :=
    (Module.finBasis F (Module.Dual F W)).reindex (finCongr (Subspace.dual_finrank_eq.trans hW))
  rcases lt_or_ge a d with had | hda
  · rw [surjectiveLinearMapCount_eq_zero_of_lt had]
    have hempty : IsEmpty {f : A →ₗ[F] W | Function.Surjective f} := ⟨fun ⟨f, hf⟩ ↦ by
      have hle := LinearMap.finrank_range_le f
      rw [LinearMap.range_eq_top.mpr hf, finrank_top, hW, hA] at hle
      omega⟩
    exact Nat.card_eq_zero.mpr (.inl hempty)
  · let eEval : W ≃ₗ[F] Module.Dual F (Module.Dual F W) := Module.evalEquiv F W
    let toDualTuple : {f : A →ₗ[F] W | Function.Surjective f} →
        {s : Fin d → Module.Dual F A // LinearIndependent F s} :=
      fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f.dualMap (bW i),
        bW.linearIndependent.map' f.dualMap
          (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_iff.mpr hf))⟩
    let fromDualTuple : {s : Fin d → Module.Dual F A // LinearIndependent F s} →
        {f : A →ₗ[F] W | Function.Surjective f} :=
      fun ⟨s, hs⟩ ↦
        let g : Module.Dual F W →ₗ[F] Module.Dual F A := bW.constr F s
        ⟨eEval.symm.toLinearMap.comp (g.dualMap.comp (Module.Dual.eval F A)), by
          have hg_inj : Function.Injective g := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro x hx
            rw [LinearMap.mem_ker] at hx
            have hsum : ∑ i, bW.repr x i • s i = 0 := by
              have h1 : g (∑ i, bW.repr x i • bW i) = 0 := by rwa [bW.sum_repr]
              simpa [g, map_sum, map_smul] using h1
            have hrepr := Fintype.linearIndependent_iff.mp hs (bW.repr x) hsum
            exact bW.repr.injective (Finsupp.ext fun i ↦ by simpa using hrepr i)
          exact eEval.symm.surjective.comp
            ((LinearMap.dualMap_surjective_of_injective hg_inj).comp
              (Module.bijective_dual_eval F A).2)⟩
    have hleft : Function.LeftInverse fromDualTuple toDualTuple := fun ⟨f, _⟩ ↦ by
      apply Subtype.ext; ext x; apply eEval.injective; ext ψ
      have hg : bW.constr F (fun i ↦ f.dualMap (bW i)) = f.dualMap := bW.ext fun i ↦ by simp
      simp [fromDualTuple, toDualTuple, eEval, hg]
    have hright : Function.RightInverse fromDualTuple toDualTuple := fun ⟨s, _⟩ ↦ by
      apply Subtype.ext; funext i; ext x
      have hgi : bW.constr F s (bW i) = s i := bW.constr_basis F s i
      change bW i (eEval.symm ((bW.constr F s).dualMap (Module.Dual.eval F A x))) = s i x
      have heval : ∀ Φ : Module.Dual F (Module.Dual F W), bW i (eEval.symm Φ) = Φ (bW i) := by
        intro Φ; obtain ⟨w, rfl⟩ := eEval.surjective Φ; simp [eEval]
      rw [heval]
      simp [LinearMap.dualMap_apply, hgi]
    have hfinDualA : Module.finrank F (Module.Dual F A) = a := Subspace.dual_finrank_eq.trans hA
    rw [Nat.card_congr ⟨toDualTuple, fromDualTuple, hleft, hright⟩,
      card_linearIndependent (K := F) (V := Module.Dual F A) (hfinDualA ▸ hda),
      hfinDualA, Nat.card_eq_fintype_card, surjectiveLinearMapCount_def,
      ← Fin.prod_univ_eq_prod_range]

/-- **Universal congruence for `surjectiveLinearMapCount`**: for all `1 ≤ q` and all `a, d : ℕ`,
`(surjectiveLinearMapCount q a d : ℤ) ≡ (-1) ^ d * q ^ (d.choose 2) [ZMOD q ^ a]`. -/
public theorem surjectiveLinearMapCount_modEq {q : ℕ} (hq : 1 ≤ q) (a d : ℕ) :
    ((surjectiveLinearMapCount q a d : ℕ) : ℤ) ≡
      (-1 : ℤ) ^ d * (q : ℤ) ^ (d.choose 2) [ZMOD (q : ℤ) ^ a] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases lt_or_ge a d with had | hda
    · rw [surjectiveLinearMapCount_eq_zero_of_lt (Nat.lt_succ_of_lt had), Nat.cast_zero]
      have hle_choose : a ≤ (d + 1).choose 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        have h2 : 2 * a ≤ (d + 1) * d := by nlinarith
        omega
      exact (dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hle_choose) _).zero_modEq_int
    · rw [surjectiveLinearMapCount_succ, Nat.cast_mul,
        Nat.cast_sub (Nat.pow_le_pow_right hq hda), Nat.cast_pow, Nat.cast_pow]
      have hfactor : ((q : ℤ) ^ a - (q : ℤ) ^ d) ≡ -(q : ℤ) ^ d [ZMOD (q : ℤ) ^ a] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      have hstep := ih.mul hfactor
      have hchoose : (d + 1).choose 2 = d.choose 2 + d := by
        simpa [add_comm] using Nat.choose_succ_succ' d 1
      have heq : (-1 : ℤ) ^ d * (q : ℤ) ^ d.choose 2 * -(q : ℤ) ^ d =
          (-1 : ℤ) ^ (d + 1) * (q : ℤ) ^ (d + 1).choose 2 := by
        rw [hchoose, pow_succ, pow_add]; ring
      rwa [heq] at hstep

end SurjectiveLinearMapCount

/-! ### Part 2: Isotropic Subspace Count and Weighted Monotonicity -/

section IsotropicSubspaceCount

/-- Closed-form count `qBinom (q ^ 2) (r / 2) d * ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1)` of
`d`-dimensional isotropic subspaces of an `r`-dimensional nondegenerate alternating space over a
finite field of size `q` (vanishing when `r / 2 < d`). -/
@[expose] public def isotropicSubspaceCount (q r d : ℕ) : ℕ :=
  qBinom (q ^ 2) (r / 2) d * ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1)

/-- Definitional unfolding of `LinearMap.BilinForm.isotropicSubspaceCount`. -/
public lemma isotropicSubspaceCount_def (q r d : ℕ) :
    isotropicSubspaceCount q r d =
      qBinom (q ^ 2) (r / 2) d * ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1) := rfl

@[simp, grind =]
public lemma isotropicSubspaceCount_zero (q r : ℕ) : isotropicSubspaceCount q r 0 = 1 := by
  simp [isotropicSubspaceCount_def]

/-- When `r / 2 < d`, `isotropicSubspaceCount q r d = 0`. -/
public theorem isotropicSubspaceCount_eq_zero_of_gt (q : ℕ) {r d : ℕ} (hd : r / 2 < d) :
    isotropicSubspaceCount q r d = 0 := by
  rw [isotropicSubspaceCount_def, qBinom_eq_zero_of_lt _ hd, zero_mul]

/-- Step identity for `isotropicSubspaceCount`: when `Even r` and `2 * (d + 1) ≤ r`,
`isotropicSubspaceCount q r (d + 1) * (q ^ (d + 1) - 1) =
  isotropicSubspaceCount q r d * (q ^ (r - 2 * d) - 1)`. -/
public theorem isotropicSubspaceCount_succ_mul_sub_one (q : ℕ) {r d : ℕ} (hr : Even r)
    (hd : 2 * (d + 1) ≤ r) :
    isotropicSubspaceCount q r (d + 1) * (q ^ (d + 1) - 1) =
      isotropicSubspaceCount q r d * (q ^ (r - 2 * d) - 1) := by
  obtain ⟨m, rfl⟩ := hr
  have hdiv : (m + m) / 2 = m := by omega
  have hsub : m + m - 2 * d = 2 * (m - d) := by omega
  have hdiff_sq : (q ^ (d + 1) + 1) * (q ^ (d + 1) - 1) = (q ^ 2) ^ (d + 1) - 1 := by
    have hpow : (q ^ 2) ^ (d + 1) = q ^ (d + 1) * q ^ (d + 1) := by ring
    rw [hpow]; zify
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have h1 : 1 ≤ q ^ (d + 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
      rw [Nat.cast_sub h1, Nat.cast_sub (Nat.mul_le_mul h1 h1)]; push_cast; ring
  have hstep := qBinom_mul_pow_sub_one (q ^ 2) m d
  have hpow2 : (q ^ 2) ^ (m - d) = q ^ (2 * (m - d)) := by rw [← pow_mul]
  rw [isotropicSubspaceCount_def, isotropicSubspaceCount_def, hdiv, Finset.prod_range_succ, hsub,
    ← hpow2]
  calc
    qBinom (q ^ 2) m (d + 1) * ((∏ j ∈ Finset.range d, (q ^ (j + 1) + 1)) * (q ^ (d + 1) + 1)) *
        (q ^ (d + 1) - 1)
      = (qBinom (q ^ 2) m (d + 1) * ((q ^ (d + 1) + 1) * (q ^ (d + 1) - 1))) *
          ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1) := by ring
    _ = (qBinom (q ^ 2) m d * ((q ^ 2) ^ (m - d) - 1)) *
          ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1) := by rw [hdiff_sq, hstep]
    _ = qBinom (q ^ 2) m d * (∏ j ∈ Finset.range d, (q ^ (j + 1) + 1)) *
          ((q ^ 2) ^ (m - d) - 1) := by ring

/-- Exact clearing-denominator product identity: when `Even r` and `2 * d ≤ r`,
`isotropicSubspaceCount q r d * ∏ j ∈ Finset.range d, (q ^ d - q ^ j) =
  ∏ j ∈ Finset.range d, (q ^ (r - j) - q ^ j)`. -/
public theorem isotropicSubspaceCount_mul_prod_eq (q : ℕ) {r d : ℕ} (hr : Even r)
    (hd : 2 * d ≤ r) :
    isotropicSubspaceCount q r d * ∏ j ∈ Finset.range d, (q ^ d - q ^ j) =
      ∏ j ∈ Finset.range d, (q ^ (r - j) - q ^ j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : 2 * d ≤ r := by omega
    have hprod_denom :
        ∏ j ∈ Finset.range (d + 1), (q ^ (d + 1) - q ^ j) =
          (q ^ (d + 1) - 1) * q ^ d * ∏ j ∈ Finset.range d, (q ^ d - q ^ j) := by
      rw [Finset.prod_range_succ']
      have hterm : ∀ j, q ^ (d + 1) - q ^ (j + 1) = q * (q ^ d - q ^ j) := fun j ↦ by
        rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_zero]
      ring
    have hfactor_r : q ^ (r - d) - q ^ d = q ^ d * (q ^ (r - 2 * d) - 1) := by
      have hexp : d + (r - 2 * d) = r - d := by omega
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
    calc
      isotropicSubspaceCount q r (d + 1) * ∏ j ∈ Finset.range (d + 1), (q ^ (d + 1) - q ^ j)
        = (isotropicSubspaceCount q r (d + 1) * (q ^ (d + 1) - 1)) * q ^ d *
            ∏ j ∈ Finset.range d, (q ^ d - q ^ j) := by rw [hprod_denom]; ring
      _ = (isotropicSubspaceCount q r d * ∏ j ∈ Finset.range d, (q ^ d - q ^ j)) *
            (q ^ d * (q ^ (r - 2 * d) - 1)) := by
          rw [isotropicSubspaceCount_succ_mul_sub_one q hr hd]; ring
      _ = ∏ j ∈ Finset.range (d + 1), (q ^ (r - j) - q ^ j) := by
          rw [ih hd', ← hfactor_r, Finset.prod_range_succ]

/-- In any finite-dimensional nondegenerate bilinear space `(V, B)` over a field `K`, if
`Module.finrank K V / 2 < d`, no `d`-dimensional `B`-isotropic subspace exists. -/
public theorem isEmpty_isotropicSubspace_of_gt {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : BilinForm K V} (hnd : B.Nondegenerate) {d : ℕ}
    (hd : Module.finrank K V / 2 < d) :
    IsEmpty {U : Submodule K V | IsIsotropic B U ∧ Module.finrank K U = d} :=
  ⟨fun ⟨U, hU_iso, _⟩ ↦ by
    have hle := B.two_mul_finrank_le_finrank_of_le_orthogonal hnd hU_iso
    omega⟩

private theorem natCard_isotropic_linearIndependent_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {r d : ℕ} (hV : Module.finrank F V = r)
    (hd : 2 * d ≤ r) :
    Nat.card {s : Fin d → V //
        IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s} =
      ∏ j ∈ Finset.range d, (Fintype.card F ^ (r - j) - Fintype.card F ^ j) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  induction d with
  | zero =>
    let _ : Unique {s : Fin 0 → V //
        IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s} :=
      { default := ⟨0, by simp, linearIndependent_empty_type⟩
        uniq := fun ⟨s, _⟩ ↦ Subtype.ext (funext fun i ↦ isEmptyElim i) }
    exact Fintype.card_unique
  | succ d ih =>
    have hd' : 2 * d ≤ r := by omega
    let Base := {s : Fin d → V //
      IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s}
    let Fiber (u : Base) :=
      {v : V // v ∈ B.orthogonal (Submodule.span F (Set.range u.val)) ∧
        v ∉ Submodule.span F (Set.range u.val)}
    let fwd : {s : Fin (d + 1) → V //
        IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s} →
        Σ u : Base, Fiber u :=
      fun ⟨s, hiso, hli⟩ ↦
        let s₀ : Fin d → V := Fin.tail s
        have hspan_le : Submodule.span F (Set.range s₀) ≤ Submodule.span F (Set.range s) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)
        have hli_pair := linearIndependent_finSucc.mp hli
        have horth : s 0 ∈ B.orthogonal (Submodule.span F (Set.range s₀)) :=
          mem_orthogonal_iff.mpr fun x hx ↦
            isIsotropic_iff_forall.mp hiso x (hspan_le hx) (s 0) (Submodule.subset_span ⟨0, rfl⟩)
        ⟨⟨s₀, hiso.mono hspan_le, hli_pair.1⟩, ⟨s 0, horth, hli_pair.2⟩⟩
    let bwd : (Σ u : Base, Fiber u) →
        {s : Fin (d + 1) → V //
          IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s} :=
      fun ⟨⟨s₀, hiso₀, hli₀⟩, ⟨v, horth, hnotmem⟩⟩ ↦
        let s : Fin (d + 1) → V := Fin.cons v s₀
        have hspan_eq : Submodule.span F (Set.range s) =
            Submodule.span F (Set.range s₀) ⊔ F ∙ v := by
          rw [Fin.range_cons v s₀, Submodule.span_insert, sup_comm]
        ⟨s, hspan_eq ▸ IsAlt.isIsotropic_sup_span_singleton hB hiso₀ horth,
          linearIndependent_finCons.mpr ⟨hli₀, hnotmem⟩⟩
    have hleft : Function.LeftInverse bwd fwd := fun ⟨s, _⟩ ↦ Subtype.ext (Fin.cons_self_tail s)
    have hright : Function.RightInverse bwd fwd := by
      rintro ⟨⟨s₀, _⟩, ⟨v, _⟩⟩
      have hfst_val : (fwd (bwd ⟨⟨s₀, ‹_›⟩, ⟨v, ‹_›⟩⟩)).1.val = s₀ := by ext i; simp [fwd, bwd]
      refine Sigma.ext (Subtype.ext hfst_val) ((Subtype.heq_iff_coe_eq ?_).mpr rfl)
      intro x; rw [hfst_val]
    rw [Fintype.card_congr ⟨fwd, bwd, hleft, hright⟩, Fintype.card_sigma]
    have hfib : ∀ u : Base, Fintype.card (Fiber u) =
        Fintype.card F ^ (r - d) - Fintype.card F ^ d := fun ⟨s₀, hiso₀, hli₀⟩ ↦ by
      let W := Submodule.span F (Set.range s₀)
      let Wperp := B.orthogonal W
      have hdimW : Module.finrank F W = d := by rw [finrank_span_eq_card hli₀, Fintype.card_fin]
      have hdimWperp : Module.finrank F Wperp = r - d := by
        rw [B.finrank_orthogonal hnd W, hV, hdimW]
      have hpart :=
        Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ∈ Wperp)) (p := (· ∈ W))
      have heq1 : (Finset.univ.filter (· ∈ Wperp)).filter (· ∈ W) = Finset.univ.filter (· ∈ W) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hx ↦ hiso₀ hx
      have heq2 : (Finset.univ.filter (· ∈ Wperp)).filter (· ∉ W) =
          Finset.univ.filter (fun x : V ↦ x ∈ Wperp ∧ x ∉ W) := by ext x; simp [Finset.mem_filter]
      have hcardW : (Finset.univ.filter (· ∈ W)).card = Fintype.card F ^ d := by
        rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := W), hdimW]
      have hcardWperp : (Finset.univ.filter (· ∈ Wperp)).card = Fintype.card F ^ (r - d) := by
        rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := Wperp), hdimWperp]
      rw [heq1, heq2, hcardW, hcardWperp] at hpart
      have hcardFib : Fintype.card (Fiber ⟨s₀, hiso₀, hli₀⟩) =
          (Finset.univ.filter (fun x : V ↦ x ∈ Wperp ∧ x ∉ W)).card := Fintype.card_subtype _
      omega
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [ih hd', Finset.prod_range_succ]

/-- **Exact enumeration of `d`-dimensional isotropic subspaces**: for a finite-dimensional
`F`-vector space `V` of dimension `Module.finrank F V = r` over a finite field `F` equipped with a
nondegenerate alternating bilinear form `B`, the number of `d`-dimensional `B`-isotropic subspaces
of `V` is `isotropicSubspaceCount (Nat.card F) r d`. -/
public theorem natCard_isotropicSubspace_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {r : ℕ} (hV : Module.finrank F V = r) (d : ℕ) :
    Nat.card {U : Submodule F V | IsIsotropic B U ∧ Module.finrank F U = d} =
      isotropicSubspaceCount (Nat.card F) r d := by
  have heven : Even r := hV ▸ hB.even_finrank hnd
  rcases lt_or_ge (r / 2) d with hgt | hle
  · rw [isotropicSubspaceCount_eq_zero_of_gt _ hgt]
    exact Nat.card_eq_zero.mpr (.inl (isEmpty_isotropicSubspace_of_gt hnd (hV ▸ hgt)))
  · have hd : 2 * d ≤ r := by omega
    have : Finite V := Module.finite_of_finite F
    cases nonempty_fintype F
    classical
    have : Fintype V := Fintype.ofFinite V
    let q := Fintype.card F
    rw [show Nat.card F = q from Nat.card_eq_fintype_card]
    have hdenom_pos : 0 < ∏ j ∈ Finset.range d, (q ^ d - q ^ j) :=
      Finset.prod_pos fun j hj ↦
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card (Finset.mem_range.mp hj))
    apply Nat.eq_of_mul_eq_mul_right hdenom_pos
    rw [isotropicSubspaceCount_mul_prod_eq q heven hd,
      ← natCard_isotropic_linearIndependent_eq hB hnd hV hd]
    let Ssub : Finset (Submodule F V) :=
      Finset.univ.filter (fun U : Submodule F V ↦ IsIsotropic B U ∧ Module.finrank F U = d)
    let Sfib (U : Submodule F V) : Finset (Fin d → V) :=
      Finset.univ.filter (fun s : Fin d → V ↦
        Submodule.span F (Set.range s) = U ∧ LinearIndependent F s)
    let Stuple : Finset (Fin d → V) :=
      Finset.univ.filter (fun s : Fin d → V ↦
        IsIsotropic B (Submodule.span F (Set.range s)) ∧ LinearIndependent F s)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    change Ssub.card * ∏ j ∈ Finset.range d, (q ^ d - q ^ j) = Stuple.card
    have hpart : Stuple = Ssub.biUnion Sfib := by
      ext s
      simp only [Stuple, Ssub, Sfib, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      refine ⟨fun ⟨hiso, hli⟩ ↦ ⟨Submodule.span F (Set.range s),
        ⟨hiso, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl, hli⟩, ?_⟩
      rintro ⟨U, ⟨hiso, _⟩, rfl, hli⟩; exact ⟨hiso, hli⟩
    have hdisj : (Ssub : Set (Submodule F V)).PairwiseDisjoint Sfib := by
      intro U₁ _ U₂ _ hne
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      simp only [Sfib, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
    have hfib : ∀ U ∈ Ssub, (Sfib U).card = ∏ j ∈ Finset.range d, (q ^ d - q ^ j) := by
      intro U hU
      simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hcongr :
          Nat.card {s : Fin d → V //
            Submodule.span F (Set.range s) = U ∧ LinearIndependent F s} =
            Nat.card {u : Fin d → U // LinearIndependent F u} :=
        Nat.card_congr
          { toFun := fun ⟨s, hspan, hli⟩ ↦
              ⟨fun i ↦ ⟨s i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩,
                LinearIndependent.of_comp U.subtype hli⟩
            invFun := fun ⟨u, hli_u⟩ ↦
              ⟨fun i ↦ (u i : V), by
                have hspan_u : Submodule.span F (Set.range u) = ⊤ :=
                  Submodule.eq_top_of_finrank_eq
                    ((finrank_span_eq_card hli_u).trans (by rw [Fintype.card_fin, hU.2]))
                have hmap : (Submodule.span F (Set.range u)).map U.subtype =
                    Submodule.span F (Set.range fun i ↦ (u i : V)) := by
                  rw [Submodule.map_span, ← Set.range_comp]; rfl
                rw [← hmap, hspan_u, Submodule.map_top, Submodule.range_subtype],
                hli_u.map' U.subtype (Submodule.ker_subtype U)⟩
            left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
      rw [hcongr, card_linearIndependent (K := F) (V := U) (k := d) (by omega), hU.2,
        ← Fin.prod_univ_eq_prod_range]
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Weighted isotropic subspace term `a(d) = q ^ (d.choose 2) * isotropicSubspaceCount q r d`
appearing in the `q`-adic limit `isotropicHomLimit q r`. -/
def isotropicSubspaceTerm (q r d : ℕ) : ℕ :=
  q ^ (d.choose 2) * isotropicSubspaceCount q r d

/-- Definitional unfolding of `LinearMap.BilinForm.isotropicSubspaceTerm`. -/
lemma isotropicSubspaceTerm_def (q r d : ℕ) :
    isotropicSubspaceTerm q r d = q ^ (d.choose 2) * isotropicSubspaceCount q r d := rfl

@[simp, grind =]
lemma isotropicSubspaceTerm_zero (q r : ℕ) : isotropicSubspaceTerm q r 0 = 1 := by
  simp [isotropicSubspaceTerm_def]

/-- Gaussian `q²`-binomial expansion of `isotropicSubspaceTerm`. -/
theorem isotropicSubspaceTerm_eq_qBinom_mul_prod (q r d : ℕ) :
    isotropicSubspaceTerm q r d =
      q ^ (d.choose 2) * qBinom (q ^ 2) (r / 2) d *
        ∏ j ∈ Finset.range d, (q ^ (j + 1) + 1) := by
  rw [isotropicSubspaceTerm_def, isotropicSubspaceCount_def, mul_assoc]

/-- Step recurrence for `isotropicSubspaceTerm`: when `Even r` and `2 * (d + 1) ≤ r`,
`isotropicSubspaceTerm q r (d + 1) * (q ^ (d + 1) - 1) =
  isotropicSubspaceTerm q r d * (q ^ (r - d) - q ^ d)`. -/
theorem isotropicSubspaceTerm_mul_pow_sub_one (q : ℕ) {r d : ℕ} (hr : Even r)
    (hd : 2 * (d + 1) ≤ r) :
    isotropicSubspaceTerm q r (d + 1) * (q ^ (d + 1) - 1) =
      isotropicSubspaceTerm q r d * (q ^ (r - d) - q ^ d) := by
  have hchoose : (d + 1).choose 2 = d.choose 2 + d := by
    simpa [add_comm] using Nat.choose_succ_succ' d 1
  have hfactor : q ^ (r - d) - q ^ d = q ^ d * (q ^ (r - 2 * d) - 1) := by
    have hexp : d + (r - 2 * d) = r - d := by omega
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
  rw [isotropicSubspaceTerm_def, isotropicSubspaceTerm_def, hchoose, pow_add, hfactor]
  calc
    q ^ d.choose 2 * q ^ d * isotropicSubspaceCount q r (d + 1) * (q ^ (d + 1) - 1)
      = q ^ d.choose 2 * q ^ d *
          (isotropicSubspaceCount q r (d + 1) * (q ^ (d + 1) - 1)) := by ring
    _ = q ^ d.choose 2 * isotropicSubspaceCount q r d * (q ^ d * (q ^ (r - 2 * d) - 1)) := by
        rw [isotropicSubspaceCount_succ_mul_sub_one q hr hd]; ring

/-- Positivity of `isotropicSubspaceTerm q r d` for `1 ≤ q` and `d ≤ r / 2`. -/
theorem isotropicSubspaceTerm_pos {q r d : ℕ} (hq : 1 ≤ q) (hd : d ≤ r / 2) :
    0 < isotropicSubspaceTerm q r d := by
  rw [isotropicSubspaceTerm_eq_qBinom_mul_prod]
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq) (Nat.qBinom_pos (q ^ 2) hd))
    (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)

/-- Strict step inequality `isotropicSubspaceTerm q r d < isotropicSubspaceTerm q r (d + 1)` when
`2 ≤ q`, `Even r`, and `2 * (d + 1) ≤ r`. -/
theorem isotropicSubspaceTerm_lt_succ {q r d : ℕ} (hq : 2 ≤ q) (hr : Even r)
    (hd : 2 * (d + 1) ≤ r) :
    isotropicSubspaceTerm q r d < isotropicSubspaceTerm q r (d + 1) := by
  have hstep := isotropicSubspaceTerm_mul_pow_sub_one q hr hd
  have hq1 : 1 ≤ q := by omega
  have hpos_d : 0 < isotropicSubspaceTerm q r d := isotropicSubspaceTerm_pos hq1 (by omega)
  have hnum_gt : q ^ (d + 1) - 1 < q ^ (r - d) - q ^ d := by
    have hpow_le : q ^ (d + 2) ≤ q ^ (r - d) := Nat.pow_le_pow_right hq1 (by omega)
    have hmul : q ^ d * (q + 1) < q ^ d * q ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.one_le_pow d q hq1)
    have hpow_d2 : q ^ d * q ^ 2 = q ^ (d + 2) := by rw [← pow_add]
    have hpow_d1 : q ^ d * (q + 1) = q ^ (d + 1) + q ^ d := by rw [mul_add, mul_one, ← pow_succ]
    omega
  by_contra! hle
  have hmul_le := Nat.mul_le_mul_right (q ^ (d + 1) - 1) hle
  have hmul_lt := Nat.mul_lt_mul_of_pos_left hnum_gt hpos_d
  omega

/-- **Strict monotonicity of `isotropicSubspaceTerm`**: for `2 ≤ q` and `Even r`, the weighted
sequence `d ↦ isotropicSubspaceTerm q r d` is strictly increasing on `Finset.range (r / 2 + 1)`. -/
theorem strictMonoOn_isotropicSubspaceTerm {q r : ℕ} (hq : 2 ≤ q) (hr : Even r) :
    StrictMonoOn (isotropicSubspaceTerm q r) (Finset.range (r / 2 + 1)) := by
  obtain ⟨m, rfl⟩ := hr
  have hm : (m + m) / 2 = m := by omega
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio, hm] at hi hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hi hij
  induction k with
  | zero =>
    simpa [Nat.add_assoc] using
      isotropicSubspaceTerm_lt_succ hq ⟨m, rfl⟩ (by omega : 2 * (i + 1) ≤ m + m)
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := isotropicSubspaceTerm_lt_succ hq ⟨m, rfl⟩ (by omega : 2 * (i + k + 1 + 1) ≤ m + m)
    simpa [Nat.add_assoc] using h1.trans h2

end IsotropicSubspaceCount

/-! ### Part 3: Isotropic Homomorphism Count, `q ^ a`-Congruence, and `p`-adic Valuation -/

section IsotropicHomLimit

/-- The `q`-adic limit integer
`C(q, r) = ∑ d ∈ Finset.range (r / 2 + 1), (-1) ^ d * isotropicSubspaceTerm q r d` governing the
congruence class of isotropic linear maps modulo `q ^ a`. -/
def isotropicHomLimit (q r : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (r / 2 + 1), (-1 : ℤ) ^ d * (isotropicSubspaceTerm q r d : ℤ)

/-- Definitional unfolding of `LinearMap.BilinForm.isotropicHomLimit`. -/
lemma isotropicHomLimit_def (q r : ℕ) :
    isotropicHomLimit q r =
      ∑ d ∈ Finset.range (r / 2 + 1), (-1 : ℤ) ^ d * (isotropicSubspaceTerm q r d : ℤ) := rfl

/-- At ambient dimension `r = 0`, `isotropicHomLimit q 0 = 1`. -/
@[simp, grind =]
theorem isotropicHomLimit_zero (q : ℕ) : isotropicHomLimit q 0 = 1 := by
  simp [isotropicHomLimit_def]

/-- At ambient dimension `r = 2`, `isotropicHomLimit q 2 = -(q : ℤ)`. -/
theorem isotropicHomLimit_two (q : ℕ) : isotropicHomLimit q 2 = -(q : ℤ) := by
  rw [isotropicHomLimit_def, show (2 : ℕ) / 2 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, isotropicSubspaceTerm_zero]
  have h1 : isotropicSubspaceTerm q 2 1 = q + 1 := by
    simp [isotropicSubspaceTerm_def, isotropicSubspaceCount_def]
  rw [h1]
  push_cast
  ring

private lemma sign_mul_alternating_sum_pos (f : ℕ → ℤ) (hf0 : 0 < f 0) :
    ∀ n : ℕ, StrictMonoOn f (Finset.range (n + 1)) →
      0 < (-1 : ℤ) ^ n * ∑ d ∈ Finset.range (n + 1), (-1 : ℤ) ^ d * f d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hmono
    match n with
    | 0 => simpa using hf0
    | 1 =>
      have h01 : f 0 < f 1 :=
        hmono (by simp : 0 ∈ (Finset.range 2 : Set ℕ)) (by simp : 1 ∈ (Finset.range 2 : Set ℕ))
          (by decide)
      rw [show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      linarith
    | m + 2 =>
      have hprev := ih m (by omega) (hmono.mono fun x hx ↦ by
        simp only [Finset.coe_range, Set.mem_Iio] at hx ⊢; omega)
      have hlt_top : f (m + 1) < f (m + 2) :=
        hmono (by simp : m + 1 ∈ (Finset.range (m + 3) : Set ℕ))
          (by simp : m + 2 ∈ (Finset.range (m + 3) : Set ℕ)) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsign1 : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by ring
      have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsign2 : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (m + 1) * f (m + 1) +
          (-1 : ℤ) ^ (m + 2) * f (m + 2)) = f (m + 2) - f (m + 1) := by
        calc
          (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (m + 1) * f (m + 1) + (-1 : ℤ) ^ (m + 2) * f (m + 2))
            = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (f (m + 2) - f (m + 1)) := by ring
          _ = f (m + 2) - f (m + 1) := by rw [hsq, one_mul]
      calc
        0 < (-1 : ℤ) ^ m * ∑ d ∈ Finset.range (m + 1), (-1 : ℤ) ^ d * f d +
              (f (m + 2) - f (m + 1)) := by linarith
        _ = (-1 : ℤ) ^ (m + 2) *
              ((∑ d ∈ Finset.range (m + 1), (-1 : ℤ) ^ d * f d) +
                (-1 : ℤ) ^ (m + 1) * f (m + 1) + (-1 : ℤ) ^ (m + 2) * f (m + 2)) := by
            rw [hsign1, ← hsign2]; ring

/-- **Strict positivity of the sign-normalized limit `(-1) ^ (r / 2) * isotropicHomLimit q r`**:
for every `2 ≤ q` and `Even r`, `0 < (-1 : ℤ) ^ (r / 2) * isotropicHomLimit q r`. -/
theorem sign_mul_isotropicHomLimit_pos {q r : ℕ} (hq : 2 ≤ q) (hr : Even r) :
    0 < (-1 : ℤ) ^ (r / 2) * isotropicHomLimit q r := by
  rw [isotropicHomLimit_def]
  refine sign_mul_alternating_sum_pos (fun d ↦ (isotropicSubspaceTerm q r d : ℤ))
    (by simp) (r / 2) fun i hi j hj hij ↦ ?_
  exact Int.ofNat_lt.mpr (strictMonoOn_isotropicSubspaceTerm hq hr hi hj hij)

/-- **Nonvanishing of `isotropicHomLimit`**: for `2 ≤ q` and `Even r`,
`isotropicHomLimit q r ≠ 0`. -/
theorem isotropicHomLimit_ne_zero {q r : ℕ} (hq : 2 ≤ q) (hr : Even r) :
    isotropicHomLimit q r ≠ 0 := fun h0 ↦ by
  have hpos := sign_mul_isotropicHomLimit_pos hq hr
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For any bilinear form `B` on `V` and linear map `φ : A →ₗ[R] V`, the pullback `B.comp φ φ`
vanishes if and only if `LinearMap.range φ` is `B`-isotropic. -/
theorem comp_self_eq_zero_iff_isIsotropic_range {R A V : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid V] [Module R V]
    (B : BilinForm R V) (φ : A →ₗ[R] V) :
    B.comp φ φ = 0 ↔ IsIsotropic B (LinearMap.range φ) := by
  rw [isIsotropic_iff_forall]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext₂ fun x y ↦ h (φ x) ⟨x, rfl⟩ (φ y) ⟨y, rfl⟩⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simpa [comp_apply] using DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- Over a finite field `F`, for finite-dimensional `F`-vector spaces `A` and `V` and any bilinear
form `B` on `V`, the set `{φ : A →ₗ[F] V | B.comp φ φ = 0}` of `B`-isotropic linear maps has
strictly positive cardinality because the zero linear map is isotropic. -/
theorem natCard_isotropic_linearMap_pos {F A V : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (B : BilinForm F V) :
    0 < Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (A →ₗ[F] V) :=
    Finite.of_equiv _ ((Module.finBasis F A).constr F (M' := V)).toEquiv
  have : Nonempty {φ : A →ₗ[F] V | B.comp φ φ = 0} :=
    ⟨⟨0, LinearMap.ext₂ fun _ _ ↦ by simp⟩⟩
  exact Nat.card_pos

/-- **Exact enumeration of isotropic linear maps**: over a finite field `F`, for a
finite-dimensional `F`-vector space `A` of dimension `a` and a finite-dimensional `F`-vector space
`V` of dimension `r` carrying a nondegenerate alternating bilinear form `B`,
`Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0}` equals
`∑ d ∈ Finset.range (min a (r / 2) + 1),
  surjectiveLinearMapCount (Nat.card F) a d * isotropicSubspaceCount (Nat.card F) r d`. -/
theorem natCard_isotropic_linearMap_eq_sum {F A V : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {a r : ℕ} (hA : Module.finrank F A = a) (hV : Module.finrank F V = r) :
    Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} =
      ∑ d ∈ Finset.range (min a (r / 2) + 1),
        surjectiveLinearMapCount (Nat.card F) a d *
          isotropicSubspaceCount (Nat.card F) r d := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (A →ₗ[F] V) :=
    Finite.of_equiv _ ((Module.finBasis F A).constr F (M' := V)).toEquiv
  cases nonempty_fintype F
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (A →ₗ[F] V) := Fintype.ofFinite (A →ₗ[F] V)
  let Shom : Finset (A →ₗ[F] V) := Finset.univ.filter (fun φ : A →ₗ[F] V ↦ B.comp φ φ = 0)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Shom.card = _
  let Ssub (d : ℕ) : Finset (Submodule F V) :=
    Finset.univ.filter (fun U : Submodule F V ↦ IsIsotropic B U ∧ Module.finrank F U = d)
  let Sfib (U : Submodule F V) : Finset (A →ₗ[F] V) :=
    Finset.univ.filter (fun φ : A →ₗ[F] V ↦ LinearMap.range φ = U)
  have hpart_d :
      Shom = (Finset.range (min a (r / 2) + 1)).biUnion (fun d ↦ (Ssub d).biUnion Sfib) := by
    ext φ
    simp only [Shom, Ssub, Sfib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, comp_self_eq_zero_iff_isIsotropic_range B]
    refine ⟨fun hiso ↦ ?_, fun ⟨_, _, _, ⟨hiso, _⟩, hU⟩ ↦ hU ▸ hiso⟩
    have h1 : Module.finrank F (LinearMap.range φ) ≤ a := hA ▸ LinearMap.finrank_range_le φ
    have h2 : 2 * Module.finrank F (LinearMap.range φ) ≤ r :=
      hV ▸ B.two_mul_finrank_le_finrank_of_le_orthogonal hnd hiso
    exact ⟨Module.finrank F (LinearMap.range φ), by omega, LinearMap.range φ, ⟨hiso, rfl⟩, rfl⟩
  have hdisj_d :
      (↑(Finset.range (min a (r / 2) + 1)) : Set ℕ).PairwiseDisjoint
        (fun d ↦ (Ssub d).biUnion Sfib) := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun φ h₁ h₂ ↦ ?_
    simp only [Ssub, Sfib, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      at h₁ h₂
    obtain ⟨U₁, ⟨_, hdim₁⟩, rfl⟩ := h₁
    obtain ⟨U₂, ⟨_, hdim₂⟩, hr₂⟩ := h₂
    exact hne (hdim₁.symm.trans (hr₂ ▸ hdim₂))
  rw [hpart_d, Finset.card_biUnion hdisj_d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hdisj_U : (Ssub d : Set (Submodule F V)).PairwiseDisjoint Sfib := by
    intro U₁ _ U₂ _ hne
    refine Finset.disjoint_left.mpr fun φ h₁ h₂ ↦ ?_
    simp only [Sfib, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hfib_card : ∀ U ∈ Ssub d,
      (Sfib U).card = surjectiveLinearMapCount (Nat.card F) a d := by
    intro U hU
    simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← natCard_surjective_linearMap_eq (A := A) (W := U) hA hU.2]
    exact Nat.card_congr
      { toFun := fun ⟨φ, hrange⟩ ↦
          ⟨φ.codRestrict U (fun x ↦ hrange ▸ LinearMap.mem_range_self φ x), fun ⟨y, hy⟩ ↦ by
            obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hrange.symm ▸ hy)
            exact ⟨x, Subtype.ext hx⟩⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨U.subtype.comp f, le_antisymm
            ((LinearMap.range_comp_le_range f U.subtype).trans_eq (Submodule.range_subtype U))
            fun y hy ↦ by
              obtain ⟨x, hx⟩ := hf ⟨y, hy⟩
              exact ⟨x, congrArg Subtype.val hx⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }
  have hsub_card : (Ssub d).card = isotropicSubspaceCount (Nat.card F) r d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_isotropicSubspace_eq hB hnd hV d
  rw [Finset.card_biUnion hdisj_U, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
    hsub_card, mul_comm]

/-- **`q ^ a`-congruence for isotropic linear maps**: over a finite field `F` of cardinality
`q = Nat.card F`, for finite-dimensional `F`-vector spaces `A` (`finrank F A = a`) and `V`
(`finrank F V = r`) with a nondegenerate alternating form `B` on `V`, if `r / 2 ≤ a`, then
`(Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} : ℤ) ≡ isotropicHomLimit q r [ZMOD q ^ a]`. -/
theorem natCard_isotropic_linearMap_modEq {F A V : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {a r : ℕ} (hA : Module.finrank F A = a) (hV : Module.finrank F V = r) (hra : r / 2 ≤ a) :
    (Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} : ℤ) ≡
      isotropicHomLimit (Nat.card F) r [ZMOD (Nat.card F : ℤ) ^ a] := by
  have hq1 : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  rw [natCard_isotropic_linearMap_eq_sum hB hnd hA hV, Nat.min_eq_right hra, Nat.cast_sum,
    isotropicHomLimit_def]
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun d _ ↦ Int.modEq_iff_dvd.mp ?_
  rw [Nat.cast_mul, isotropicSubspaceTerm_def]
  refine ((surjectiveLinearMapCount_modEq hq1 a d).mul_right
    (isotropicSubspaceCount (Nat.card F) r d : ℤ)).trans ?_
  push_cast
  rw [mul_assoc]

/-- Specialization of `natCard_isotropic_linearMap_modEq` under the hypothesis `2 * r ≤ a`. -/
theorem natCard_isotropic_linearMap_modEq_of_two_mul_le {F A V : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {a r : ℕ} (hA : Module.finrank F A = a) (hV : Module.finrank F V = r) (hra : 2 * r ≤ a) :
    (Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} : ℤ) ≡
      isotropicHomLimit (Nat.card F) r [ZMOD (Nat.card F : ℤ) ^ a] :=
  natCard_isotropic_linearMap_modEq hB hnd hA hV (by omega)

/-- **`p`-adic valuation stabilization for isotropic linear maps**: over a prime-order field `F`
with `Nat.card F = p` (`[Fact p.Prime]`), if `r / 2 ≤ a` and
`padicValNat p (isotropicHomLimit p r).natAbs < a`, then
`padicValNat p (Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0}) =
  padicValNat p (isotropicHomLimit p r).natAbs`. -/
theorem padicValNat_natCard_isotropic_linearMap_eq {F A V : Type*} [Field F] [Finite F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {p a r : ℕ} [hp_fact : Fact p.Prime] (hF : Nat.card F = p)
    (hA : Module.finrank F A = a) (hV : Module.finrank F V = r) (hra : r / 2 ≤ a)
    (hval : padicValNat p (isotropicHomLimit p r).natAbs < a) :
    padicValNat p (Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0}) =
      padicValNat p (isotropicHomLimit p r).natAbs := by
  have hp : p.Prime := hp_fact.out
  have heven : Even r := hV ▸ hB.even_finrank hnd
  have habs_ne : (isotropicHomLimit p r).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (isotropicHomLimit_ne_zero hp.two_le heven)
  have hN_ne : Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} ≠ 0 :=
    (natCard_isotropic_linearMap_pos B).ne'
  have hmod : (Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} : ℤ) ≡
      isotropicHomLimit p r [ZMOD (p : ℤ) ^ a] := by
    simpa [hF] using natCard_isotropic_linearMap_modEq hB hnd hA hV hra
  have hdvd_iff_of_le_a : ∀ {k : ℕ}, k ≤ a →
      (p ^ k ∣ Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} ↔
        p ^ k ∣ (isotropicHomLimit p r).natAbs) := fun {k} hk ↦ by
    have hmod_k := hmod.of_dvd (pow_dvd_pow (p : ℤ) hk)
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd]
    simpa using hmod_k.dvd_iff
  let v := padicValNat p (isotropicHomLimit p r).natAbs
  have hv_dvd_C : p ^ v ∣ (isotropicHomLimit p r).natAbs := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one habs_ne, ← Nat.padicValNat_def]
  have hv1_not_dvd_C : ¬ p ^ (v + 1) ∣ (isotropicHomLimit p r).natAbs := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one habs_ne, ← Nat.padicValNat_def]
    exact Nat.not_succ_le_self v
  have hv_dvd_N : p ^ v ∣ Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} :=
    (hdvd_iff_of_le_a (Nat.le_of_lt hval)).mpr hv_dvd_C
  have hv1_not_dvd_N : ¬ p ^ (v + 1) ∣ Nat.card {φ : A →ₗ[F] V | B.comp φ φ = 0} :=
    fun h ↦ hv1_not_dvd_C ((hdvd_iff_of_le_a hval).mp h)
  rw [Nat.padicValNat_def]
  apply le_antisymm
  · by_contra! hgt
    exact hv1_not_dvd_N ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN_ne).mpr hgt)
  · exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN_ne).mp hv_dvd_N

end IsotropicHomLimit

/-! ### Part 4: Concrete `[Nontrivial]` Finite-Field Witnesses on `Fin 2 → ZMod 3` -/

section Witnesses

/-- Standard nondegenerate alternating form `(u 0 * v 1 - u 1 * v 0)` on `Fin 2 → ZMod 3`. -/
def stdSymplecticFinTwoZModThree : BilinForm (ZMod 3) (Fin 2 → ZMod 3) :=
  (LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂
      (LinearMap.proj (R := ZMod 3) (0 : Fin 2))
      (LinearMap.proj (R := ZMod 3) (1 : Fin 2)) -
    (LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂
      (LinearMap.proj (R := ZMod 3) (1 : Fin 2))
      (LinearMap.proj (R := ZMod 3) (0 : Fin 2))

/-- Definitional unfolding of `LinearMap.BilinForm.stdSymplecticFinTwoZModThree`. -/
lemma stdSymplecticFinTwoZModThree_def :
    stdSymplecticFinTwoZModThree =
      (LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂
          (LinearMap.proj (R := ZMod 3) (0 : Fin 2))
          (LinearMap.proj (R := ZMod 3) (1 : Fin 2)) -
        (LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂
          (LinearMap.proj (R := ZMod 3) (1 : Fin 2))
          (LinearMap.proj (R := ZMod 3) (0 : Fin 2)) := rfl

@[simp, grind =]
lemma stdSymplecticFinTwoZModThree_apply (u v : Fin 2 → ZMod 3) :
    stdSymplecticFinTwoZModThree u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- `stdSymplecticFinTwoZModThree` is alternating. -/
theorem isAlt_stdSymplecticFinTwoZModThree : stdSymplecticFinTwoZModThree.IsAlt := fun u ↦ by
  rw [stdSymplecticFinTwoZModThree_apply]; ring

/-- `stdSymplecticFinTwoZModThree` is nondegenerate. -/
theorem nondegenerate_stdSymplecticFinTwoZModThree :
    stdSymplecticFinTwoZModThree.Nondegenerate := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hleft : stdSymplecticFinTwoZModThree.SeparatingLeft := fun u hu ↦ by
    have hu0 : u 0 = 0 := by simpa using hu ![0, 1]
    have hu1 : u 1 = 0 := by simpa using hu ![1, 0]
    ext i; fin_cases i <;> assumption
  exact ⟨hleft, fun y hy ↦
    hleft y fun x ↦ isAlt_stdSymplecticFinTwoZModThree.isRefl.eq_zero (hy x)⟩

/-- Concrete witness: `Fin 2 → ZMod 3` has `3 + 1 = 4` isotropic lines (`1`-dimensional isotropic
subspaces) for `stdSymplecticFinTwoZModThree`. -/
theorem natCard_isotropicSubspace_stdSymplecticFinTwoZModThree_one :
    Nat.card {U : Submodule (ZMod 3) (Fin 2 → ZMod 3) |
      IsIsotropic stdSymplecticFinTwoZModThree U ∧ Module.finrank (ZMod 3) U = 1} = 4 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [natCard_isotropicSubspace_eq isAlt_stdSymplecticFinTwoZModThree
    nondegenerate_stdSymplecticFinTwoZModThree (Module.finrank_fin_fun (R := ZMod 3) (n := 2)) 1,
    Nat.card_zmod]
  rfl

/-- Concrete witness (`a = 4`, `r = 2`, satisfying `2 * r ≤ a`): the number of isotropic linear
maps `(Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3)` for `stdSymplecticFinTwoZModThree` is
`1 + (3 ^ 4 - 1) * 4 = 321`, satisfying `321 ≡ -3 [ZMOD 81]` (`isotropicHomLimit 3 2 = -3`). -/
theorem natCard_isotropic_linearMap_stdSymplecticFinTwoZModThree :
    Nat.card {φ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) |
      stdSymplecticFinTwoZModThree.comp φ φ = 0} = 321 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [natCard_isotropic_linearMap_eq_sum isAlt_stdSymplecticFinTwoZModThree
    nondegenerate_stdSymplecticFinTwoZModThree
    (Module.finrank_fin_fun (R := ZMod 3) (n := 4))
    (Module.finrank_fin_fun (R := ZMod 3) (n := 2)), Nat.card_zmod]
  rfl

/-- Concrete `3`-adic valuation witness (`a = 4`, `r = 2`): since `isotropicHomLimit 3 2 = -3` has
`padicValNat 3 3 = 1 < 4 = finrank`, the `3`-adic valuation of the number `321` of isotropic
linear maps `(Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3)` equals `1`. -/
theorem padicValNat_natCard_isotropic_linearMap_stdSymplecticFinTwoZModThree :
    padicValNat 3 (Nat.card {φ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) |
      stdSymplecticFinTwoZModThree.comp φ φ = 0}) = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval_lim : padicValNat 3 (isotropicHomLimit 3 2).natAbs = 1 := by
    rw [isotropicHomLimit_two, Int.natAbs_neg, Int.natAbs_natCast, Nat.padicValNat_def]
    exact Nat.multiplicity_self (by decide)
  rw [padicValNat_natCard_isotropic_linearMap_eq isAlt_stdSymplecticFinTwoZModThree
    nondegenerate_stdSymplecticFinTwoZModThree (Nat.card_zmod 3)
    (Module.finrank_fin_fun (R := ZMod 3) (n := 4))
    (Module.finrank_fin_fun (R := ZMod 3) (n := 2)) (by decide) (by omega), hval_lim]

end Witnesses

end LinearMap.BilinForm
