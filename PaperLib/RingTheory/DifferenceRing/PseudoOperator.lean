module

public import PaperLib.RingTheory.PowerSeries.SkewPowerSeries.Specializations

/-!
# Formal Pseudo-Difference Operators, Formal Inverses, and Conjugacy Integrability

This module develops formal Laurent and Taylor pseudo-difference operator rings over an
associative unital difference ring `(R, σ)` equipped with a ring automorphism `σ : R ≃+* R`,
together with exact two-sided formal inverses and operator conjugacy integrability identities:

- **Formal Taylor pseudo-difference operators (`DifferenceRing.TaylorDiffOp R σ`)**: formal series
  $\sum_{n \ge n_0} c_n \mathcal{S}^n$ with support bounded below in `ℤ`, carrying the twisted
  multiplication $(\sum_i p_i \mathcal{S}^i)(\sum_j q_j \mathcal{S}^j) = \sum_{i, j} p_i
  \sigma^i(q_j) \mathcal{S}^{i+j}$ and a canonical ring isomorphism
  `DifferenceRing.TaylorDiffOp.equivSkewLaurentSeries` onto `SkewLaurentSeries R σ`.
- **Formal Laurent pseudo-difference operators (`DifferenceRing.LaurentDiffOp R σ`)**: formal
  series $\sum_{n \le n_1} c_n \mathcal{S}^n$ with support bounded above in `ℤ`, carrying the same
  twisted multiplication rule and a canonical degree-reversing ring isomorphism
  `DifferenceRing.LaurentDiffOp.equivTaylor` onto `DifferenceRing.TaylorDiffOp R σ.symm`.
- **Commuting automorphism action (`DifferenceRing.TaylorDiffOp.mapRingHom`,
  `DifferenceRing.LaurentDiffOp.mapRingHom`)**: for any ring automorphism `τ : R ≃+* R` commuting
  with `σ`, termwise application of `τ` defines a ring automorphism on both formal
  pseudo-difference operator rings.
- **Exact two-sided formal inverses of first-order operators (`firstOrderInv`,
  `localTwoTermInv_mul`)**: closed-form bilateral inverses for
  $\mathcal{P} = C(X) + C(Y)\mathcal{S}$ in the Laurent regime ($Y \in R^\times$), the Taylor regime
  ($X \in R^\times$), and the singular local 2-term regime $H \mathcal{S}^{-1} + Z$, together with
  explicit low-order product expansions.

## Main declarations

- `DifferenceRing.TaylorDiffOp`, `DifferenceRing.LaurentDiffOp`: formal Taylor and Laurent
  pseudo-difference operator rings.
- `DifferenceRing.TaylorDiffOp.equivSkewLaurentSeries`,
  `DifferenceRing.LaurentDiffOp.equivTaylor`: canonical ring isomorphisms.
- `DifferenceRing.TaylorDiffOp.mapRingHom`, `DifferenceRing.LaurentDiffOp.mapRingHom`: termwise
  commuting automorphism action.
- `DifferenceRing.LaurentDiffOp.firstOrderInv`, `DifferenceRing.LaurentDiffOp.mul_firstOrderInv`,
  `DifferenceRing.LaurentDiffOp.firstOrderInv_mul`: exact two-sided formal Laurent inverse of
  $X + Y \mathcal{S}$.
- `DifferenceRing.TaylorDiffOp.firstOrderInv`, `DifferenceRing.TaylorDiffOp.mul_firstOrderInv`,
  `DifferenceRing.TaylorDiffOp.firstOrderInv_mul`: exact two-sided formal Taylor inverse of
  $X + Y \mathcal{S}$.
- `DifferenceRing.LaurentDiffOp.localTwoTermInv_mul`,
  `DifferenceRing.TaylorDiffOp.localTwoTermInv_mul`: exact two-term singular operator left inverse
  identities.

## References

* Louis Brady, Pavlos Xenitidis, *Systems of difference equations, symmetries and integrability
  conditions*, arXiv:2209.00524 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DifferenceRing

open PaperLib (SkewPowerSeries SkewLaurentSeries)

/-! ### Order, integer-power, and support helpers over `ℤ` -/

private lemma bddBelow_image_ofAdd_iff {s : Set ℤ} :
    BddBelow (Multiplicative.ofAdd '' s) ↔ BddBelow s := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Multiplicative.toAdd x, fun z hz ↦ hx ⟨z, hz, rfl⟩⟩
  · rintro ⟨x, hx⟩
    refine ⟨Multiplicative.ofAdd x, fun y hy ↦ ?_⟩
    rcases hy with ⟨z, hz, rfl⟩
    exact hx hz

private lemma isPWO_Ici_multiplicative (a : ℤ) :
    (Set.Ici (Multiplicative.ofAdd a)).IsPWO := by
  have hwf : (Set.Ici (Multiplicative.ofAdd a)).IsWF := by
    refine (InvImage.wf (fun x : Set.Ici (Multiplicative.ofAdd a) ↦
      (Multiplicative.toAdd x.val - a).toNat) Nat.lt_wfRel.wf).mono fun x y hxy ↦ ?_
    have hx : a ≤ Multiplicative.toAdd x.val := x.property
    have hy : a ≤ Multiplicative.toAdd y.val := y.property
    change Multiplicative.toAdd x.val < Multiplicative.toAdd y.val at hxy
    change (Multiplicative.toAdd x.val - a).toNat < (Multiplicative.toAdd y.val - a).toNat
    omega
  exact hwf.isPWO

private lemma zpow_ringEquiv_comm {R : Type*} [Ring R] (σ τ : R ≃+* R)
    (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) (n : ℤ) (r : R) :
    τ ((σ ^ n) r) = (σ ^ n) (τ r) := by
  have h1 : ∀ m : ℕ, τ ((σ ^ m) r) = (σ ^ m) (τ r) := by
    intro m
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      change τ ((σ ^ m) (σ r)) = (σ ^ m) (σ (τ r))
      rw [ih, ← hcomm]
  have hsymm : ∀ s : R, τ (σ.symm s) = σ.symm (τ s) := by
    intro s
    apply σ.injective
    rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  have h2 : ∀ m : ℕ, τ ((σ.symm ^ m) r) = (σ.symm ^ m) (τ r) := by
    intro m
    clear h1
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      change τ ((σ.symm ^ m) (σ.symm r)) = (σ.symm ^ m) (σ.symm (τ r))
      rw [ih, ← hsymm]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact h1 m
  | negSucc m =>
    have hp : (σ ^ Int.negSucc m : R ≃+* R) = σ.symm ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [hp]
    exact h2 (m + 1)

private lemma zpow_neg_two_apply {R : Type*} [Ring R] (σ : R ≃+* R) (r : R) :
    (σ ^ (-2 : ℤ)) r = σ.symm (σ.symm r) := by
  have hz : (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) := by omega
  rw [hz, zpow_add, zpow_neg_one]
  rfl

private lemma zpow_two_apply {R : Type*} [Ring R] (σ : R ≃+* R) (r : R) :
    (σ ^ (2 : ℤ)) r = σ (σ r) := by
  have hz : (2 : ℤ) = (1 : ℤ) + (1 : ℤ) := by omega
  rw [hz, zpow_add, zpow_one]
  rfl

/-! ### Formal Taylor pseudo-difference operators -/

/-- Formal Taylor pseudo-difference operators $\sum_{n \ge n_0} c_n \mathcal{S}^n$ over an
associative unital ring $R$ with automorphism $\sigma : R \simeq+* R$, indexed by $n \in \mathbb{Z}$
with support bounded below. -/
@[ext]
structure TaylorDiffOp (R : Type*) [Ring R] (σ : R ≃+* R) where
  /-- The coefficient of $\mathcal{S}^n$ in a formal Taylor pseudo-difference operator. -/
  coeff : ℤ → R
  /-- The support `{n : ℤ | coeff n ≠ 0}` is bounded below in `ℤ`. -/
  bddBelow_support' : BddBelow (Function.support coeff)

namespace TaylorDiffOp

section RingStructure

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Canonical conversion from `SkewLaurentSeries R σ` to `TaylorDiffOp R σ`. -/
@[reducible]
def ofSkewLaurentSeries (f : SkewLaurentSeries R σ) : TaylorDiffOp R σ where
  coeff n := f.coeff (Multiplicative.ofAdd n)
  bddBelow_support' := by
    classical
    by_cases hne : f.support.Nonempty
    · refine ⟨Multiplicative.toAdd (f.isPWO_support.isWF.min hne), fun n hn ↦ ?_⟩
      exact f.isPWO_support.isWF.min_le hne hn
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun n hn ↦ False.elim ?_⟩
      change Multiplicative.ofAdd n ∈ f.support at hn
      rw [hne] at hn
      exact hn

/-- Canonical conversion from `TaylorDiffOp R σ` to `SkewLaurentSeries R σ`. -/
@[reducible]
def toSkewLaurentSeries (P : TaylorDiffOp R σ) : SkewLaurentSeries R σ where
  coeff x := P.coeff (Multiplicative.toAdd x)
  isPWO_support' := by
    rcases P.bddBelow_support' with ⟨b, hb⟩
    have hwf :
        (Function.support fun x : Multiplicative ℤ ↦ P.coeff (Multiplicative.toAdd x)).IsWF := by
      refine (InvImage.wf
        (fun x : Function.support (fun x : Multiplicative ℤ ↦ P.coeff (Multiplicative.toAdd x)) ↦
          (Multiplicative.toAdd x.val - b).toNat) Nat.lt_wfRel.wf).mono fun x y hxy ↦ ?_
      have hx : b ≤ Multiplicative.toAdd x.val := hb x.property
      have hy : b ≤ Multiplicative.toAdd y.val := hb y.property
      change Multiplicative.toAdd x.val < Multiplicative.toAdd y.val at hxy
      change (Multiplicative.toAdd x.val - b).toNat < (Multiplicative.toAdd y.val - b).toNat
      omega
    exact hwf.isPWO

@[simp, grind =]
theorem toSkewLaurentSeries_coeff (P : TaylorDiffOp R σ) (x : Multiplicative ℤ) :
    P.toSkewLaurentSeries.coeff x = P.coeff (Multiplicative.toAdd x) := rfl

@[simp, grind =]
theorem ofSkewLaurentSeries_coeff (f : SkewLaurentSeries R σ) (n : ℤ) :
    (ofSkewLaurentSeries f).coeff n = f.coeff (Multiplicative.ofAdd n) := rfl

@[simp]
theorem toSkewLaurentSeries_ofSkewLaurentSeries (f : SkewLaurentSeries R σ) :
    (ofSkewLaurentSeries f).toSkewLaurentSeries = f := by
  ext x; rfl

@[simp]
theorem ofSkewLaurentSeries_toSkewLaurentSeries (P : TaylorDiffOp R σ) :
    ofSkewLaurentSeries P.toSkewLaurentSeries = P := by
  ext n; rfl

/-- Injectivity of `TaylorDiffOp.toSkewLaurentSeries`. -/
theorem toSkewLaurentSeries_injective :
    Function.Injective (toSkewLaurentSeries : TaylorDiffOp R σ → SkewLaurentSeries R σ) :=
  Function.LeftInverse.injective ofSkewLaurentSeries_toSkewLaurentSeries

/-- Default inhabitant of `TaylorDiffOp R σ`. -/
instance instInhabited : Inhabited (TaylorDiffOp R σ) := ⟨⟨0, by simp⟩⟩

/-- Associative unital ring structure on `TaylorDiffOp R σ`. -/
noncomputable instance instRing : Ring (TaylorDiffOp R σ) :=
  @Function.Injective.ring (SkewLaurentSeries R σ) (TaylorDiffOp R σ)
    toSkewLaurentSeries toSkewLaurentSeries_injective
    ⟨fun P Q ↦ ofSkewLaurentSeries (P.toSkewLaurentSeries + Q.toSkewLaurentSeries)⟩
    ⟨fun P Q ↦ ofSkewLaurentSeries (P.toSkewLaurentSeries * Q.toSkewLaurentSeries)⟩
    ⟨⟨0, by simp⟩⟩
    ⟨ofSkewLaurentSeries 1⟩
    ⟨fun P ↦ ofSkewLaurentSeries (-P.toSkewLaurentSeries)⟩
    ⟨fun P Q ↦ ofSkewLaurentSeries (P.toSkewLaurentSeries - Q.toSkewLaurentSeries)⟩
    ⟨fun n P ↦ ofSkewLaurentSeries (n • P.toSkewLaurentSeries)⟩
    ⟨fun z P ↦ ofSkewLaurentSeries (z • P.toSkewLaurentSeries)⟩
    ⟨fun P n ↦ ofSkewLaurentSeries (P.toSkewLaurentSeries ^ n)⟩
    ⟨fun n ↦ ofSkewLaurentSeries n⟩
    ⟨fun z ↦ ofSkewLaurentSeries z⟩
    inferInstance
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- Canonical ring isomorphism between `TaylorDiffOp R σ` and `SkewLaurentSeries R σ`. -/
noncomputable def equivSkewLaurentSeries :
    TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ where
  toFun := toSkewLaurentSeries
  invFun := ofSkewLaurentSeries
  left_inv := ofSkewLaurentSeries_toSkewLaurentSeries
  right_inv := toSkewLaurentSeries_ofSkewLaurentSeries
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem equivSkewLaurentSeries_apply (P : TaylorDiffOp R σ) :
    equivSkewLaurentSeries P = P.toSkewLaurentSeries := rfl

@[simp, grind =]
theorem equivSkewLaurentSeries_symm_apply (f : SkewLaurentSeries R σ) :
    equivSkewLaurentSeries.symm f = ofSkewLaurentSeries f := rfl

@[simp, grind =]
theorem coeff_zero (n : ℤ) : (0 : TaylorDiffOp R σ).coeff n = 0 := rfl

@[simp, grind =]
theorem coeff_add (P Q : TaylorDiffOp R σ) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := rfl

@[simp, grind =]
theorem coeff_neg (P : TaylorDiffOp R σ) (n : ℤ) :
    (-P).coeff n = -P.coeff n := rfl

@[simp, grind =]
theorem coeff_sub (P Q : TaylorDiffOp R σ) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := rfl

@[simp, grind =]
theorem coeff_nsmul (k : ℕ) (P : TaylorDiffOp R σ) (n : ℤ) :
    (k • P).coeff n = k • P.coeff n := rfl

@[simp, grind =]
theorem coeff_zsmul (z : ℤ) (P : TaylorDiffOp R σ) (n : ℤ) :
    (z • P).coeff n = z • P.coeff n := rfl

@[simp, grind =]
theorem coeff_one (n : ℤ) :
    (1 : TaylorDiffOp R σ).coeff n = if n = 0 then 1 else 0 := by
  classical
  change (1 : SkewLaurentSeries R σ).coeff (Multiplicative.ofAdd n) = _
  by_cases hn : n = 0
  · subst hn; simp
  · have hm : Multiplicative.ofAdd n ≠ 1 := fun h ↦ hn (ofAdd_eq_one.1 h)
    simp [hn, hm]

/-- Monomial pseudo-difference operator `c • S^k` (`single k c`). -/
@[reducible]
noncomputable def single (k : ℤ) (c : R) : TaylorDiffOp R σ :=
  ofSkewLaurentSeries (SkewPowerSeries.single (Multiplicative.ofAdd k) c)

@[simp, grind =]
theorem coeff_single (k n : ℤ) (c : R) :
    (single k c : TaylorDiffOp R σ).coeff n = if n = k then c else 0 := by
  classical
  by_cases hn : n = k
  · subst hn; simp
  · have hm : Multiplicative.ofAdd n ≠ Multiplicative.ofAdd k :=
      fun h ↦ hn (Multiplicative.ofAdd.injective h)
    simp [hn, hm]

/-- Constant operator `C r = single 0 r`. -/
noncomputable def C : R →+* TaylorDiffOp R σ where
  toFun r := single 0 r
  map_one' := (equivSkewLaurentSeries.symm.toRingHom.comp SkewPowerSeries.C).map_one'
  map_mul' := (equivSkewLaurentSeries.symm.toRingHom.comp SkewPowerSeries.C).map_mul'
  map_zero' := (equivSkewLaurentSeries.symm.toRingHom.comp SkewPowerSeries.C).map_zero'
  map_add' := (equivSkewLaurentSeries.symm.toRingHom.comp SkewPowerSeries.C).map_add'

@[simp, grind =]
theorem coeff_C (r : R) (n : ℤ) :
    (C r : TaylorDiffOp R σ).coeff n = if n = 0 then r else 0 :=
  coeff_single 0 n r

/-- Forward shift operator `S = single 1 1`. -/
@[reducible]
noncomputable def shift : TaylorDiffOp R σ :=
  ofSkewLaurentSeries SkewLaurentSeries.X

/-- Inverse shift operator `S⁻¹ = single (-1) 1`. -/
@[reducible]
noncomputable def shiftInv : TaylorDiffOp R σ :=
  ofSkewLaurentSeries SkewLaurentSeries.XInv

@[simp, grind =]
theorem shift_mul_shiftInv : (shift : TaylorDiffOp R σ) * shiftInv = 1 :=
  equivSkewLaurentSeries.injective SkewLaurentSeries.X_mul_XInv

@[simp, grind =]
theorem shiftInv_mul_shift : (shiftInv : TaylorDiffOp R σ) * shift = 1 :=
  equivSkewLaurentSeries.injective SkewLaurentSeries.XInv_mul_X

/-- Skew commutation rule `S * C r = C (σ r) * S`. -/
theorem shift_mul_C (r : R) :
    (shift : TaylorDiffOp R σ) * C r = C (σ r) * shift :=
  equivSkewLaurentSeries.injective (SkewLaurentSeries.X_mul_C r)

/-- Inverse skew commutation rule `S⁻¹ * C r = C (σ.symm r) * S⁻¹`. -/
theorem shiftInv_mul_C (r : R) :
    (shiftInv : TaylorDiffOp R σ) * C r = C (σ.symm r) * shiftInv := by
  calc
    (shiftInv : TaylorDiffOp R σ) * C r
        = shiftInv * (C (σ (σ.symm r)) * shift) * shiftInv := by
          simp [mul_assoc]
    _ = shiftInv * (shift * C (σ.symm r)) * shiftInv := by
          rw [← shift_mul_C]
    _ = C (σ.symm r) * shiftInv := by
          simp [← mul_assoc]

/-- The bundled unit `S` in `(TaylorDiffOp R σ)ˣ`. -/
noncomputable def shiftUnit : (TaylorDiffOp R σ)ˣ where
  val := shift
  inv := shiftInv
  val_inv := shift_mul_shiftInv
  inv_val := shiftInv_mul_shift

@[simp, grind =]
theorem shiftUnit_zpow_val (k : ℤ) :
    ((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val = single k 1 := by
  apply (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ).injective
  have h1 : (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ)
      (((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val) =
      ((SkewLaurentSeries.XUnit : (SkewLaurentSeries R σ)ˣ) ^ k).val := by
    have hu := map_zpow
      (Units.map (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ).toMonoidHom)
      shiftUnit k
    exact congrArg Units.val hu
  change equivSkewLaurentSeries (((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val) =
    equivSkewLaurentSeries (single k 1)
  rw [h1, SkewLaurentSeries.XUnit_zpow_val]
  rfl

/-- Monomial decomposition `single k c = C c * S^k`. -/
theorem single_eq_C_mul_shiftUnit_zpow (k : ℤ) (c : R) :
    (single k c : TaylorDiffOp R σ) = C c * ((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val := by
  apply (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ).injective
  have hu : (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ)
      (((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val) =
      ((SkewLaurentSeries.XUnit : (SkewLaurentSeries R σ)ˣ) ^ k).val :=
    congrArg Units.val
      (map_zpow
        (Units.map (equivSkewLaurentSeries :
          TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ).toMonoidHom)
        shiftUnit k)
  change equivSkewLaurentSeries (single k c) =
    equivSkewLaurentSeries (C c) *
      (equivSkewLaurentSeries : TaylorDiffOp R σ ≃+* SkewLaurentSeries R σ)
        (((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ k).val)
  rw [hu]
  change SkewPowerSeries.single (Multiplicative.ofAdd k) c =
    SkewPowerSeries.C c * ((SkewLaurentSeries.XUnit : (SkewLaurentSeries R σ)ˣ) ^ k).val
  rw [SkewLaurentSeries.C_mul_XUnit_zpow]

/-- Bounded-below convolution formula: whenever `P.coeff i = 0` for `i < a` and
`Q.coeff j = 0` for `j < b`, `(P * Q).coeff n` is the finite sum over `i ∈ Finset.Icc a (n - b)`
of `P.coeff i * (σ ^ i) (Q.coeff (n - i))`. -/
theorem coeff_mul_eq_sum_Icc (P Q : TaylorDiffOp R σ) {a b : ℤ}
    (hP : ∀ i < a, P.coeff i = 0) (hQ : ∀ j < b, Q.coeff j = 0) (n : ℤ) :
    (P * Q).coeff n =
      ∑ i ∈ Finset.Icc a (n - b), P.coeff i * (σ ^ i) (Q.coeff (n - i)) := by
  have hPU : P.toSkewLaurentSeries.support ⊆ Set.Ici (Multiplicative.ofAdd a) := by
    intro x hx
    change a ≤ Multiplicative.toAdd x
    by_contra hlt
    exact hx (hP _ (lt_of_not_ge hlt))
  have hQV : Q.toSkewLaurentSeries.support ⊆ Set.Ici (Multiplicative.ofAdd b) := by
    intro y hy
    change b ≤ Multiplicative.toAdd y
    by_contra hlt
    exact hy (hQ _ (lt_of_not_ge hlt))
  have hmul_coeff : (P * Q).coeff n =
      (P.toSkewLaurentSeries * Q.toSkewLaurentSeries).coeff (Multiplicative.ofAdd n) := rfl
  rw [hmul_coeff, SkewPowerSeries.coeff_mul_of_subset (isPWO_Ici_multiplicative a)
    (isPWO_Ici_multiplicative b) hPU hQV (Multiplicative.ofAdd n)]
  refine Finset.sum_nbij'
    (fun uv ↦ Multiplicative.toAdd uv.1)
    (fun i ↦ (Multiplicative.ofAdd i, Multiplicative.ofAdd (n - i)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [PaperLib.Finset.mem_mulAntidiagonalStrict] at huv
    rw [Finset.mem_Icc]
    change a ≤ Multiplicative.toAdd u ∧ Multiplicative.toAdd u ≤ n - b
    have ha : a ≤ Multiplicative.toAdd u := huv.1
    have hb : b ≤ Multiplicative.toAdd v := huv.2.1
    change a ≤ Multiplicative.toAdd u at ha
    change b ≤ Multiplicative.toAdd v at hb
    have hmul : Multiplicative.toAdd u + Multiplicative.toAdd v = n := by
      have hm := congrArg Multiplicative.toAdd huv.2.2
      change Multiplicative.toAdd (u * v) = n at hm
      rwa [toAdd_mul] at hm
    omega
  · rintro i hi
    rw [Finset.mem_Icc] at hi
    rw [PaperLib.Finset.mem_mulAntidiagonalStrict]
    refine ⟨?_, ?_, ?_⟩
    · change a ≤ i; omega
    · change b ≤ n - i; omega
    · change Multiplicative.ofAdd i * Multiplicative.ofAdd (n - i) = Multiplicative.ofAdd n
      rw [← ofAdd_add]
      congr 1
      omega
  · rintro ⟨u, v⟩ huv
    rw [PaperLib.Finset.mem_mulAntidiagonalStrict] at huv
    have hmul : Multiplicative.toAdd u + Multiplicative.toAdd v = n := by
      have hm := congrArg Multiplicative.toAdd huv.2.2
      change Multiplicative.toAdd (u * v) = n at hm
      rwa [toAdd_mul] at hm
    have hv : Multiplicative.toAdd v = n - Multiplicative.toAdd u := by omega
    ext
    · simp
    · simp [hv]
  · intro i _; simp
  · rintro ⟨u, v⟩ huv
    rw [PaperLib.Finset.mem_mulAntidiagonalStrict] at huv
    have hmul : Multiplicative.toAdd u + Multiplicative.toAdd v = n := by
      have hm := congrArg Multiplicative.toAdd huv.2.2
      change Multiplicative.toAdd (u * v) = n at hm
      rwa [toAdd_mul] at hm
    have hv : Multiplicative.toAdd v = n - Multiplicative.toAdd u := by omega
    change P.coeff (Multiplicative.toAdd u) *
        (PaperLib.RingEquiv.zpowersEndHom σ u) (Q.coeff (Multiplicative.toAdd v)) =
      P.coeff (Multiplicative.toAdd u) *
        (σ ^ Multiplicative.toAdd u) (Q.coeff (n - Multiplicative.toAdd u))
    rw [hv]
    rfl

end RingStructure

section CommutingAut

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Termwise ring automorphism induced by `τ : R ≃+* R` on `TaylorDiffOp R σ` whenever `τ`
commutes with `σ`. -/
noncomputable def mapRingHom (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) :
    TaylorDiffOp R σ ≃+* TaylorDiffOp R σ where
  toFun P :=
    { coeff n := τ (P.coeff n)
      bddBelow_support' := by
        rcases P.bddBelow_support' with ⟨b, hb⟩
        exact ⟨b, fun n hn ↦ hb fun h0 ↦ hn (by simp [h0])⟩ }
  invFun P :=
    { coeff n := τ.symm (P.coeff n)
      bddBelow_support' := by
        rcases P.bddBelow_support' with ⟨b, hb⟩
        exact ⟨b, fun n hn ↦ hb fun h0 ↦ hn (by simp [h0])⟩ }
  left_inv P := by ext n; simp
  right_inv P := by ext n; simp
  map_mul' P Q := by
    ext n
    rcases P.bddBelow_support' with ⟨a, ha⟩
    rcases Q.bddBelow_support' with ⟨b, hb⟩
    have hP0 : ∀ i < a, P.coeff i = 0 := fun i hi ↦ by
      by_contra hne; exact (not_le_of_gt hi) (ha hne)
    have hQ0 : ∀ j < b, Q.coeff j = 0 := fun j hj ↦ by
      by_contra hne; exact (not_le_of_gt hj) (hb hne)
    have hτP0 : ∀ i < a, τ (P.coeff i) = 0 := fun i hi ↦ by simp [hP0 i hi]
    have hτQ0 : ∀ j < b, τ (Q.coeff j) = 0 := fun j hj ↦ by simp [hQ0 j hj]
    change τ ((P * Q).coeff n) = _
    rw [coeff_mul_eq_sum_Icc P Q hP0 hQ0 n,
      coeff_mul_eq_sum_Icc _ _ hτP0 hτQ0 n, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_mul, zpow_ringEquiv_comm σ τ hcomm]
  map_add' P Q := by ext n; simp

@[simp, grind =]
theorem coeff_mapRingHom (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (P : TaylorDiffOp R σ) (n : ℤ) :
    (mapRingHom τ hcomm P).coeff n = τ (P.coeff n) := rfl

@[simp, grind =]
theorem mapRingHom_C (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) (r : R) :
    mapRingHom τ hcomm (C r) = C (τ r) := by
  ext n
  classical
  by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =]
theorem mapRingHom_shift (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) :
    mapRingHom τ hcomm (shift : TaylorDiffOp R σ) = shift := by
  ext n
  change τ ((single 1 (1 : R) : TaylorDiffOp R σ).coeff n) =
    (single 1 (1 : R) : TaylorDiffOp R σ).coeff n
  classical
  by_cases hn : n = 1 <;> simp [hn]

end CommutingAut

section FirstOrderTaylorInverse

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Recursive sequence of non-negative Taylor inverse coefficients `Z_k` of `X + Y S` when
`X ∈ Rˣ`: `Z_0 = X⁻¹` and `Z_{k+1} = - X⁻¹ * Y * σ(Z_k)`. -/
def firstOrderInvCoeff (σ : R ≃+* R) (X : Rˣ) (Y : R) : ℕ → R
  | 0 => X.inv
  | k + 1 => -(X.inv * Y * σ (firstOrderInvCoeff σ X Y k))

/-- Exact formal Taylor inverse $\mathcal{P}_T^{-1} = \sum_{k=0}^\infty Z_k \mathcal{S}^k$ of
$\mathcal{P} = C(X) + C(Y)\mathcal{S}$ when $X \in R^\times$. -/
def firstOrderInv (σ : R ≃+* R) (X : Rˣ) (Y : R) : TaylorDiffOp R σ where
  coeff n := match n with
    | Int.ofNat k => firstOrderInvCoeff σ X Y k
    | Int.negSucc _ => 0
  bddBelow_support' := ⟨0, fun n hn ↦ by
    cases n with
    | ofNat k => exact Int.natCast_nonneg k
    | negSucc _ => exact False.elim (hn rfl)⟩

@[simp, grind =]
theorem coeff_firstOrderInv_ofNat (X : Rˣ) (Y : R) (k : ℕ) :
    (firstOrderInv σ X Y).coeff k = firstOrderInvCoeff σ X Y k := rfl

@[simp, grind =]
theorem coeff_firstOrderInv_neg_of_lt {X : Rˣ} {Y : R} {n : ℤ} (hn : n < 0) :
    (firstOrderInv σ X Y).coeff n = 0 := by
  cases n with
  | ofNat k =>
    have h0 : (0 : ℤ) ≤ Int.ofNat k := Int.natCast_nonneg k
    omega
  | negSucc _ => rfl

@[simp, grind =]
theorem coeff_firstOrderInv_zero (X : Rˣ) (Y : R) :
    (firstOrderInv σ X Y).coeff 0 = X.inv := rfl

@[simp, grind =]
theorem coeff_firstOrderInv_one (X : Rˣ) (Y : R) :
    (firstOrderInv σ X Y).coeff 1 = -(X.inv * Y * σ X.inv) := rfl

private lemma coeff_shift_mul_C (y : R) (j : ℤ) :
    (C y * (shift : TaylorDiffOp R σ)).coeff j = if j = 1 then y else 0 := by
  have h1 : C y * (shift : TaylorDiffOp R σ) = single 1 y := by
    have hs : (shift : TaylorDiffOp R σ) = ((shiftUnit : (TaylorDiffOp R σ)ˣ) ^ (1 : ℤ)).val := by
      rw [shiftUnit_zpow_val]
      rfl
    rw [hs, ← single_eq_C_mul_shiftUnit_zpow]
  rw [h1, coeff_single]

private lemma coeff_firstOrder_operator (x y : R) (j : ℤ) :
    (C x + C y * (shift : TaylorDiffOp R σ)).coeff j =
      if j = 0 then x else if j = 1 then y else 0 := by
  rw [coeff_add, coeff_C, coeff_shift_mul_C]
  classical
  by_cases h0 : j = 0
  · subst h0; simp
  · by_cases h1 : j = 1
    · subst h1; simp
    · simp [h0, h1]

private lemma coeff_firstOrder_operator_eq_zero_of_lt {x y : R} {j : ℤ} (hj : j < 0) :
    (C x + C y * (shift : TaylorDiffOp R σ)).coeff j = 0 := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  rw [coeff_firstOrder_operator, ite_eq_right_iff.2 fun h ↦ absurd h h0,
    ite_eq_right_iff.2 fun h ↦ absurd h h1]

/-- Right inverse identity `(C X + C Y * S) * firstOrderInv σ X Y = 1` in `TaylorDiffOp R σ`. -/
theorem mul_firstOrderInv (X : Rˣ) (Y : R) :
    (C X.val + C Y * shift) * (firstOrderInv σ X Y) = 1 := by
  ext n
  have hP0 : ∀ i < (0 : ℤ),
      (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff i = 0 :=
    fun _ hi ↦ coeff_firstOrder_operator_eq_zero_of_lt hi
  have hQ0 : ∀ j < (0 : ℤ), (firstOrderInv σ X Y).coeff j = 0 :=
    fun _ hj ↦ coeff_firstOrderInv_neg_of_lt hj
  rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 n, coeff_one]
  cases n with
  | negSucc m =>
    have hempty : Finset.Icc (0 : ℤ) (Int.negSucc m - 0) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    have hne : (Int.negSucc m : ℤ) ≠ 0 := by omega
    rw [hempty, Finset.sum_empty, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  | ofNat k =>
    cases k with
    | zero =>
      rw [show (Int.ofNat 0 : ℤ) - 0 = 0 from rfl, Finset.Icc_self, Finset.sum_singleton,
        show (Int.ofNat 0 : ℤ) - 0 = 0 from rfl, coeff_firstOrder_operator]
      simp
    | succ k =>
      simp only [Int.ofNat_eq_natCast]
      have hsub0 : ((k + 1 : ℕ) : ℤ) - 0 = ((k + 1 : ℕ) : ℤ) := by omega
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hIcc : Finset.Icc (0 : ℤ) (((k + 1 : ℕ) : ℤ) - 0) =
          insert (1 : ℤ) (insert (0 : ℤ) (Finset.Icc (2 : ℤ) ((k + 1 : ℕ) : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1_not_mem : (1 : ℤ) ∉ insert (0 : ℤ) (Finset.Icc (2 : ℤ) ((k + 1 : ℕ) : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0_not_mem : (0 : ℤ) ∉ Finset.Icc (2 : ℤ) ((k + 1 : ℕ) : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      have hrest : ∑ x ∈ Finset.Icc (2 : ℤ) ((k + 1 : ℕ) : ℤ),
          (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff x *
            (σ ^ x) ((firstOrderInv σ X Y).coeff (((k + 1 : ℕ) : ℤ) - x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        rw [coeff_firstOrder_operator, ite_eq_right_iff.2 fun h ↦ by omega,
          ite_eq_right_iff.2 fun h ↦ by omega, zero_mul]
      have hc0 : (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff 0 = X.val := by
        rw [coeff_firstOrder_operator]; simp
      have hc1 : (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff 1 = Y := by
        rw [coeff_firstOrder_operator]; simp
      have hq1 : (firstOrderInv σ X Y).coeff (((k + 1 : ℕ) : ℤ) - 1) =
          firstOrderInvCoeff σ X Y k := by
        have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
        rw [hk, coeff_firstOrderInv_ofNat]
      have hq0 : (firstOrderInv σ X Y).coeff (((k + 1 : ℕ) : ℤ) - 0) =
          firstOrderInvCoeff σ X Y (k + 1) := by
        rw [hsub0, coeff_firstOrderInv_ofNat]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, hIcc,
        Finset.sum_insert h1_not_mem, Finset.sum_insert h0_not_mem, hrest, add_zero,
        hc0, hc1, hq1, hq0]
      simp only [zpow_zero, zpow_one]
      change Y * σ (firstOrderInvCoeff σ X Y k) +
          X.val * -(X.inv * Y * σ (firstOrderInvCoeff σ X Y k)) = 0
      rw [mul_neg, ← mul_assoc X.val, ← mul_assoc X.val, X.val_inv, one_mul, add_neg_cancel]

private lemma firstOrderInvCoeff_succ_right (σ : R ≃+* R) (X : Rˣ) (Y : R) :
    ∀ k : ℕ, firstOrderInvCoeff σ X Y (k + 1) =
      -(firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) (Y * σ X.inv))
  | 0 => by
    simp [firstOrderInvCoeff, mul_assoc]
  | k + 1 => by
    have hs : σ ((σ ^ (k : ℤ)) Y) * σ ((σ ^ (k : ℤ)) (σ X.inv)) =
        (σ ^ ((k + 1 : ℕ) : ℤ)) Y * (σ ^ ((k + 1 : ℕ) : ℤ)) (σ X.inv) := by
      have hz : ((k + 1 : ℕ) : ℤ) = (1 : ℤ) + (k : ℤ) := by omega
      rw [hz, zpow_add, zpow_one]
      rfl
    have h1 : firstOrderInvCoeff σ X Y (k + 2) =
        -(X.inv * Y * σ (firstOrderInvCoeff σ X Y (k + 1))) := rfl
    have h2 : firstOrderInvCoeff σ X Y (k + 1) =
        -(X.inv * Y * σ (firstOrderInvCoeff σ X Y k)) := rfl
    have ih := firstOrderInvCoeff_succ_right σ X Y k
    calc
      firstOrderInvCoeff σ X Y (k + 2)
          = -(X.inv * Y * σ (firstOrderInvCoeff σ X Y (k + 1))) := h1
      _ = -(X.inv * Y * σ (-(firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) (Y * σ X.inv)))) := by
          rw [ih]
      _ = -(-(X.inv * Y * σ (firstOrderInvCoeff σ X Y k)) *
            (σ ^ ((k + 1 : ℕ) : ℤ)) (Y * σ X.inv)) := by
          simp only [map_neg, map_mul, hs, mul_neg, neg_mul, mul_assoc]
      _ = -(firstOrderInvCoeff σ X Y (k + 1) * (σ ^ ((k + 1 : ℕ) : ℤ)) (Y * σ X.inv)) := by
          rw [← h2]

/-- Left inverse identity `firstOrderInv σ X Y * (C X + C Y * S) = 1` in `TaylorDiffOp R σ`. -/
theorem firstOrderInv_mul (X : Rˣ) (Y : R) :
    (firstOrderInv σ X Y) * (C X.val + C Y * shift) = 1 := by
  ext n
  have hP0 : ∀ i < (0 : ℤ), (firstOrderInv σ X Y).coeff i = 0 :=
    fun _ hi ↦ coeff_firstOrderInv_neg_of_lt hi
  have hQ0 : ∀ j < (0 : ℤ),
      (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff j = 0 :=
    fun _ hj ↦ coeff_firstOrder_operator_eq_zero_of_lt hj
  rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 n, coeff_one]
  cases n with
  | negSucc m =>
    have hempty : Finset.Icc (0 : ℤ) (Int.negSucc m - 0) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    have hne : (Int.negSucc m : ℤ) ≠ 0 := by omega
    rw [hempty, Finset.sum_empty, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  | ofNat k =>
    cases k with
    | zero =>
      rw [show (Int.ofNat 0 : ℤ) - 0 = 0 from rfl, Finset.Icc_self, Finset.sum_singleton,
        show (Int.ofNat 0 : ℤ) - 0 = 0 from rfl, coeff_firstOrder_operator]
      simp
    | succ k =>
      simp only [Int.ofNat_eq_natCast]
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsub0 : ((k + 1 : ℕ) : ℤ) - 0 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, hsub0]
      have hIcc : Finset.Icc (0 : ℤ) ((k + 1 : ℕ) : ℤ) =
          insert ((k + 1 : ℕ) : ℤ) (insert (k : ℤ) (Finset.Icc 0 ((k : ℤ) - 1))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hk1_not_mem : ((k + 1 : ℕ) : ℤ) ∉
          insert (k : ℤ) (Finset.Icc 0 ((k : ℤ) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hk_not_mem : (k : ℤ) ∉ Finset.Icc 0 ((k : ℤ) - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hk1_not_mem, Finset.sum_insert hk_not_mem]
      have hrest : ∑ x ∈ Finset.Icc 0 ((k : ℤ) - 1),
          (firstOrderInv σ X Y).coeff x *
            (σ ^ x) ((C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff
              (((k + 1 : ℕ) : ℤ) - x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        rw [coeff_firstOrder_operator, ite_eq_right_iff.2 fun h ↦ by omega,
          ite_eq_right_iff.2 fun h ↦ by omega, map_zero, mul_zero]
      rw [hrest, add_zero]
      have hdif0 : ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = 0 := by omega
      have hdif1 : ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by omega
      rw [hdif0, hdif1]
      have hc0 : (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff 0 = X.val := by
        rw [coeff_firstOrder_operator]; simp
      have hc1 : (C X.val + C Y * (shift : TaylorDiffOp R σ)).coeff 1 = Y := by
        rw [coeff_firstOrder_operator]; simp
      rw [hc0, hc1, coeff_firstOrderInv_ofNat, coeff_firstOrderInv_ofNat,
        firstOrderInvCoeff_succ_right]
      have hzpow : (σ ^ ((k + 1 : ℕ) : ℤ)) X.val =
          (σ ^ (k : ℤ)) (σ X.val) := by
        have hz : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [hz, zpow_add, zpow_one]
        rfl
      rw [hzpow]
      calc
        -(firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) (Y * σ X.inv)) *
              (σ ^ (k : ℤ)) (σ X.val) +
            firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) Y
            = -(firstOrderInvCoeff σ X Y k * ((σ ^ (k : ℤ)) (Y * σ X.inv) *
                (σ ^ (k : ℤ)) (σ X.val))) +
              firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) Y := by
              rw [neg_mul, mul_assoc]
        _ = -(firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) (Y * σ X.inv * σ X.val)) +
              firstOrderInvCoeff σ X Y k * (σ ^ (k : ℤ)) Y := by
              rw [← map_mul]
        _ = 0 := by
              have hinv : X.inv * X.val = 1 := X.inv_val
              rw [mul_assoc Y, ← map_mul, hinv, map_one, mul_one, neg_add_cancel]

/-- Two-sided bundled unit `(C X + C Y * S) ∈ (TaylorDiffOp R σ)ˣ` whenever `X ∈ Rˣ`. -/
noncomputable def firstOrderUnit (σ : R ≃+* R) (X : Rˣ) (Y : R) : (TaylorDiffOp R σ)ˣ where
  val := C X.val + C Y * shift
  inv := firstOrderInv σ X Y
  val_inv := mul_firstOrderInv X Y
  inv_val := firstOrderInv_mul X Y

@[simp]
theorem firstOrderUnit_val (σ : R ≃+* R) (X : Rˣ) (Y : R) :
    (firstOrderUnit σ X Y).val = C X.val + C Y * shift := rfl

@[simp]
theorem firstOrderUnit_inv (σ : R ≃+* R) (X : Rˣ) (Y : R) :
    ((firstOrderUnit σ X Y)⁻¹).val = firstOrderInv σ X Y := rfl

/-- Low-order expansion of `(C X + C Y * S)⁻¹ * (C U + C V * S)` in `TaylorDiffOp R σ` when
`X ∈ Rˣ`: its Taylor order is `≥ 0`, its constant term is `X⁻¹ * U`, and its `S¹` coefficient is
`X⁻¹ * (V - Y * σ(X⁻¹ * U))`. -/
theorem firstOrderInv_mul_linear_coeffs (X : Rˣ) (Y U V : R) :
    (∀ n < (0 : ℤ),
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff n = 0) ∧
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff 0 = X.inv * U ∧
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff 1 =
        X.inv * (V - Y * σ (X.inv * U)) := by
  have hP0 : ∀ i < (0 : ℤ), (firstOrderInv σ X Y).coeff i = 0 :=
    fun _ hi ↦ coeff_firstOrderInv_neg_of_lt hi
  have hQ0 : ∀ j < (0 : ℤ), (C U + C V * (shift : TaylorDiffOp R σ)).coeff j = 0 :=
    fun _ hj ↦ coeff_firstOrder_operator_eq_zero_of_lt hj
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 n]
    have hempty : Finset.Icc (0 : ℤ) (n - 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 0, show (0 : ℤ) - 0 = 0 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (0 : ℤ) - 0 = 0 from rfl,
      coeff_firstOrderInv_zero, coeff_firstOrder_operator]
    simp
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 1]
    have hI : Finset.Icc (0 : ℤ) ((1 : ℤ) - 0) = {0, 1} := by ext z; simp; omega
    have h10 : (1 : ℤ) - 0 = 1 := by omega
    have h11 : (1 : ℤ) - 1 = 0 := by omega
    rw [hI, Finset.sum_pair (by omega), h10, h11, coeff_firstOrderInv_zero,
      coeff_firstOrderInv_one, coeff_firstOrder_operator, coeff_firstOrder_operator]
    simp only [zpow_zero, zpow_one, one_ne_zero, ↓reduceIte]
    change X.inv * V + -(X.inv * Y * σ X.inv) * σ U = X.inv * (V - Y * σ (X.inv * U))
    rw [map_mul, mul_sub]
    simp only [neg_mul, mul_assoc, sub_eq_add_neg]

/-- Singular local two-term left inverse identity in `TaylorDiffOp R σ`: if
`H * σ⁻¹(X) = 0`, `H * σ⁻¹(Y) + Z * X = 1`, and `Z * Y = 0`, then
`(C H * S⁻¹ + C Z) * (C X + C Y * S) = 1`. -/
theorem localTwoTermInv_mul (H Z X Y : R)
    (h1 : H * σ.symm X = 0) (h2 : H * σ.symm Y + Z * X = 1) (h3 : Z * Y = 0) :
    (C H * (shiftInv : TaylorDiffOp R σ) + C Z) * (C X + C Y * shift) = 1 := by
  have h1' : (C H * (shiftInv : TaylorDiffOp R σ)) * C X = C (H * σ.symm X) * shiftInv := by
    rw [mul_assoc, shiftInv_mul_C X, ← mul_assoc, ← map_mul]
  have h2' : (C H * (shiftInv : TaylorDiffOp R σ)) * (C Y * shift) = C (H * σ.symm Y) := by
    rw [mul_assoc, ← mul_assoc shiftInv (C Y) shift, shiftInv_mul_C Y,
      mul_assoc (C (σ.symm Y)) shiftInv shift, shiftInv_mul_shift, mul_one, ← map_mul]
  have h3' : (C Z : TaylorDiffOp R σ) * C X = C (Z * X) := (map_mul C Z X).symm
  have h4' : (C Z : TaylorDiffOp R σ) * (C Y * shift) = C (Z * Y) * shift := by
    rw [← mul_assoc, ← map_mul]
  calc
    (C H * (shiftInv : TaylorDiffOp R σ) + C Z) * (C X + C Y * shift)
        = (C H * shiftInv) * C X + (C H * shiftInv) * (C Y * shift) +
            (C Z * C X + C Z * (C Y * shift)) := by
          simp only [add_mul, mul_add]; abel
    _ = C (H * σ.symm X) * shiftInv + C (H * σ.symm Y) + (C (Z * X) + C (Z * Y) * shift) := by
          rw [h1', h2', h3', h4']
    _ = C (H * σ.symm X) * shiftInv + C (H * σ.symm Y + Z * X) + C (Z * Y) * shift := by
          rw [map_add]
          abel
    _ = 1 := by
          rw [h1, h2, h3, RingHom.map_zero, RingHom.map_one]
          simp

end FirstOrderTaylorInverse

end TaylorDiffOp

/-! ### Formal Laurent pseudo-difference operators -/

/-- Formal Laurent pseudo-difference operators $\sum_{n \le n_1} c_n \mathcal{S}^n$ over an
associative unital ring $R$ with automorphism $\sigma : R \simeq+* R$, indexed by $n \in \mathbb{Z}$
with support bounded above. -/
@[ext]
structure LaurentDiffOp (R : Type*) [Ring R] (σ : R ≃+* R) where
  /-- The coefficient of $\mathcal{S}^n$ in a formal Laurent pseudo-difference operator. -/
  coeff : ℤ → R
  /-- The support `{n : ℤ | coeff n ≠ 0}` is bounded above in `ℤ`. -/
  bddAbove_support' : BddAbove (Function.support coeff)

namespace LaurentDiffOp

section RingStructure

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Canonical conversion from `TaylorDiffOp R σ.symm` to `LaurentDiffOp R σ` reversing shift
degrees `n ↦ -n`. -/
def ofTaylor (P : TaylorDiffOp R σ.symm) : LaurentDiffOp R σ where
  coeff n := P.coeff (-n)
  bddAbove_support' := by
    rcases P.bddBelow_support' with ⟨b, hb⟩
    refine ⟨-b, fun n hn ↦ ?_⟩
    have hle : b ≤ -n := hb hn
    omega

/-- Canonical conversion from `LaurentDiffOp R σ` to `TaylorDiffOp R σ.symm` reversing shift
degrees `n ↦ -n`. -/
def toTaylor (P : LaurentDiffOp R σ) : TaylorDiffOp R σ.symm where
  coeff n := P.coeff (-n)
  bddBelow_support' := by
    rcases P.bddAbove_support' with ⟨b, hb⟩
    refine ⟨-b, fun n hn ↦ ?_⟩
    have hle : -n ≤ b := hb hn
    omega

@[simp, grind =]
theorem toTaylor_coeff (P : LaurentDiffOp R σ) (n : ℤ) :
    P.toTaylor.coeff n = P.coeff (-n) := rfl

@[simp, grind =]
theorem ofTaylor_coeff (P : TaylorDiffOp R σ.symm) (n : ℤ) :
    (ofTaylor P).coeff n = P.coeff (-n) := rfl

@[simp]
theorem toTaylor_ofTaylor (P : TaylorDiffOp R σ.symm) :
    (ofTaylor P).toTaylor = P := by
  ext n; simp

@[simp]
theorem ofTaylor_toTaylor (P : LaurentDiffOp R σ) :
    ofTaylor P.toTaylor = P := by
  ext n; simp

/-- Injectivity of `LaurentDiffOp.toTaylor`. -/
theorem toTaylor_injective :
    Function.Injective (toTaylor : LaurentDiffOp R σ → TaylorDiffOp R σ.symm) :=
  Function.LeftInverse.injective ofTaylor_toTaylor

/-- Default inhabitant of `LaurentDiffOp R σ`. -/
instance instInhabited : Inhabited (LaurentDiffOp R σ) := ⟨⟨0, by simp⟩⟩

/-- Associative unital ring structure on `LaurentDiffOp R σ`. -/
noncomputable instance instRing : Ring (LaurentDiffOp R σ) :=
  @Function.Injective.ring (TaylorDiffOp R σ.symm) (LaurentDiffOp R σ)
    toTaylor toTaylor_injective
    ⟨fun P Q ↦ ofTaylor (P.toTaylor + Q.toTaylor)⟩
    ⟨fun P Q ↦ ofTaylor (P.toTaylor * Q.toTaylor)⟩
    ⟨ofTaylor 0⟩
    ⟨ofTaylor 1⟩
    ⟨fun P ↦ ofTaylor (-P.toTaylor)⟩
    ⟨fun P Q ↦ ofTaylor (P.toTaylor - Q.toTaylor)⟩
    ⟨fun n P ↦ ofTaylor (n • P.toTaylor)⟩
    ⟨fun z P ↦ ofTaylor (z • P.toTaylor)⟩
    ⟨fun P n ↦ ofTaylor (P.toTaylor ^ n)⟩
    ⟨fun n ↦ ofTaylor n⟩
    ⟨fun z ↦ ofTaylor z⟩
    inferInstance
    (toTaylor_ofTaylor 0) (toTaylor_ofTaylor 1)
    (fun _ _ ↦ toTaylor_ofTaylor _) (fun _ _ ↦ toTaylor_ofTaylor _)
    (fun _ ↦ toTaylor_ofTaylor _) (fun _ _ ↦ toTaylor_ofTaylor _)
    (fun _ _ ↦ toTaylor_ofTaylor _) (fun _ _ ↦ toTaylor_ofTaylor _)
    (fun _ _ ↦ toTaylor_ofTaylor _) (fun _ ↦ toTaylor_ofTaylor _) fun _ ↦ toTaylor_ofTaylor _

/-- Canonical degree-reversing ring isomorphism `LaurentDiffOp R σ ≃+* TaylorDiffOp R σ.symm`. -/
noncomputable def equivTaylor :
    LaurentDiffOp R σ ≃+* TaylorDiffOp R σ.symm where
  toFun := toTaylor
  invFun := ofTaylor
  left_inv := ofTaylor_toTaylor
  right_inv := toTaylor_ofTaylor
  map_mul' _ _ := toTaylor_ofTaylor _
  map_add' _ _ := toTaylor_ofTaylor _

@[simp, grind =]
theorem equivTaylor_apply (P : LaurentDiffOp R σ) :
    equivTaylor P = P.toTaylor := rfl

@[simp, grind =]
theorem equivTaylor_symm_apply (P : TaylorDiffOp R σ.symm) :
    equivTaylor.symm P = ofTaylor P := rfl

@[simp]
theorem toTaylor_zero : (0 : LaurentDiffOp R σ).toTaylor = 0 :=
  toTaylor_ofTaylor 0

@[simp]
theorem toTaylor_one : (1 : LaurentDiffOp R σ).toTaylor = 1 :=
  toTaylor_ofTaylor 1

@[simp]
theorem toTaylor_add (P Q : LaurentDiffOp R σ) :
    (P + Q).toTaylor = P.toTaylor + Q.toTaylor :=
  toTaylor_ofTaylor _

@[simp]
theorem toTaylor_mul (P Q : LaurentDiffOp R σ) :
    (P * Q).toTaylor = P.toTaylor * Q.toTaylor :=
  toTaylor_ofTaylor _

@[simp]
theorem toTaylor_neg (P : LaurentDiffOp R σ) :
    (-P).toTaylor = -P.toTaylor :=
  toTaylor_ofTaylor _

@[simp]
theorem toTaylor_sub (P Q : LaurentDiffOp R σ) :
    (P - Q).toTaylor = P.toTaylor - Q.toTaylor :=
  toTaylor_ofTaylor _

theorem toTaylor_nsmul (k : ℕ) (P : LaurentDiffOp R σ) :
    (k • P).toTaylor = k • P.toTaylor :=
  toTaylor_ofTaylor _

theorem toTaylor_zsmul (z : ℤ) (P : LaurentDiffOp R σ) :
    (z • P).toTaylor = z • P.toTaylor :=
  toTaylor_ofTaylor _

@[simp, grind =]
theorem coeff_zero (n : ℤ) : (0 : LaurentDiffOp R σ).coeff n = 0 := by
  change (ofTaylor 0 : LaurentDiffOp R σ).coeff n = 0
  rw [ofTaylor_coeff, TaylorDiffOp.coeff_zero]

@[simp, grind =]
theorem coeff_add (P Q : LaurentDiffOp R σ) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := by
  rw [← neg_neg n, ← toTaylor_coeff (P + Q), toTaylor_add, TaylorDiffOp.coeff_add,
    toTaylor_coeff, toTaylor_coeff, neg_neg]

@[simp, grind =]
theorem coeff_neg (P : LaurentDiffOp R σ) (n : ℤ) :
    (-P).coeff n = -P.coeff n := by
  rw [← neg_neg n, ← toTaylor_coeff (-P), toTaylor_neg, TaylorDiffOp.coeff_neg,
    toTaylor_coeff, neg_neg]

@[simp, grind =]
theorem coeff_sub (P Q : LaurentDiffOp R σ) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := by
  rw [← neg_neg n, ← toTaylor_coeff (P - Q), toTaylor_sub, TaylorDiffOp.coeff_sub,
    toTaylor_coeff, toTaylor_coeff, neg_neg]

theorem coeff_nsmul (k : ℕ) (P : LaurentDiffOp R σ) (n : ℤ) :
    (k • P).coeff n = k • P.coeff n := by
  rw [← neg_neg n, ← toTaylor_coeff (k • P), toTaylor_nsmul, TaylorDiffOp.coeff_nsmul,
    toTaylor_coeff, neg_neg]

theorem coeff_zsmul (z : ℤ) (P : LaurentDiffOp R σ) (n : ℤ) :
    (z • P).coeff n = z • P.coeff n := by
  rw [← neg_neg n, ← toTaylor_coeff (z • P), toTaylor_zsmul, TaylorDiffOp.coeff_zsmul,
    toTaylor_coeff, neg_neg]

@[simp, grind =]
theorem coeff_one (n : ℤ) :
    (1 : LaurentDiffOp R σ).coeff n = if n = 0 then 1 else 0 := by
  rw [← neg_neg n, ← toTaylor_coeff (1 : LaurentDiffOp R σ), toTaylor_one,
    TaylorDiffOp.coeff_one]
  simp

/-- Monomial pseudo-difference operator `c • S^k` (`single k c`). -/
noncomputable def single (k : ℤ) (c : R) : LaurentDiffOp R σ :=
  ofTaylor (TaylorDiffOp.single (-k) c)

@[simp, grind =]
theorem coeff_single (k n : ℤ) (c : R) :
    (single k c : LaurentDiffOp R σ).coeff n = if n = k then c else 0 := by
  change (TaylorDiffOp.single (-k) c : TaylorDiffOp R σ.symm).coeff (-n) = _
  rw [TaylorDiffOp.coeff_single]
  simp [neg_eq_iff_eq_neg]

/-- Constant operator `C r = single 0 r`. -/
noncomputable def C : R →+* LaurentDiffOp R σ :=
  equivTaylor.symm.toRingHom.comp TaylorDiffOp.C

@[simp, grind =]
theorem coeff_C (r : R) (n : ℤ) :
    (C r : LaurentDiffOp R σ).coeff n = if n = 0 then r else 0 := by
  change (ofTaylor (TaylorDiffOp.C r : TaylorDiffOp R σ.symm)).coeff n = _
  rw [ofTaylor_coeff, TaylorDiffOp.coeff_C]
  simp

/-- Forward shift operator `S = single 1 1`. -/
noncomputable def shift : LaurentDiffOp R σ :=
  ofTaylor TaylorDiffOp.shiftInv

/-- Inverse shift operator `S⁻¹ = single (-1) 1`. -/
noncomputable def shiftInv : LaurentDiffOp R σ :=
  ofTaylor TaylorDiffOp.shift

@[simp, grind =]
theorem coeff_shift (n : ℤ) :
    (shift : LaurentDiffOp R σ).coeff n = if n = 1 then 1 else 0 := by
  change (ofTaylor (TaylorDiffOp.shiftInv : TaylorDiffOp R σ.symm)).coeff n = _
  rw [ofTaylor_coeff]
  change (TaylorDiffOp.single (-1) 1 : TaylorDiffOp R σ.symm).coeff (-n) = _
  rw [TaylorDiffOp.coeff_single]
  simp [neg_eq_iff_eq_neg]

@[simp, grind =]
theorem coeff_shiftInv (n : ℤ) :
    (shiftInv : LaurentDiffOp R σ).coeff n = if n = -1 then 1 else 0 := by
  change (ofTaylor (TaylorDiffOp.shift : TaylorDiffOp R σ.symm)).coeff n = _
  rw [ofTaylor_coeff]
  change (TaylorDiffOp.single 1 1 : TaylorDiffOp R σ.symm).coeff (-n) = _
  rw [TaylorDiffOp.coeff_single]
  simp [neg_eq_iff_eq_neg]

@[simp, grind =]
theorem shift_mul_shiftInv : (shift : LaurentDiffOp R σ) * shiftInv = 1 := by
  apply (equivTaylor : LaurentDiffOp R σ ≃+* TaylorDiffOp R σ.symm).injective
  have h1 : (shift : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shiftInv := toTaylor_ofTaylor _
  have h2 : (shiftInv : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shift := toTaylor_ofTaylor _
  rw [equivTaylor_apply, equivTaylor_apply, toTaylor_mul, toTaylor_one, h1, h2]
  exact TaylorDiffOp.shiftInv_mul_shift (R := R) (σ := σ.symm)

@[simp, grind =]
theorem shiftInv_mul_shift : (shiftInv : LaurentDiffOp R σ) * shift = 1 := by
  apply (equivTaylor : LaurentDiffOp R σ ≃+* TaylorDiffOp R σ.symm).injective
  have h1 : (shiftInv : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shift := toTaylor_ofTaylor _
  have h2 : (shift : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shiftInv := toTaylor_ofTaylor _
  rw [equivTaylor_apply, equivTaylor_apply, toTaylor_mul, toTaylor_one, h1, h2]
  exact TaylorDiffOp.shift_mul_shiftInv (R := R) (σ := σ.symm)

/-- Skew commutation rule `S * C r = C (σ r) * S`. -/
theorem shift_mul_C (r : R) :
    (shift : LaurentDiffOp R σ) * C r = C (σ r) * shift :=
  toTaylor_injective (R := R) (σ := σ) (by
    have h1 : (shift : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shiftInv := toTaylor_ofTaylor _
    have h2 : (C r : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C r := toTaylor_ofTaylor _
    have h3 : (C (σ r) : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C (σ r) := toTaylor_ofTaylor _
    rw [toTaylor_mul, toTaylor_mul, h1, h2, h3]
    exact TaylorDiffOp.shiftInv_mul_C r)

/-- Inverse skew commutation rule `S⁻¹ * C r = C (σ.symm r) * S⁻¹`. -/
theorem shiftInv_mul_C (r : R) :
    (shiftInv : LaurentDiffOp R σ) * C r = C (σ.symm r) * shiftInv :=
  toTaylor_injective (R := R) (σ := σ) (by
    have h1 : (shiftInv : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shift := toTaylor_ofTaylor _
    have h2 : (C r : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C r := toTaylor_ofTaylor _
    have h3 : (C (σ.symm r) : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C (σ.symm r) :=
      toTaylor_ofTaylor _
    rw [toTaylor_mul, toTaylor_mul, h1, h2, h3]
    exact TaylorDiffOp.shift_mul_C r)

/-- Bounded-above convolution formula: whenever `P.coeff i = 0` for `a < i` and
`Q.coeff j = 0` for `b < j`, `(P * Q).coeff n` is the finite sum over `i ∈ Finset.Icc (n - b) a`
of `P.coeff i * (σ ^ i) (Q.coeff (n - i))`. -/
theorem coeff_mul_eq_sum_Icc (P Q : LaurentDiffOp R σ) {a b : ℤ}
    (hP : ∀ i > a, P.coeff i = 0) (hQ : ∀ j > b, Q.coeff j = 0) (n : ℤ) :
    (P * Q).coeff n =
      ∑ i ∈ Finset.Icc (n - b) a, P.coeff i * (σ ^ i) (Q.coeff (n - i)) := by
  have hPT : ∀ u < -a, P.toTaylor.coeff u = 0 := fun u hu ↦ hP (-u) (by omega)
  have hQT : ∀ v < -b, Q.toTaylor.coeff v = 0 := fun v hv ↦ hQ (-v) (by omega)
  have hmul : (P * Q).coeff n = (P.toTaylor * Q.toTaylor).coeff (-n) := by
    rw [← toTaylor_mul, toTaylor_coeff, neg_neg]
  rw [hmul, TaylorDiffOp.coeff_mul_eq_sum_Icc P.toTaylor Q.toTaylor hPT hQT (-n)]
  refine Finset.sum_nbij' (fun u ↦ -u) (fun i ↦ -i)
    (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun u _ ↦ ?_
  have hsub : -n - u = -(n - -u) := by omega
  have hneg : -(-(n - -u)) = n - -u := neg_neg _
  have hz : (σ.symm ^ u) = (σ ^ (-u)) := by
    have hi : σ.symm = σ⁻¹ := rfl
    rw [hi, inv_zpow]
    exact (zpow_neg σ u).symm
  rw [toTaylor_coeff, toTaylor_coeff, hsub, hneg, hz]

end RingStructure

section CommutingAut

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Termwise ring automorphism induced by `τ : R ≃+* R` on `LaurentDiffOp R σ` whenever `τ`
commutes with `σ`. -/
noncomputable def mapRingHom (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) :
    LaurentDiffOp R σ ≃+* LaurentDiffOp R σ :=
  have hcomm' : ∀ r : R, τ (σ.symm r) = σ.symm (τ r) := by
    intro r
    apply σ.injective
    rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  equivTaylor.trans ((TaylorDiffOp.mapRingHom τ hcomm').trans equivTaylor.symm)

@[simp, grind =]
theorem coeff_mapRingHom (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (P : LaurentDiffOp R σ) (n : ℤ) :
    (mapRingHom τ hcomm P).coeff n = τ (P.coeff n) := by
  have hcomm' : ∀ r : R, τ (σ.symm r) = σ.symm (τ r) := fun r ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  change (TaylorDiffOp.mapRingHom τ hcomm' (equivTaylor P)).coeff (-n) = τ (P.coeff n)
  simp

@[simp, grind =]
theorem mapRingHom_C (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) (r : R) :
    mapRingHom τ hcomm (C r) = C (τ r) := by
  ext n
  classical
  by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =]
theorem mapRingHom_shift (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r)) :
    mapRingHom τ hcomm (shift : LaurentDiffOp R σ) = shift := by
  ext n
  classical
  by_cases hn : n = 1
  · subst hn; simp
  · rw [coeff_mapRingHom, coeff_shift]
    simp [hn]

end CommutingAut

section FirstOrderLaurentInverse

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Exact formal Laurent inverse $\mathcal{P}_L^{-1}$ of
$\mathcal{P} = C(X) + C(Y)\mathcal{S}$ when $Y \in R^\times$. -/
noncomputable def firstOrderInv (σ : R ≃+* R) (X : R) (Y : Rˣ) : LaurentDiffOp R σ :=
  shiftInv * ofTaylor (TaylorDiffOp.firstOrderInv σ.symm Y X)

private lemma toTaylor_firstOrder_op (X Y : R) :
    (C X + C Y * (shift : LaurentDiffOp R σ)).toTaylor =
      (TaylorDiffOp.C Y + TaylorDiffOp.C X * TaylorDiffOp.shift) *
        TaylorDiffOp.shiftInv := by
  have hC : ∀ r : R, (C r : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.C r := fun r ↦
    toTaylor_ofTaylor _
  have hS : (shift : LaurentDiffOp R σ).toTaylor = TaylorDiffOp.shiftInv :=
    toTaylor_ofTaylor _
  calc
    (C X + C Y * (shift : LaurentDiffOp R σ)).toTaylor
        = TaylorDiffOp.C X + TaylorDiffOp.C Y * TaylorDiffOp.shiftInv := by
          rw [toTaylor_add, toTaylor_mul, hC, hC, hS]
    _ = TaylorDiffOp.C Y * TaylorDiffOp.shiftInv +
          TaylorDiffOp.C X * (TaylorDiffOp.shift * TaylorDiffOp.shiftInv) := by
        rw [TaylorDiffOp.shift_mul_shiftInv, mul_one, add_comm]
    _ = (TaylorDiffOp.C Y + TaylorDiffOp.C X * TaylorDiffOp.shift) *
          TaylorDiffOp.shiftInv := by
        simp only [add_mul, mul_assoc]

/-- Right inverse identity `(C X + C Y * S) * firstOrderInv σ X Y = 1` in `LaurentDiffOp R σ`. -/
theorem mul_firstOrderInv (X : R) (Y : Rˣ) :
    (C X + C Y.val * shift) * (firstOrderInv σ X Y) = 1 := by
  apply equivTaylor.injective
  simp only [equivTaylor_apply, toTaylor_mul, toTaylor_firstOrder_op, firstOrderInv, shiftInv,
    toTaylor_ofTaylor, toTaylor_one]
  calc
    ((TaylorDiffOp.C Y.val + TaylorDiffOp.C X * TaylorDiffOp.shift) *
          TaylorDiffOp.shiftInv) *
        (TaylorDiffOp.shift * TaylorDiffOp.firstOrderInv σ.symm Y X)
        = (TaylorDiffOp.C Y.val + TaylorDiffOp.C X * TaylorDiffOp.shift) *
            ((TaylorDiffOp.shiftInv * TaylorDiffOp.shift) *
              TaylorDiffOp.firstOrderInv σ.symm Y X) := by
          simp only [mul_assoc]
    _ = (TaylorDiffOp.C Y.val + TaylorDiffOp.C X * TaylorDiffOp.shift) *
          TaylorDiffOp.firstOrderInv σ.symm Y X := by
          rw [TaylorDiffOp.shiftInv_mul_shift, one_mul]
    _ = 1 := TaylorDiffOp.mul_firstOrderInv Y X

/-- Left inverse identity `firstOrderInv σ X Y * (C X + C Y * S) = 1` in `LaurentDiffOp R σ`. -/
theorem firstOrderInv_mul (X : R) (Y : Rˣ) :
    (firstOrderInv σ X Y) * (C X + C Y.val * shift) = 1 := by
  apply equivTaylor.injective
  simp only [equivTaylor_apply, toTaylor_mul, toTaylor_firstOrder_op, firstOrderInv, shiftInv,
    toTaylor_ofTaylor, toTaylor_one]
  have hL := TaylorDiffOp.firstOrderInv_mul (σ := σ.symm) Y X
  calc
    (TaylorDiffOp.shift * TaylorDiffOp.firstOrderInv σ.symm Y X) *
        ((TaylorDiffOp.C Y.val + TaylorDiffOp.C X * TaylorDiffOp.shift) *
          TaylorDiffOp.shiftInv)
        = TaylorDiffOp.shift *
            (TaylorDiffOp.firstOrderInv σ.symm Y X *
              (TaylorDiffOp.C Y.val + TaylorDiffOp.C X * TaylorDiffOp.shift)) *
            TaylorDiffOp.shiftInv := by
          simp only [mul_assoc]
    _ = TaylorDiffOp.shift * 1 * TaylorDiffOp.shiftInv := by rw [hL]
    _ = 1 := by simp

/-- Two-sided bundled unit `(C X + C Y * S) ∈ (LaurentDiffOp R σ)ˣ` whenever `Y ∈ Rˣ`. -/
noncomputable def firstOrderUnit (σ : R ≃+* R) (X : R) (Y : Rˣ) : (LaurentDiffOp R σ)ˣ where
  val := C X + C Y.val * shift
  inv := firstOrderInv σ X Y
  val_inv := mul_firstOrderInv X Y
  inv_val := firstOrderInv_mul X Y

@[simp]
theorem firstOrderUnit_val (σ : R ≃+* R) (X : R) (Y : Rˣ) :
    (firstOrderUnit σ X Y).val = C X + C Y.val * shift := rfl

@[simp]
theorem firstOrderUnit_inv (σ : R ≃+* R) (X : R) (Y : Rˣ) :
    ((firstOrderUnit σ X Y)⁻¹).val = firstOrderInv σ X Y := rfl

private lemma firstOrderInv_coeff_neg_eq_sum (σ : R ≃+* R) (X : R) (Y : Rˣ) (k : ℤ) :
    (firstOrderInv σ X Y).coeff (-k) =
      Finset.sum (Finset.Icc (1 : ℤ) k) fun i ↦
        (TaylorDiffOp.shift : TaylorDiffOp R σ.symm).coeff i *
          (σ.symm ^ i) ((TaylorDiffOp.firstOrderInv σ.symm Y X).coeff (k - i)) := by
  have hk : (firstOrderInv σ X Y).coeff (-k) = (firstOrderInv σ X Y).toTaylor.coeff k := by
    rw [toTaylor_coeff]
  rw [hk, firstOrderInv, shiftInv, toTaylor_mul, toTaylor_ofTaylor, toTaylor_ofTaylor]
  have hP0 : ∀ i < (1 : ℤ), (TaylorDiffOp.shift : TaylorDiffOp R σ.symm).coeff i = 0 :=
    fun i hi ↦ by
      change (TaylorDiffOp.single 1 1 : TaylorDiffOp R σ.symm).coeff i = 0
      rw [TaylorDiffOp.coeff_single, ite_eq_right_iff]
      omega
  have hQ0 : ∀ j < (0 : ℤ), (TaylorDiffOp.firstOrderInv σ.symm Y X).coeff j = 0 :=
    fun _ hj ↦ TaylorDiffOp.coeff_firstOrderInv_neg_of_lt hj
  rw [TaylorDiffOp.coeff_mul_eq_sum_Icc _ _ hP0 hQ0 k, show k - 0 = k from sub_zero k]

@[simp, grind =]
theorem coeff_firstOrderInv_nonneg {X : R} {Y : Rˣ} {n : ℤ} (hn : 0 ≤ n) :
    (firstOrderInv σ X Y).coeff n = 0 := by
  have h0 : (firstOrderInv σ X Y).coeff n = (firstOrderInv σ X Y).coeff (-(-n)) := by
    rw [neg_neg]
  rw [h0, firstOrderInv_coeff_neg_eq_sum]
  have hempty : Finset.Icc (1 : ℤ) (-n) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty]

@[simp, grind =]
theorem coeff_firstOrderInv_neg_one (X : R) (Y : Rˣ) :
    (firstOrderInv σ X Y).coeff (-1) = σ.symm Y.inv := by
  rw [firstOrderInv_coeff_neg_eq_sum σ X Y 1, Finset.Icc_self, Finset.sum_singleton,
    show (1 : ℤ) - 1 = 0 from rfl]
  change (TaylorDiffOp.single 1 1 : TaylorDiffOp R σ.symm).coeff 1 *
      (σ.symm ^ (1 : ℤ))
        ((TaylorDiffOp.firstOrderInv σ.symm Y X).coeff 0) = σ.symm Y.inv
  simp

@[simp, grind =]
theorem coeff_firstOrderInv_neg_two (X : R) (Y : Rˣ) :
    (firstOrderInv σ X Y).coeff (-2) =
      -(σ.symm Y.inv * σ.symm (X * σ.symm Y.inv)) := by
  rw [firstOrderInv_coeff_neg_eq_sum σ X Y 2]
  have hI : Finset.Icc (1 : ℤ) 2 = {1, 2} := by ext z; simp; omega
  have h10 : (2 : ℤ) - 1 = 1 := by omega
  have h20 : (2 : ℤ) - 2 = 0 := by omega
  rw [hI, Finset.sum_pair (by omega), h10, h20]
  change (TaylorDiffOp.single 1 1 : TaylorDiffOp R σ.symm).coeff 1 *
        (σ.symm ^ (1 : ℤ))
          ((TaylorDiffOp.firstOrderInv σ.symm Y X).coeff 1) +
      (TaylorDiffOp.single 1 1 : TaylorDiffOp R σ.symm).coeff 2 *
        (σ.symm ^ (2 : ℤ))
          ((TaylorDiffOp.firstOrderInv σ.symm Y X).coeff 0) = _
  simp [mul_assoc]

/-- Low-order expansion of `(C X + C Y * S)⁻¹ * (C U + C V * S)` in `LaurentDiffOp R σ` when
`Y ∈ Rˣ`: its Laurent order is `≤ 0`, its constant term is `B_0 = σ⁻¹(Y⁻¹ * V)`, and its `S⁻¹`
coefficient is `B_1 = σ⁻¹(Y⁻¹ * (U - X * σ⁻¹(Y⁻¹ * V)))`. -/
theorem firstOrderInv_mul_linear_coeffs (X : R) (Y : Rˣ) (U V : R) :
    (∀ n > (0 : ℤ),
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff n = 0) ∧
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff 0 =
        σ.symm (Y.inv * V) ∧
      ((firstOrderInv σ X Y) * (C U + C V * shift)).coeff (-1) =
        σ.symm (Y.inv * (U - X * σ.symm (Y.inv * V))) := by
  have hP0 : ∀ i > (-1 : ℤ), (firstOrderInv σ X Y).coeff i = 0 :=
    fun _ hi ↦ coeff_firstOrderInv_nonneg (by omega)
  have hcv_coeff : ∀ j : ℤ, (C V * (shift : LaurentDiffOp R σ)).coeff j =
      if j = 1 then V else 0 := by
    intro j
    have hC0 : ∀ a > (0 : ℤ), (C V : LaurentDiffOp R σ).coeff a = 0 :=
      fun a ha ↦ by rw [coeff_C, ite_eq_right_iff]; omega
    have hS0 : ∀ b > (1 : ℤ), (shift : LaurentDiffOp R σ).coeff b = 0 :=
      fun b hb ↦ by rw [coeff_shift, ite_eq_right_iff]; omega
    rw [coeff_mul_eq_sum_Icc (C V) shift hC0 hS0 j]
    classical
    by_cases hj : j = 1
    · subst hj
      rw [show (1 : ℤ) - 1 = 0 from rfl, Finset.Icc_self, Finset.sum_singleton, coeff_C,
        coeff_shift]
      simp
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi
        have hne : j ≠ 1 := hj
        simp [hne]
      · simp [hi]
  have hQ0 : ∀ j > (1 : ℤ), (C U + C V * (shift : LaurentDiffOp R σ)).coeff j = 0 := by
    intro j hj
    rw [coeff_add, coeff_C, hcv_coeff]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 n]
    have hempty : Finset.Icc (n - 1) (-1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 0, show (0 : ℤ) - 1 = -1 from rfl,
      Finset.Icc_self, Finset.sum_singleton, coeff_firstOrderInv_neg_one, coeff_add,
      coeff_C, hcv_coeff, show (0 : ℤ) - (-1) = 1 from rfl]
    simp [← map_mul]
  · rw [coeff_mul_eq_sum_Icc _ _ hP0 hQ0 (-1)]
    have hI : Finset.Icc ((-1 : ℤ) - 1) (-1) = {-2, -1} := by ext z; simp; omega
    have hm2 : (-1 : ℤ) - (-2) = 1 := by omega
    have hm1 : (-1 : ℤ) - (-1) = 0 := by omega
    rw [hI, Finset.sum_pair (by omega), hm2, hm1, coeff_firstOrderInv_neg_two,
      coeff_firstOrderInv_neg_one, coeff_add, coeff_add, coeff_C, coeff_C, hcv_coeff, hcv_coeff]
    simp only [one_ne_zero, ↓reduceIte, zero_ne_one, zero_add, add_zero, zpow_neg_two_apply,
      zpow_neg_one]
    have hsymm_eq : σ⁻¹ U = σ.symm U := rfl
    rw [hsymm_eq]
    simp only [map_add, map_neg, map_mul, mul_add, mul_neg, neg_mul, mul_assoc,
      sub_eq_add_neg, add_comm]

/-- Singular local two-term left inverse identity in `LaurentDiffOp R σ`: if
`H * σ⁻¹(X) = 0`, `H * σ⁻¹(Y) + Z * X = 1`, and `Z * Y = 0`, then
`(C H * S⁻¹ + C Z) * (C X + C Y * S) = 1`. -/
theorem localTwoTermInv_mul (H Z X Y : R)
    (h1 : H * σ.symm X = 0) (h2 : H * σ.symm Y + Z * X = 1) (h3 : Z * Y = 0) :
    (C H * (shiftInv : LaurentDiffOp R σ) + C Z) * (C X + C Y * shift) = 1 := by
  have h1' : (C H * (shiftInv : LaurentDiffOp R σ)) * C X = C (H * σ.symm X) * shiftInv := by
    rw [mul_assoc, shiftInv_mul_C X, ← mul_assoc, ← map_mul]
  have h2' : (C H * (shiftInv : LaurentDiffOp R σ)) * (C Y * shift) = C (H * σ.symm Y) := by
    rw [mul_assoc, ← mul_assoc shiftInv (C Y) shift, shiftInv_mul_C Y,
      mul_assoc (C (σ.symm Y)) shiftInv shift, shiftInv_mul_shift, mul_one, ← map_mul]
  have h3' : (C Z : LaurentDiffOp R σ) * C X = C (Z * X) := (map_mul C Z X).symm
  have h4' : (C Z : LaurentDiffOp R σ) * (C Y * shift) = C (Z * Y) * shift := by
    rw [← mul_assoc, ← map_mul]
  calc
    (C H * (shiftInv : LaurentDiffOp R σ) + C Z) * (C X + C Y * shift)
        = (C H * shiftInv) * C X + (C H * shiftInv) * (C Y * shift) +
            (C Z * C X + C Z * (C Y * shift)) := by
          simp only [add_mul, mul_add]; abel
    _ = C (H * σ.symm X) * shiftInv + C (H * σ.symm Y) + (C (Z * X) + C (Z * Y) * shift) := by
          rw [h1', h2', h3', h4']
    _ = C (H * σ.symm X) * shiftInv + C (H * σ.symm Y + Z * X) + C (Z * Y) * shift := by
          rw [map_add]
          abel
    _ = 1 := by
          rw [h1, h2, h3, RingHom.map_zero, RingHom.map_one]
          simp

end FirstOrderLaurentInverse

end LaurentDiffOp

end DifferenceRing
