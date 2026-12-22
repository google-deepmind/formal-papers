module

public import PaperLib.Algebra.Band.Examples
public import PaperLib.Algebra.Band.Morphisms
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit-Subgroup Quotient Bands and Transition Morphisms

Constructs the unit-subgroup quotient band `QuotientBand B U` ($B / U$) of a band `B` modulo
`U : Subgroup Bˣ`, its `Band` structure via the pushforward null ideal, universal property,
functoriality, subgroup transitions, unit-group isomorphism $(B / U)^\times \cong B^\times / U$,
and preservation of `Band.IsIdyll`, with non-vacuity benchmarks on `KrasnerBand`.

## Main declarations

- `QuotientBand`, `QuotientBand.unitOrbitRel`, `QuotientBand.unitOrbitSetoid`, `QuotientBand.mk`:
  $U$-orbit relation, quotient carrier $B / U$, and pointed projection.
- `QuotientBand.instBand`, `QuotientBand.nullIdeal_eq`, `QuotientBand.mem_nullIdeal_iff_exists_map`,
  `QuotientBand.mem_nullSet_iff_exists_map`, `QuotientBand.sum_of_mk_mem_nullIdeal_iff`,
  `QuotientBand.finset_sum_of_mk_mem_nullIdeal_iff`, `QuotientBand.isNullFamily_mk_iff`,
  `QuotientBand.fin_isNullFamily_mk_iff`, `QuotientBand.addInv_mk`, `QuotientBand.eps_eq`.
- `QuotientBand.mkBandHom`, `QuotientBand.lift`, `QuotientBand.liftEquiv`, `QuotientBand.hom_ext`,
  `QuotientBand.map`, `QuotientBand.mapEquiv`, `QuotientBand.transition`, `QuotientBand.botEquiv`.
- `QuotientBand.isUnit_mk_iff`, `QuotientBand.unitsEquiv`,
  `QuotientBand.unitsMap_transition_comp_unitsEquiv`, `QuotientBand.instIsIdyll`.
- `KrasnerBand.instSubsingletonUnits`, `KrasnerBand.quotientTopEquiv`,
  `KrasnerBand.pair_one_mem_quotient_nullSet`, `KrasnerBand.zero_one_not_mem_quotient_nullSet`.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

open scoped Band

universe u v w

/-! ### Section 1: Multiplicative Unit-Subgroup Orbit Setoid and Quotient Carrier -/

namespace QuotientBand
section OrbitRel
variable {B : Type u} [Band B]

/-- Multiplicative `U`-orbit relation on `B` modulo `U : Subgroup Bˣ`: `b = a * u` for `u ∈ U`. -/
@[expose] public def unitOrbitRel (U : Subgroup Bˣ) (a b : B) : Prop :=
  ∃ u ∈ U, b = a * (u : B)

public lemma unitOrbitRel_def (U : Subgroup Bˣ) (a b : B) :
    unitOrbitRel U a b = (∃ u ∈ U, b = a * (u : B)) := by rfl

@[grind =] public lemma unitOrbitRel_iff {U : Subgroup Bˣ} {a b : B} :
    unitOrbitRel U a b ↔ ∃ u ∈ U, b = a * (u : B) := Iff.rfl

/-- Reflexivity of `unitOrbitRel U`. -/
public theorem unitOrbitRel_refl (U : Subgroup Bˣ) (a : B) : unitOrbitRel U a a :=
  ⟨1, U.one_mem, by simp⟩

/-- Symmetry of `unitOrbitRel U`. -/
public theorem unitOrbitRel_symm {U : Subgroup Bˣ} {a b : B} (h : unitOrbitRel U a b) :
    unitOrbitRel U b a := by
  rcases h with ⟨u, hu, rfl⟩; exact ⟨u⁻¹, U.inv_mem hu, by simp [mul_assoc]⟩

/-- Transitivity of `unitOrbitRel U`. -/
public theorem unitOrbitRel_trans {U : Subgroup Bˣ} {a b c : B}
    (hab : unitOrbitRel U a b) (hbc : unitOrbitRel U b c) : unitOrbitRel U a c := by
  rcases hab with ⟨u, hu, rfl⟩; rcases hbc with ⟨v, hv, rfl⟩
  exact ⟨u * v, U.mul_mem hu hv, by simp [mul_assoc]⟩

/-- `QuotientBand.unitOrbitRel U` is an equivalence relation on `B`. -/
public theorem equivalence_unitOrbitRel (U : Subgroup Bˣ) : Equivalence (unitOrbitRel U) :=
  ⟨unitOrbitRel_refl U, unitOrbitRel_symm, unitOrbitRel_trans⟩

/-- Setoid on `B` defined by `unitOrbitRel U`. -/
@[expose, instance_reducible]
public def unitOrbitSetoid (U : Subgroup Bˣ) : Setoid B where
  r := unitOrbitRel U
  iseqv := equivalence_unitOrbitRel U

public lemma unitOrbitSetoid_rel {U : Subgroup Bˣ} {a b : B} :
    (unitOrbitSetoid U).r a b ↔ ∃ u ∈ U, b = a * (u : B) := Iff.rfl

end OrbitRel
end QuotientBand

/-- The unit-subgroup quotient band `B / U` of a band `B` modulo `U : Subgroup Bˣ`. -/
@[expose]
public def QuotientBand (B : Type u) [Band B] (U : Subgroup Bˣ) : Type u :=
  Quotient (QuotientBand.unitOrbitSetoid U)

namespace QuotientBand
section Carrier
variable {B : Type u} [Band B]

@[expose] public section

/-- Absorbing zero orbit `[0]_U` in `QuotientBand B U`. -/
instance instZero (U : Subgroup Bˣ) : Zero (QuotientBand B U) :=
  ⟨Quotient.mk (unitOrbitSetoid U) 0⟩

/-- Multiplicative identity orbit `[1]_U` in `QuotientBand B U`. -/
instance instOne (U : Subgroup Bˣ) : One (QuotientBand B U) :=
  ⟨Quotient.mk (unitOrbitSetoid U) 1⟩

/-- Orbit multiplication `[a]_U * [b]_U = [a * b]_U` on `QuotientBand B U`. -/
instance instMul (U : Subgroup Bˣ) : Mul (QuotientBand B U) where
  mul := Quotient.map₂ (· * ·) fun _ _ ⟨u, hu, ha⟩ _ _ ⟨v, hv, hb⟩ ↦
    ⟨u * v, U.mul_mem hu hv, by rw [ha, hb, Units.val_mul]; ac_rfl⟩

/-- Pointed commutative monoid structure on `QuotientBand B U`. -/
instance instCommMonoidWithZero (U : Subgroup Bˣ) : CommMonoidWithZero (QuotientBand B U) where
  mul_assoc q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c ↦
    congrArg (Quotient.mk (unitOrbitSetoid U) : B → QuotientBand B U) (mul_assoc a b c)
  one_mul q := Quotient.inductionOn q fun a ↦ congrArg (Quotient.mk _) (one_mul a)
  mul_one q := Quotient.inductionOn q fun a ↦ congrArg (Quotient.mk _) (mul_one a)
  mul_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    congrArg (Quotient.mk (unitOrbitSetoid U) : B → QuotientBand B U) (mul_comm a b)
  zero_mul q := Quotient.inductionOn q fun a ↦ congrArg (Quotient.mk _) (zero_mul a)
  mul_zero q := Quotient.inductionOn q fun a ↦ congrArg (Quotient.mk _) (mul_zero a)

end

public section

/-- Canonical pointed multiplicative projection `B →*₀ QuotientBand B U` sending `a ↦ [a]_U`. -/
def mk (U : Subgroup Bˣ) : B →*₀ QuotientBand B U where
  toFun := (Quotient.mk (unitOrbitSetoid U) : B → QuotientBand B U)
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[grind =] lemma mk_zero (U : Subgroup Bˣ) : mk U 0 = 0 := map_zero (mk U)

@[grind =] lemma mk_one (U : Subgroup Bˣ) : mk U 1 = 1 := map_one (mk U)

@[simp, grind =] lemma mk_mul (U : Subgroup Bˣ) (a b : B) :
    mk U (a * b) = mk U a * mk U b := map_mul (mk U) a b

@[simp, grind =] lemma mk_pow (U : Subgroup Bˣ) (a : B) (n : ℕ) :
    mk U (a ^ n) = mk U a ^ n := map_pow (mk U) a n

/-- Quotient induction principle for `QuotientBand B U`. -/
@[elab_as_elim] protected theorem ind {U : Subgroup Bˣ} {motive : QuotientBand B U → Prop}
    (h : ∀ a : B, motive (mk U a)) (q : QuotientBand B U) : motive q := Quotient.ind h q

/-- Binary quotient induction principle for `QuotientBand B U`. -/
@[elab_as_elim] protected theorem ind₂ {U : Subgroup Bˣ}
    {motive : QuotientBand B U → QuotientBand B U → Prop}
    (h : ∀ a b : B, motive (mk U a) (mk U b)) (q₁ q₂ : QuotientBand B U) : motive q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- The canonical projection `QuotientBand.mk U : B →*₀ QuotientBand B U` is surjective. -/
theorem mk_surjective (U : Subgroup Bˣ) : Function.Surjective (mk U) := Quotient.mk_surjective

/-- Two elements of `B` have the same image in `QuotientBand B U` iff they differ by `u ∈ U`. -/
@[grind =] theorem mk_eq_mk_iff {U : Subgroup Bˣ} {a b : B} :
    mk U a = mk U b ↔ ∃ u ∈ U, b = a * (u : B) := Quotient.eq

/-- Right-multiplying `a : B` by `u ∈ U` leaves its class in `QuotientBand B U` unchanged. -/
theorem mk_mul_unit_of_mem {U : Subgroup Bˣ} {u : Bˣ} (hu : u ∈ U) (a : B) :
    mk U (a * (u : B)) = mk U a := (mk_eq_mk_iff.mpr ⟨u, hu, rfl⟩).symm

/-- Left-multiplying `a : B` by `u ∈ U` leaves its class in `QuotientBand B U` unchanged. -/
theorem mk_unit_mul_of_mem {U : Subgroup Bˣ} {u : Bˣ} (hu : u ∈ U) (a : B) :
    mk U ((u : B) * a) = mk U a := by rw [mul_comm, mk_mul_unit_of_mem hu]

/-- Every unit `u ∈ U` maps to `1` in `QuotientBand B U`. -/
@[simp, grind =] theorem mk_unit_of_mem {U : Subgroup Bˣ} {u : Bˣ} (hu : u ∈ U) :
    mk U (u : B) = 1 := by simpa using mk_mul_unit_of_mem hu 1

/-- An orbit `mk U a` vanishes in `QuotientBand B U` iff `a = 0` in `B`. -/
@[simp, grind =] theorem mk_eq_zero_iff {U : Subgroup Bˣ} {a : B} : mk U a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rcases mk_eq_mk_iff.mp h.symm with ⟨u, _, ha⟩; simpa using ha

lemma mk_ne_zero_iff {U : Subgroup Bˣ} {a : B} : mk U a ≠ 0 ↔ a ≠ 0 := mk_eq_zero_iff.not

/-- Degeneracy `0 = 1` holds in `QuotientBand B U` iff `0 = 1` holds in `B`. -/
@[simp] theorem zero_eq_one_iff {U : Subgroup Bˣ} :
    (0 : QuotientBand B U) = 1 ↔ (0 : B) = 1 := by
  rw [eq_comm, ← mk_one U, mk_eq_zero_iff, eq_comm]

/-- When `B` is a subsingleton, `QuotientBand B U` is a subsingleton. -/
instance instSubsingleton (U : Subgroup Bˣ) [Subsingleton B] : Subsingleton (QuotientBand B U) :=
  ⟨QuotientBand.ind₂ fun a b ↦ congrArg (mk U) (Subsingleton.elim a b)⟩

/-- When `B` is nontrivial, `QuotientBand B U` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial (U : Subgroup Bˣ) [Nontrivial B] : Nontrivial (QuotientBand B U) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (zero_eq_one_iff.mp h)⟩⟩

end
end Carrier

/-! ### Section 2: Quotient Null Set and `Band` Instance -/

section BandInstance
variable {B : Type u} [Band B]

private lemma pfs_add_left_cancel {C : Type*} [CommMonoidWithZero C]
    {s t₁ t₂ : PointedFormalSum C} (h : s + t₁ = s + t₂) : t₁ = t₂ :=
  PointedFormalSum.ext <| Finsupp.ext fun x ↦ Nat.add_left_cancel (congrArg (·.toFinsupp x) h)

private lemma toMultiset_map_mk (U : Subgroup Bˣ) (y : PointedFormalSum B) :
    (PointedFormalSum.map (mk U) y).toMultiset = y.toMultiset.map (mk U) := by
  classical
  rw [PointedFormalSum.toMultiset_map, Multiset.filter_eq_self]
  rintro q hq; rcases Multiset.mem_map.mp hq with ⟨b, hb, rfl⟩
  exact mk_ne_zero_iff.mpr (PointedFormalSum.ne_zero_of_mem_toMultiset hb)

private lemma map_multiset_sum_map_of {C : Type*} [CommMonoidWithZero C]
    (f : B →*₀ C) (m : Multiset B) :
    PointedFormalSum.map f (m.map PointedFormalSum.of).sum =
      ((m.map f).map PointedFormalSum.of).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, map_add, PointedFormalSum.map_of, ih,
        Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons]

private lemma exists_unit_mul_sum_of_eq_of_map_eq (U : Subgroup Bˣ) :
    ∀ {r : ℕ} (a : Fin r → B) {y : PointedFormalSum B},
      PointedFormalSum.map (mk U) y = (∑ i, PointedFormalSum.of (mk U (a i))) →
        ∃ u : Fin r → Bˣ, (∀ i, u i ∈ U) ∧
          (∑ i, PointedFormalSum.of (a i * (u i : B))) = y
  | 0, a, y, hy => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hy
      have hm : y.toMultiset.map (mk U) = 0 := by
        rw [← toMultiset_map_mk, hy, PointedFormalSum.toMultiset_zero]
      have hy0 : y = 0 := by
        rw [← PointedFormalSum.sum_map_of_toMultiset y, Multiset.map_eq_zero.mp hm]; simp
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hy0]⟩
  | r + 1, a, y, hy => by
      rw [Fin.sum_univ_succ] at hy
      by_cases ha0 : a 0 = 0
      · obtain ⟨u', hu', hsum'⟩ := exists_unit_mul_sum_of_eq_of_map_eq U
          (fun i : Fin r ↦ a i.succ) (by simpa [ha0] using hy)
        refine ⟨Fin.cons 1 u', Fin.forall_fin_succ.mpr ⟨U.one_mem, hu'⟩, ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; simpa [ha0] using hsum'
      · have hmem : mk U (a 0) ∈ y.toMultiset.map (mk U) := by
          rw [← toMultiset_map_mk, hy, PointedFormalSum.toMultiset_add,
            PointedFormalSum.toMultiset_of_of_ne_zero (mk_ne_zero_iff.mpr ha0)]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
        rcases Multiset.mem_map.mp hmem with ⟨b, hb, hmk_eq⟩
        rcases mk_eq_mk_iff.mp hmk_eq.symm with ⟨u₀, hu₀, hbu₀⟩
        obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hb
        let y' : PointedFormalSum B := (m'.map PointedFormalSum.of).sum
        have hy_decomp : y = PointedFormalSum.of b + y' := by
          rw [← PointedFormalSum.sum_map_of_toMultiset y, hm', Multiset.map_cons,
            Multiset.sum_cons]
        have hy' : PointedFormalSum.map (mk U) y' =
            ∑ i : Fin r, PointedFormalSum.of (mk U (a i.succ)) := by
          apply pfs_add_left_cancel (s := PointedFormalSum.of (mk U (a 0)))
          rw [← hy, hy_decomp, map_add, PointedFormalSum.map_of, hmk_eq]
        obtain ⟨u', hu', hsum'⟩ :=
          exists_unit_mul_sum_of_eq_of_map_eq U (fun i : Fin r ↦ a i.succ) hy'
        refine ⟨Fin.cons u₀ u', Fin.forall_fin_succ.mpr ⟨hu₀, hu'⟩, ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
        rw [← hbu₀, hsum', ← hy_decomp]

/-- Canonical `Band` instance on `QuotientBand B U` with null ideal given by the pushforward
ideal `Ideal.map (PointedFormalSum.map (mk U)) (Band.nullIdeal B)`. -/
public noncomputable instance instBand (U : Subgroup Bˣ) : Band (QuotientBand B U) :=
  Band.ofNullIdeal (Ideal.map (PointedFormalSum.map (mk U)) (Band.nullIdeal B)) fun q ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective U q
    refine ⟨mk U (Band.addInv a), ?_, fun p hp ↦ ?_⟩
    · dsimp only
      rw [← PointedFormalSum.map_of (mk U) a, ← PointedFormalSum.map_of (mk U) (Band.addInv a),
        ← map_add]
      apply Ideal.mem_map_of_mem
      rw [← show (({a, Band.addInv a} : Multiset B).map PointedFormalSum.of).sum =
            PointedFormalSum.of a + PointedFormalSum.of (Band.addInv a) by
          simp [Multiset.insert_eq_cons], Band.multiset_sum_map_of_mem_nullIdeal_iff]
      exact Band.add_addInv_mem_nullSet a
    · obtain ⟨b, rfl⟩ := mk_surjective U p
      rcases (Ideal.mem_map_iff_of_surjective (PointedFormalSum.map (mk U))
          (PointedFormalSum.map_surjective (mk_surjective U))).mp hp with ⟨y, hy, hy_eq⟩
      obtain ⟨u, hu, rfl⟩ := exists_unit_mul_sum_of_eq_of_map_eq U ![a, b]
        (by simpa [Fin.sum_univ_two] using hy_eq)
      rw [Band.sum_of_mem_nullIdeal_iff, Band.isNullFamily_def,
        show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide] at hy
      have hy' : ({a * (u 0 : B), b * (u 1 : B)} : Multiset B) ∈ Band.nullSet := by
        simpa [Multiset.insert_eq_cons] using hy
      have hbu : b * (u 1 : B) = Band.addInv a * (u 0 : B) := by
        rw [Band.addInv_unique hy', Band.addInv_eq_eps_mul, Band.addInv_eq_eps_mul, mul_assoc]
      symm; rw [mk_eq_mk_iff]
      refine ⟨u 0 * (u 1)⁻¹, U.mul_mem (hu 0) (U.inv_mem (hu 1)), ?_⟩
      calc b = b * (u 1 : B) * ((u 1)⁻¹ : Bˣ) := by simp [mul_assoc]
        _ = Band.addInv a * ((u 0 * (u 1)⁻¹ : Bˣ) : B) := by rw [hbu]; simp [mul_assoc]

public section

/-- Explicit pushforward-ideal formula for `Band.nullIdeal` on `QuotientBand B U`. -/
theorem nullIdeal_eq (U : Subgroup Bˣ) :
    Band.nullIdeal (QuotientBand B U) =
      Ideal.map (PointedFormalSum.map (mk U)) (Band.nullIdeal B) :=
  Band.nullIdeal_ofNullIdeal _ _

/-- Direct-image characterization of `Band.nullIdeal` on `QuotientBand B U`. -/
theorem mem_nullIdeal_iff_exists_map {U : Subgroup Bˣ}
    {s : PointedFormalSum (QuotientBand B U)} :
    s ∈ Band.nullIdeal (QuotientBand B U) ↔
      ∃ y ∈ Band.nullIdeal B, PointedFormalSum.map (mk U) y = s := by
  rw [nullIdeal_eq]
  exact Ideal.mem_map_iff_of_surjective (PointedFormalSum.map (mk U))
    (PointedFormalSum.map_surjective (mk_surjective U))

/-- Direct-image characterization of `Band.nullSet` on `QuotientBand B U`. -/
theorem mem_nullSet_iff_exists_map {U : Subgroup Bˣ} {m : Multiset (QuotientBand B U)} :
    m ∈ Band.nullSet (B := QuotientBand B U) ↔
      ∃ m' ∈ Band.nullSet (B := B), m'.map (mk U) = m := by
  classical
  constructor
  · intro hm
    rcases mem_nullIdeal_iff_exists_map.mp
        ((Band.multiset_sum_map_of_mem_nullIdeal_iff m).mpr hm) with ⟨y, hy, hy_eq⟩
    have hfilt : y.toMultiset.map (mk U) = m.filter (· ≠ 0) := by
      rw [← toMultiset_map_mk, hy_eq, PointedFormalSum.toMultiset_sum_map_of_eq_filter]
    refine ⟨Multiset.replicate (m.count 0) (0 : B) + y.toMultiset, ?_, ?_⟩
    · rw [← Band.filter_ne_zero_mem_nullSet, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx ↦ by simp [Multiset.eq_of_mem_replicate hx]),
        zero_add, Multiset.filter_eq_self.mpr
          (fun b hb ↦ PointedFormalSum.ne_zero_of_mem_toMultiset hb)]
      exact (Band.mem_nullIdeal_iff).mp hy
    · rw [Multiset.map_add, Multiset.map_replicate, mk_zero, hfilt]
      exact Multiset.ext.mpr fun q ↦ by by_cases hq : q = 0 <;> simp [hq, Multiset.mem_replicate]
  · rintro ⟨m', hm', rfl⟩
    rw [← Band.multiset_sum_map_of_mem_nullIdeal_iff, ← map_multiset_sum_map_of]
    exact mem_nullIdeal_iff_exists_map.mpr
      ⟨_, (Band.multiset_sum_map_of_mem_nullIdeal_iff m').mpr hm', rfl⟩

/-- Unit-multiplier characterization of `Fin r`-indexed formal sums in `Band.nullIdeal`. -/
theorem sum_of_mk_mem_nullIdeal_iff {U : Subgroup Bˣ} {r : ℕ} (a : Fin r → B) :
    (∑ i, PointedFormalSum.of (mk U (a i))) ∈ Band.nullIdeal (QuotientBand B U) ↔
      ∃ u : Fin r → Bˣ, (∀ i, u i ∈ U) ∧
        (∑ i, PointedFormalSum.of (a i * (u i : B))) ∈ Band.nullIdeal B := by
  rw [mem_nullIdeal_iff_exists_map]
  refine ⟨fun ⟨y, hy, hy_eq⟩ ↦ ?_, fun ⟨u, hu, hsum⟩ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := exists_unit_mul_sum_of_eq_of_map_eq U a hy_eq; exact ⟨u, hu, hy⟩
  · refine ⟨∑ i, PointedFormalSum.of (a i * (u i : B)), hsum, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PointedFormalSum.map_of, mk_mul_unit_of_mem (hu i)]

/-- `Finset`-indexed unit-multiplier characterization of formal sums in `Band.nullIdeal`. -/
theorem finset_sum_of_mk_mem_nullIdeal_iff {U : Subgroup Bˣ} {ι : Type*}
    (s : Finset ι) (a : ι → B) :
    (∑ i ∈ s, PointedFormalSum.of (mk U (a i))) ∈ Band.nullIdeal (QuotientBand B U) ↔
      ∃ u : ι → Bˣ, (∀ i, u i ∈ U) ∧
        (∑ i ∈ s, PointedFormalSum.of (a i * (u i : B))) ∈ Band.nullIdeal B := by
  classical
  let e : ↥s ≃ Fin s.card := s.equivFin
  have heq (u : ι → Bˣ) :
      (∑ j : Fin s.card, PointedFormalSum.of (a (e.symm j).val * (u (e.symm j).val : B))) =
        ∑ i ∈ s, PointedFormalSum.of (a i * (u i : B)) :=
    (e.symm.sum_comp fun x : ↥s ↦ PointedFormalSum.of (a x.val * (u x.val : B))).trans
      (s.sum_attach fun i ↦ PointedFormalSum.of (a i * (u i : B)))
  have hmk :
      (∑ j : Fin s.card, PointedFormalSum.of (mk U (a (e.symm j).val))) =
        ∑ i ∈ s, PointedFormalSum.of (mk U (a i)) :=
    (e.symm.sum_comp fun x : ↥s ↦ PointedFormalSum.of (mk U (a x.val))).trans
      (s.sum_attach fun i ↦ PointedFormalSum.of (mk U (a i)))
  rw [← hmk, sum_of_mk_mem_nullIdeal_iff]
  refine ⟨fun ⟨u₀, hu₀, hsum⟩ ↦ ?_, fun ⟨u, hu, hsum⟩ ↦
    ⟨fun j ↦ u (e.symm j).val, fun j ↦ hu _, by rwa [heq u]⟩⟩
  refine ⟨fun i ↦ if hi : i ∈ s then u₀ (e ⟨i, hi⟩) else 1,
    fun i ↦ by by_cases hi : i ∈ s <;> simp [hi, hu₀, U.one_mem], ?_⟩
  rw [← heq]
  have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin s.card)),
      PointedFormalSum.of (a (e.symm j).val *
        ((if hi : (e.symm j).val ∈ s then u₀ (e ⟨(e.symm j).val, hi⟩) else 1 : Bˣ) : B)) =
      PointedFormalSum.of (a (e.symm j).val * (u₀ j : B)) := fun j _ ↦ by simp [(e.symm j).property]
  rwa [Finset.sum_congr rfl hcongr]

/-- Unit-multiplier characterization of `Band.IsNullFamily` in `QuotientBand B U`. -/
theorem isNullFamily_mk_iff {U : Subgroup Bˣ} {ι : Type*} (s : Finset ι) (a : ι → B) :
    Band.IsNullFamily s (fun i ↦ mk U (a i)) ↔
      ∃ u : ι → Bˣ, (∀ i, u i ∈ U) ∧ Band.IsNullFamily s (fun i ↦ a i * (u i : B)) := by
  simp only [← Band.sum_of_mem_nullIdeal_iff]; exact finset_sum_of_mk_mem_nullIdeal_iff s a

/-- `Fin r`-indexed unit-multiplier characterization of `Band.IsNullFamily`. -/
theorem fin_isNullFamily_mk_iff {U : Subgroup Bˣ} {r : ℕ} (a : Fin r → B) :
    Band.IsNullFamily (Finset.univ : Finset (Fin r)) (fun i ↦ mk U (a i)) ↔
      ∃ u : Fin r → Bˣ, (∀ i, u i ∈ U) ∧
        Band.IsNullFamily (Finset.univ : Finset (Fin r)) (fun i ↦ a i * (u i : B)) :=
  isNullFamily_mk_iff Finset.univ a

/-- Additive inversion in `QuotientBand B U` commutes with `QuotientBand.mk U`. -/
@[simp, grind =] theorem addInv_mk (U : Subgroup Bˣ) (a : B) :
    Band.addInv (mk U a) = mk U (Band.addInv a) := by
  symm; apply Band.addInv_unique
  refine mem_nullSet_iff_exists_map.mpr ⟨{a, Band.addInv a}, Band.add_addInv_mem_nullSet a, ?_⟩
  simp [Multiset.insert_eq_cons]

/-- The fundamental involution `Band.eps` of `QuotientBand B U` is `mk U (Band.eps B)`. -/
@[simp] theorem eps_eq (U : Subgroup Bˣ) : Band.eps (QuotientBand B U) = mk U (Band.eps B) := by
  simpa [Band.addInv_eq_eps_mul] using addInv_mk U 1

end
end BandInstance

/-! ### Section 3: Morphisms, Universal Property, Functoriality, and Transitions -/

section Projection
variable {B : Type u} [Band B]

public section

/-- Canonical quotient projection `B →ᵇ QuotientBand B U` bundled as a morphism of bands. -/
noncomputable def mkBandHom (U : Subgroup Bˣ) : B →ᵇ QuotientBand B U where
  toMonoidWithZeroHom := mk U
  map_nullSet' m hm := mem_nullSet_iff_exists_map.mpr ⟨m, hm, rfl⟩

lemma mkBandHom_def (U : Subgroup Bˣ) : (mkBandHom U).toMonoidWithZeroHom = mk U := by rfl

@[simp, grind =] lemma mkBandHom_apply (U : Subgroup Bˣ) (a : B) :
    mkBandHom U a = mk U a := by rfl

lemma coe_mkBandHom (U : Subgroup Bˣ) : ⇑(mkBandHom U) = mk U := by rfl

/-- The canonical band projection `QuotientBand.mkBandHom U` is surjective. -/
theorem mkBandHom_surjective (U : Subgroup Bˣ) : Function.Surjective (mkBandHom U) :=
  mk_surjective U

end
end Projection

section LiftAndMap
variable {B : Type u} {C : Type v} [Band B] [Band C]

public section

/-- Two band morphisms out of `QuotientBand B U` agree iff they agree on `mk U a`. -/
@[ext] theorem hom_ext {U : Subgroup Bˣ} {f g : QuotientBand B U →ᵇ C}
    (h : ∀ a : B, f (mk U a) = g (mk U a)) : f = g := BandHom.ext (QuotientBand.ind h)

/-- Two band morphisms out of `QuotientBand B U` agree iff their compositions with
`mkBandHom U` agree. -/
theorem comp_mkBandHom_inj {U : Subgroup Bˣ} {f g : QuotientBand B U →ᵇ C} :
    f.comp (mkBandHom U) = g.comp (mkBandHom U) ↔ f = g :=
  ⟨fun h ↦ hom_ext fun a ↦ DFunLike.congr_fun h a, fun h ↦ h ▸ rfl⟩

/-- Precomposing `g : QuotientBand B U →ᵇ C` with `mkBandHom U` sends every `u ∈ U` to `1`. -/
theorem comp_mkBandHom_unit_of_mem {U : Subgroup Bˣ} (g : QuotientBand B U →ᵇ C)
    {u : Bˣ} (hu : u ∈ U) : g.comp (mkBandHom U) (u : B) = 1 := by
  rw [BandHom.comp_apply, mkBandHom_apply, mk_unit_of_mem hu, map_one]

/-- Universal property of `QuotientBand B U`: any `f : B →ᵇ C` sending `U` to `1` descends to
`QuotientBand B U →ᵇ C`. -/
noncomputable def lift (U : Subgroup Bˣ) (f : B →ᵇ C) (hf : ∀ u ∈ U, f (u : B) = 1) :
    QuotientBand B U →ᵇ C :=
  let g : QuotientBand B U → C :=
    Quotient.lift f fun a b ⟨u, hu, hab⟩ ↦ by rw [hab, map_mul, hf u hu, mul_one]
  { toFun := g
    map_zero' := map_zero f
    map_one' := map_one f
    map_mul' := QuotientBand.ind₂ fun a b ↦ map_mul f a b
    map_nullSet' := fun m hm ↦ by
      rcases mem_nullSet_iff_exists_map.mp hm with ⟨m', hm', rfl⟩
      rw [Multiset.map_map]; exact f.map_nullSet hm' }

@[simp, grind =] lemma lift_mk (U : Subgroup Bˣ) (f : B →ᵇ C)
    (hf : ∀ u ∈ U, f (u : B) = 1) (a : B) : lift U f hf (mk U a) = f a := by rfl

@[simp] lemma lift_comp_mkBandHom (U : Subgroup Bˣ) (f : B →ᵇ C)
    (hf : ∀ u ∈ U, f (u : B) = 1) : (lift U f hf).comp (mkBandHom U) = f :=
  BandHom.ext fun a ↦ lift_mk U f hf a

/-- Uniqueness in the universal property of `QuotientBand B U`. -/
theorem lift_unique {U : Subgroup Bˣ} {f : B →ᵇ C} (hf : ∀ u ∈ U, f (u : B) = 1)
    {g : QuotientBand B U →ᵇ C} (hg : g.comp (mkBandHom U) = f) : g = lift U f hf :=
  hom_ext fun a ↦ DFunLike.congr_fun hg a

/-- Equivalence between band morphisms `B →ᵇ C` trivial on `U` and `QuotientBand B U →ᵇ C`. -/
noncomputable def liftEquiv (U : Subgroup Bˣ) :
    {f : B →ᵇ C // ∀ u ∈ U, f (u : B) = 1} ≃ (QuotientBand B U →ᵇ C) where
  toFun f := lift U f.val f.property
  invFun g := ⟨g.comp (mkBandHom U), fun _ hu ↦ comp_mkBandHom_unit_of_mem g hu⟩
  left_inv f := Subtype.ext (lift_comp_mkBandHom U f.val f.property)
  right_inv g := hom_ext fun a ↦ lift_mk U (g.comp (mkBandHom U)) _ a

@[simp, grind =] lemma liftEquiv_apply (U : Subgroup Bˣ)
    (f : {f : B →ᵇ C // ∀ u ∈ U, f (u : B) = 1}) : liftEquiv U f = lift U f.val f.property := by rfl

@[simp, grind =] lemma coe_liftEquiv_symm (U : Subgroup Bˣ) (g : QuotientBand B U →ᵇ C) :
    ((liftEquiv U).symm g : B →ᵇ C) = g.comp (mkBandHom U) := by rfl

/-- Functorial pushforward `QuotientBand B U →ᵇ QuotientBand C V` induced by `f : B →ᵇ C`
mapping `U` into `V`. -/
noncomputable def map {U : Subgroup Bˣ} {V : Subgroup Cˣ} (f : B →ᵇ C)
    (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) : QuotientBand B U →ᵇ QuotientBand C V :=
  lift U ((mkBandHom V).comp f) fun u hu ↦ by
    rw [BandHom.comp_apply, mkBandHom_apply, ← BandHom.val_unitsMap_apply,
      mk_unit_of_mem (hUV u hu)]

lemma map_def {U : Subgroup Bˣ} {V : Subgroup Cˣ} (f : B →ᵇ C) (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) :
    map f hUV = lift U ((mkBandHom V).comp f) (fun u hu ↦ by
      rw [BandHom.comp_apply, mkBandHom_apply, ← BandHom.val_unitsMap_apply,
        mk_unit_of_mem (hUV u hu)]) := by rfl

@[simp, grind =] lemma map_mk {U : Subgroup Bˣ} {V : Subgroup Cˣ} (f : B →ᵇ C)
    (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) (a : B) : map f hUV (mk U a) = mk V (f a) := by rfl

@[simp] lemma map_comp_mkBandHom {U : Subgroup Bˣ} {V : Subgroup Cˣ} (f : B →ᵇ C)
    (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) :
    (map f hUV).comp (mkBandHom U) = (mkBandHom V).comp f := BandHom.ext fun _ ↦ by rfl

/-- Uniqueness of `QuotientBand.map f hUV`. -/
theorem map_unique {U : Subgroup Bˣ} {V : Subgroup Cˣ} {f : B →ᵇ C}
    (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) {g : QuotientBand B U →ᵇ QuotientBand C V}
    (hg : g.comp (mkBandHom U) = (mkBandHom V).comp f) : g = map f hUV := lift_unique _ hg

/-- Band equivalence `QuotientBand B U ≃ᵇ QuotientBand C V` induced by `e : B ≃ᵇ C` carrying
`U` onto `V`. -/
noncomputable def mapEquiv {U : Subgroup Bˣ} {V : Subgroup Cˣ} (e : B ≃ᵇ C)
    (hUV : U.map e.unitsEquiv.toMonoidHom = V) : QuotientBand B U ≃ᵇ QuotientBand C V :=
  let fwd := map e.toBandHom fun _ hu ↦ hUV ▸ Subgroup.mem_map_of_mem e.unitsEquiv.toMonoidHom hu
  let bwd : QuotientBand C V →ᵇ QuotientBand B U :=
    map e.symm.toBandHom fun v hv ↦ by
      rw [← hUV] at hv; rcases Subgroup.mem_map.mp hv with ⟨u, hu, rfl⟩
      have heq : e.symm.toBandHom.unitsMap (e.unitsEquiv.toMonoidHom u) = u := by
        ext; exact e.symm_apply_apply u
      rwa [heq]
  BandEquiv.ofBandHom fwd bwd
    (hom_ext fun a ↦ by simp [fwd, bwd]) (hom_ext fun c ↦ by simp [fwd, bwd])

@[simp, grind =] lemma mapEquiv_mk {U : Subgroup Bˣ} {V : Subgroup Cˣ} (e : B ≃ᵇ C)
    (hUV : U.map e.unitsEquiv.toMonoidHom = V) (a : B) :
    mapEquiv e hUV (mk U a) = mk V (e a) := by rfl

@[simp, grind =] lemma mapEquiv_symm_mk {U : Subgroup Bˣ} {V : Subgroup Cˣ} (e : B ≃ᵇ C)
    (hUV : U.map e.unitsEquiv.toMonoidHom = V) (c : C) :
    (mapEquiv e hUV).symm (mk V c) = mk U (e.symm c) := by rfl

@[simp] lemma toBandHom_mapEquiv {U : Subgroup Bˣ} {V : Subgroup Cˣ} (e : B ≃ᵇ C)
    (hUV : U.map e.unitsEquiv.toMonoidHom = V) :
    (mapEquiv e hUV).toBandHom =
      map e.toBandHom (fun _ hu ↦ hUV ▸ Subgroup.mem_map_of_mem e.unitsEquiv.toMonoidHom hu) :=
  BandHom.ext fun _ ↦ by rfl

end
end LiftAndMap

section MapComp
variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

/-- Functoriality of `QuotientBand.map` under composition of band morphisms. -/
public theorem map_comp {U : Subgroup Bˣ} {V : Subgroup Cˣ} {W : Subgroup Dˣ}
    (g : C →ᵇ D) (f : B →ᵇ C)
    (hVW : ∀ v ∈ V, g.unitsMap v ∈ W) (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) :
    (map g hVW).comp (map f hUV) =
      map (g.comp f) (fun u hu ↦ by rw [← BandHom.unitsMap_comp_apply]; exact hVW _ (hUV u hu)) :=
  hom_ext fun _ ↦ by rfl

end MapComp

section TransitionsAndBot
variable {B : Type u} [Band B]

public section

@[simp] lemma lift_mkBandHom (U : Subgroup Bˣ)
    (h : ∀ u ∈ U, mkBandHom U (u : B) = 1 := fun _ hu ↦ by simp [mk_unit_of_mem hu]) :
    lift U (mkBandHom U) h = BandHom.id (QuotientBand B U) := hom_ext fun _ ↦ by rfl

/-- `QuotientBand.map` sends the identity morphism to the identity on `QuotientBand B U`. -/
@[simp] theorem map_id (U : Subgroup Bˣ)
    (h : ∀ u ∈ U, (BandHom.id B).unitsMap u ∈ U := fun _ hu ↦ hu) :
    map (BandHom.id B) h = BandHom.id (QuotientBand B U) := hom_ext fun _ ↦ by rfl

/-- Canonical transition morphism `QuotientBand B V →ᵇ QuotientBand B U` for `V ≤ U`. -/
noncomputable def transition {V U : Subgroup Bˣ} (hVU : V ≤ U) :
    QuotientBand B V →ᵇ QuotientBand B U := map (BandHom.id B) fun _ hu ↦ hVU hu

lemma transition_def {V U : Subgroup Bˣ} (hVU : V ≤ U) :
    transition hVU = map (BandHom.id B) (fun _ hu ↦ hVU hu) := by rfl

@[simp, grind =] lemma transition_mk {V U : Subgroup Bˣ} (hVU : V ≤ U) (a : B) :
    transition hVU (mk V a) = mk U a := by rfl

@[simp] lemma transition_comp_mkBandHom {V U : Subgroup Bˣ} (hVU : V ≤ U) :
    (transition hVU).comp (mkBandHom V) = mkBandHom U := BandHom.ext fun _ ↦ by rfl

/-- Uniqueness of the transition morphism `QuotientBand.transition hVU`. -/
theorem transition_unique {V U : Subgroup Bˣ} (hVU : V ≤ U)
    {g : QuotientBand B V →ᵇ QuotientBand B U} (hg : g.comp (mkBandHom V) = mkBandHom U) :
    g = transition hVU := hom_ext fun a ↦ DFunLike.congr_fun hg a

/-- The self-transition morphism `τ_{U, U}` on `QuotientBand B U` is the identity. -/
@[simp] theorem transition_refl (U : Subgroup Bˣ) (hUU : U ≤ U := le_refl U) :
    transition hUU = BandHom.id (QuotientBand B U) := hom_ext fun _ ↦ by rfl

/-- Composition law `τ_{U, W} ∘ τ_{V, U} = τ_{V, W}` for `V ≤ U ≤ W`. -/
theorem transition_comp {V U W : Subgroup Bˣ} (hUW : U ≤ W) (hVU : V ≤ U) :
    (transition hUW).comp (transition hVU) = transition (hVU.trans hUW) := hom_ext fun _ ↦ by rfl

@[simp, grind =] lemma transition_apply_transition {V U W : Subgroup Bˣ}
    (hUW : U ≤ W) (hVU : V ≤ U) (x : QuotientBand B V) :
    transition hUW (transition hVU x) = transition (hVU.trans hUW) x :=
  DFunLike.congr_fun (transition_comp hUW hVU) x

/-- Every transition morphism `QuotientBand.transition hVU` is surjective. -/
theorem transition_surjective {V U : Subgroup Bˣ} (hVU : V ≤ U) :
    Function.Surjective (transition hVU) := fun q ↦ by
  obtain ⟨a, rfl⟩ := mk_surjective U q; exact ⟨mk V a, rfl⟩

/-- The projection `mk ⊥ : B →*₀ QuotientBand B ⊥` modulo the trivial subgroup is injective. -/
@[simp, grind =] theorem mk_bot_inj {a b : B} :
    mk (⊥ : Subgroup Bˣ) a = mk (⊥ : Subgroup Bˣ) b ↔ a = b := by
  rw [mk_eq_mk_iff]
  refine ⟨?_, fun h ↦ ⟨1, Subgroup.one_mem ⊥, by simp [h]⟩⟩
  rintro ⟨u, hu, rfl⟩; rw [Subgroup.mem_bot.mp hu]; simp

variable (B) in
/-- Canonical band isomorphism `B ≃ᵇ QuotientBand B ⊥`. -/
noncomputable def botEquiv : B ≃ᵇ QuotientBand B ⊥ :=
  BandEquiv.ofBandHom (mkBandHom ⊥)
    (lift ⊥ (BandHom.id B) fun u hu ↦ by rw [Subgroup.mem_bot.mp hu]; simp)
    (BandHom.ext fun _ ↦ by rfl) (hom_ext fun _ ↦ by rfl)

@[simp, grind =] lemma botEquiv_apply (a : B) : botEquiv B a = mk ⊥ a := by rfl

@[simp, grind =] lemma botEquiv_symm_mk (a : B) : (botEquiv B).symm (mk ⊥ a) = a := by rfl

@[simp] lemma toBandHom_botEquiv :
    (botEquiv B).toBandHom = mkBandHom (⊥ : Subgroup Bˣ) := BandHom.ext fun _ ↦ by rfl

end
end TransitionsAndBot

/-! ### Section 4: Unit-Group Quotient Isomorphism and Preservation of `Band.IsIdyll` -/

section UnitsAndIdyll
variable {B : Type u} [Band B]

public section

/-- An orbit `mk U a` in `QuotientBand B U` is a unit iff `a` is a unit in `B`. -/
@[simp, grind =] theorem isUnit_mk_iff {U : Subgroup Bˣ} {a : B} :
    IsUnit (mk U a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.map (mk U)⟩
  rcases isUnit_iff_exists_inv.mp h with ⟨q, hq⟩
  obtain ⟨b, rfl⟩ := mk_surjective U q; rw [← map_mul, ← mk_one U] at hq
  rcases mk_eq_mk_iff.mp hq.symm with ⟨u, _, hab⟩
  refine isUnit_iff_exists_inv.mpr ⟨b * ((u⁻¹ : Bˣ) : B), ?_⟩
  calc a * (b * ((u⁻¹ : Bˣ) : B)) = a * b * ((u⁻¹ : Bˣ) : B) := (mul_assoc _ _ _).symm
    _ = 1 * (u : B) * ((u⁻¹ : Bˣ) : B) := by rw [hab]
    _ = 1 := by simp

/-- `(mkBandHom U).unitsMap : Bˣ →* (QuotientBand B U)ˣ` is surjective. -/
theorem unitsMap_mkBandHom_surjective (U : Subgroup Bˣ) :
    Function.Surjective (mkBandHom U).unitsMap := fun w ↦ by
  obtain ⟨a, ha⟩ := mk_surjective U (w : QuotientBand B U)
  exact ⟨(isUnit_mk_iff.mp (ha.symm ▸ w.isUnit)).unit, Units.ext <| by simpa using ha⟩

/-- The kernel of `(mkBandHom U).unitsMap : Bˣ →* (QuotientBand B U)ˣ` is `U`. -/
@[simp] theorem ker_unitsMap_mkBandHom (U : Subgroup Bˣ) : (mkBandHom U).unitsMap.ker = U := by
  ext u
  rw [MonoidHom.mem_ker, Units.ext_iff, BandHom.val_unitsMap_apply, mkBandHom_apply,
    Units.val_one, ← mk_one U, eq_comm, mk_eq_mk_iff]
  refine ⟨?_, fun hu ↦ ⟨u, hu, (one_mul (u : B)).symm⟩⟩
  rintro ⟨v, hv, huv⟩; rw [one_mul] at huv; exact Units.ext huv ▸ hv

/-- Canonical multiplicative isomorphism `Bˣ ⧸ U ≃* (QuotientBand B U)ˣ`. -/
noncomputable def unitsEquiv (U : Subgroup Bˣ) : Bˣ ⧸ U ≃* (QuotientBand B U)ˣ :=
  QuotientGroup.liftEquiv U (unitsMap_mkBandHom_surjective U) (ker_unitsMap_mkBandHom U).symm

lemma unitsEquiv_mk (U : Subgroup Bˣ) (u : Bˣ) :
    unitsEquiv U (QuotientGroup.mk u) = (mkBandHom U).unitsMap u := by rfl

/-- Evaluating `QuotientBand.unitsEquiv U` on `QuotientGroup.mk u` yields `mk U u`. -/
@[simp, grind =] theorem val_unitsEquiv_mk (U : Subgroup Bˣ) (u : Bˣ) :
    ((unitsEquiv U (QuotientGroup.mk u) : (QuotientBand B U)ˣ) : QuotientBand B U) =
      mk U (u : B) := by rfl

@[simp, grind =] lemma unitsEquiv_symm_unitsMap_mkBandHom (U : Subgroup Bˣ) (u : Bˣ) :
    (unitsEquiv U).symm ((mkBandHom U).unitsMap u) = QuotientGroup.mk u :=
  (unitsEquiv U).symm_apply_apply (QuotientGroup.mk u)

/-- Compatibility of `QuotientBand.unitsEquiv` with `QuotientBand.map f hUV`. -/
theorem unitsMap_map_unitsEquiv {C : Type v} [Band C] {U : Subgroup Bˣ} {V : Subgroup Cˣ}
    (f : B →ᵇ C) (hUV : ∀ u ∈ U, f.unitsMap u ∈ V) (x : Bˣ ⧸ U) :
    (map f hUV).unitsMap (unitsEquiv U x) =
      unitsEquiv V (QuotientGroup.map U V f.unitsMap (fun u hu ↦ hUV u hu) x) := by
  induction x using QuotientGroup.induction_on with | H u => ext; rfl

/-- Compatibility of `QuotientBand.unitsEquiv` with `QuotientBand.transition hVU`. -/
theorem unitsMap_transition_unitsEquiv {V U : Subgroup Bˣ} (hVU : V ≤ U) (x : Bˣ ⧸ V) :
    (transition hVU).unitsMap (unitsEquiv V x) =
      unitsEquiv U (QuotientGroup.map V U (MonoidHom.id Bˣ) hVU x) := by
  induction x using QuotientGroup.induction_on with | H u => ext; rfl

/-- Homomorphism-level compatibility of `QuotientBand.unitsEquiv` with
`QuotientBand.transition hVU`. -/
theorem unitsMap_transition_comp_unitsEquiv {V U : Subgroup Bˣ} (hVU : V ≤ U) :
    (transition hVU).unitsMap.comp (unitsEquiv V).toMonoidHom =
      (unitsEquiv U).toMonoidHom.comp (QuotientGroup.map V U (MonoidHom.id Bˣ) hVU) :=
  MonoidHom.ext (unitsMap_transition_unitsEquiv hVU)

/-- Quotienting an idyll `B` by any unit subgroup `U : Subgroup Bˣ` preserves `Band.IsIdyll`. -/
instance instIsIdyll (U : Subgroup Bˣ) [Band.IsIdyll B] : Band.IsIdyll (QuotientBand B U) :=
  (Band.isIdyll_iff (QuotientBand B U)).mpr
    ⟨inferInstance, QuotientBand.ind fun a ha ↦
      isUnit_mk_iff.mpr (Band.IsIdyll.isUnit_of_ne_zero a (mk_ne_zero_iff.mp ha))⟩

end
end UnitsAndIdyll

end QuotientBand

/-! ### Section 5: Concrete Non-Vacuity Benchmarks on `KrasnerBand` -/

namespace KrasnerBand
public section

/-- The unit group of `KrasnerBand` is trivial (`1` is the unique nonzero element). -/
instance instSubsingletonUnits : Subsingleton KrasnerBandˣ :=
  ⟨fun u v ↦ Units.ext <| by
    cases h₁ : (u : KrasnerBand) <;> cases h₂ : (v : KrasnerBand) <;>
      simp_all [KrasnerBand.zero_eq, u.ne_zero, v.ne_zero]⟩

/-- Explicit band equivalence between `KrasnerBand` and `QuotientBand KrasnerBand ⊤`. -/
noncomputable def quotientTopEquiv : KrasnerBand ≃ᵇ QuotientBand KrasnerBand ⊤ :=
  (QuotientBand.botEquiv KrasnerBand).trans <|
    QuotientBand.mapEquiv (BandEquiv.refl KrasnerBand) (Subsingleton.elim _ _)

/-- Positive benchmark: in `QuotientBand KrasnerBand ⊤`, `{1, 1}` is null. -/
theorem pair_one_mem_quotient_nullSet :
    ({(1 : QuotientBand KrasnerBand ⊤), 1} : Multiset (QuotientBand KrasnerBand ⊤)) ∈
      Band.nullSet := by
  have h := (QuotientBand.mkBandHom (⊤ : Subgroup KrasnerBandˣ)).map_nullSet
    krasnerBand_pair_one_mem_nullSet
  simpa [Multiset.insert_eq_cons] using h

/-- Negative benchmark: in `QuotientBand KrasnerBand ⊤`, `{0, 1}` is not null. -/
theorem zero_one_not_mem_quotient_nullSet :
    ({(0 : QuotientBand KrasnerBand ⊤), 1} : Multiset (QuotientBand KrasnerBand ⊤)) ∉
      Band.nullSet := by
  rw [Multiset.insert_eq_cons, Band.zero_cons_mem_nullSet]
  exact Band.nontrivial_iff_one_notMem_nullSet.mp inferInstance

end
end KrasnerBand
